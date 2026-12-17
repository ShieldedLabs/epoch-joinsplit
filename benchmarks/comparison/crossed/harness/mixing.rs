// Hinoki compact mixer over the local field. Keep the public seed and
// the lane order. Each lane owns a disjoint slice of the BLAKE3 tape.
// As in the tiled port, the zero retry uses a separate per-position tape.
use crate::{F128,phase_buffer::PhaseBuffer};
use rayon::prelude::*;
const PADS:usize=4096;
const LANES:usize=super::WORD_LEN/super::TERMINAL;
const START:usize=2*LANES;
const STEPS:usize=super::TERMINAL-2;
const TILE:usize=64;
fn read(b:&[u8])->F128 {
 F128::new(u64::from_le_bytes(b[..8].try_into().unwrap()),u64::from_le_bytes(b[8..16].try_into().unwrap()))
}
fn visitor(tile:usize,seed:&[u8;32],mut f:impl FnMut(usize,usize,usize,F128)){
 let mut stream=blake3::Hasher::new_derive_key("Halo2 BEEP compact mixer v1").update(seed).finalize_xof();
 let mut tape=vec![0;TILE*STEPS*24];
 stream.set_position((tile*tape.len()) as u64);
 stream.fill(&mut tape);
 let pool=std::array::from_fn::<_,PADS,_>(|i|i as u16);
 for (j,coins) in tape.chunks_exact(STEPS*24).enumerate(){
    let lane=tile*TILE+j;
    let mut available=pool;
    let n=if lane<PADS {available.copy_within(lane+1..,lane); PADS-1} else {PADS};
    for (i,c) in coins.chunks_exact(24).enumerate(){
       let pick=u64::from_le_bytes(c[..8].try_into().unwrap()) as usize;
       available.swap(i,i+pick%(n-i));
       let p=available[i] as usize;
       let mut a=read(&c[8..]);
       if a==F128::ZERO {
          let mut retry=blake3::Hasher::new_keyed(seed).update(&(START+i*LANES+lane).to_le_bytes()).finalize_xof();
          while a==F128::ZERO {let mut b=[0;16];retry.fill(&mut b);a=read(&b);}
       }
       f(i,j,p,a)
    }
 }
}
pub(crate) fn check(){
 let views=super::TERMINAL+super::STAGES.iter().map(|s|s.queries*s.width()+s.ood_fields()+2*s.fresh.len()).sum::<usize>();
 assert!(PADS>views && PADS<=LANES && STEPS<PADS && LANES%TILE==0);
 #[cfg(target_os="macos")]
 if std::env::var_os("CROSS_CHECK").is_some(){eprintln!("pads={PADS} upper_views={views} lanes={LANES} steps={STEPS}");}
}
fn mix(data:&mut [F128],seed:&[u8;32]){
 let (prefix,words)=data.split_at_mut(START);
 let mut tiles:Vec<Vec<&mut [F128]>>=(0..LANES/TILE).map(|_|Vec::with_capacity(STEPS)).collect();
 for block in words.chunks_exact_mut(LANES){
    for (tile,part) in tiles.iter_mut().zip(block.chunks_exact_mut(TILE)){tile.push(part);}
 }
 tiles.into_par_iter().enumerate().for_each(|(k,mut t)|{
    visitor(k,seed,|i,j,p,a| t[i][j]=t[i][j].xor(prefix[p].mul(a)));
 });
}
pub(super) fn encode(words:&[F128],secret:&[u8;32],seed:&[u8;32])->PhaseBuffer<F128>{
 assert!(words[..START].iter().all(|&v|v==F128::ZERO));
 let mut out=PhaseBuffer::zeroed_field(words.len());
 let mut rng=crate::blinding::BlindingStream::outer(secret);
 for x in &mut out[..PADS] {*x=rng.next_field();}
 out[START..].copy_from_slice(&words[START..]);
 mix(&mut out,seed);
 out
}
// Accumulate the transpose into the anchor coefficients after the bridge.
pub(super) fn extend(q:&mut [F128],seed:&[u8;32]){
 let (prefix,weights)=q.split_at_mut(START);
 assert!(prefix.iter().all(|&v|v==F128::ZERO));
 let sums=(0..LANES/TILE).into_par_iter().fold(||vec![F128::ZERO;PADS],|mut buf,tile|{
    visitor(tile,seed,|i,j,p,a|buf[p]=buf[p].xor(weights[i*LANES+tile*TILE+j].mul(a)));
    buf
 }).reduce_with(|mut a,b|{super::encoder::xor_slice_into(&mut a,&b);a}).unwrap();
 prefix[..PADS].copy_from_slice(&sums);
}
// Pull the final evaluation back through the transpose instead of materializing q.
pub(crate) fn pullback(h:&[F128],eq:&[F128],seed:&[u8;32])->PhaseBuffer<F128>{
 assert_eq!(eq.len(),LANES);
 let mut out=PhaseBuffer::zeroed_field(super::WORD_LEN);
 out.par_chunks_mut(LANES).zip(h).for_each(|(block,&v)|{
   for (x,&f) in block.iter_mut().zip(eq){*x=v.mul(f);}
 });
 mix(&mut out,seed);
 out
}
