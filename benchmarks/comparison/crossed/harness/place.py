"""Apply the placement port to a staged Hinoki crate."""

import sys
from pathlib import Path

from edits import Source

crate = Path(sys.argv[1])
root = crate / "pinned/halo2_proofs/src/plonk/hinoki"
source = Source(root / "pcs/beep/mod.rs")
source.replace("mod compact_mask;", "")
source.replace("COMPACT_MASK_FLAGS", "PLACEMENT_FLAGS", expected=2)
source.replace("0b1100_0000", "0b1000_0000")
source.replace("    pub(in crate::plonk::hinoki) mixer_seed: Hash,", "")
source.replace(
    "transcript.absorb_slice(&self.mixer_seed);",
    'transcript.absorb_slice(b"Recovery placement v1");',
)
source.replace(
    "data_words.checked_add(compact_mask::PAD_WORDS)?", "data_words.checked_add(2048)?"
)
source.replace_until(
    "        let layout = policy.mask_layout();",
    "        Some(policy)",
    """        let slots = policy.placement();
        if data_words + slots.len() > policy.packed_words() || slots.len() <= policy.view_count() {
            return None;
        }
        #[cfg(target_os="macos")]
        if std::env::var_os("CROSS_CHECK").is_some(){
           eprintln!("data={} words={} placement={} disclosed={} queries={:?} folds={:?}",data_words,policy.packed_words(),slots.len(),policy.view_count()+1,[initial.queries,next.queries],policy.levels.map(|l|l.lanes_log));
        }
""",
)
source.replace(
    "let fixed = fields * size_of::<F>()",
    "let fixed = 16 + 8 + fields * size_of::<F>()",
)
source.replace_until(
    "    fn mask_layout(",
    "    pub(super) fn initial_params",
    """    // Backward marking as in Recovery RSM2, using this opening's actual fold depths
    // and query, binding and DEEP sample counts. Leave the inner packing unchanged.
    fn placement(&self) -> Vec<usize> {
        let mut counts: Vec<usize> = Vec::new();
        let mut log=self.packed_log;
        let mut previous=0;
        for (level,geometry) in self.levels.iter().enumerate() {
            let sec=self.security(&self.params(level,log),level);
            let anchors=if level==0 {BINDING_SAMPLES} else {sec.binding_samples(log)};
            let depth=geometry.lanes_log;
            let reserve=sec.queries+anchors+2*sec.fold_samples(log-1);
            for i in 0..depth {
                let pre=if i!=0 {1} else if level==0 {2} else {3+previous};
                let need=4+pre+(reserve << (depth-i-1))+usize::from(i+1==depth);
                counts.push(need.max(counts.last().copied().unwrap_or(0).div_ceil(2)));
            }
            previous=reserve;
            log-=depth;
        }
        let mut slots=Vec::new();
        let mut start=0;
        for (i,n) in counts.iter().enumerate(){
            let end=n << (i+1);
            assert!(end<=self.packed_words() && end>=start);
            slots.extend((start..end).step_by(1<<i));
            start=end;
        }
        slots.extend((start..self.packed_words()).step_by(1<<counts.len()));
        assert_eq!(slots.len(),(1<<log)+counts.iter().sum::<usize>());
        slots
    }

    fn place(&self, data:&[F], slots:&[usize], pads:&[F])->Option<Vec<F>> {
        if data.len()<self.data_words || data[self.data_words..].iter().any(|&x| x!=F::ZERO)
            || self.data_words+slots.len()>self.packed_words() || slots.len()!=pads.len() {return None;}
        let mut words=vec![F::ZERO;self.packed_words()];
        let (mut src,mut dst)=(0,0);
        for (&idx,&pad) in slots.iter().zip(pads) {
            let n=(idx-dst).min(self.data_words-src);
            words[dst..dst+n].copy_from_slice(&data[src..src+n]);
            src+=n;
            words[idx]=pad;
            dst=idx+1;
        }
        words[dst..dst+self.data_words-src].copy_from_slice(&data[src..self.data_words]);
        Some(words)
    }

""",
)
source.replace_until(
    "    pub(super) fn prepare_message(",
    "    pub(in crate::plonk::hinoki) fn frame",
    """    pub(super) fn prepare_message(&self, words:&[F])->Option<Vec<F>> {
        let slots=self.placement();
        self.place(words,&slots,&random_fields(slots.len())?)
    }

""",
)
source.replace(
    ", seed: &Hash) {\n        challenger.absorb_slice(&root);",
    ") {\n        challenger.absorb_slice(&root);",
)
source.replace(
    "challenger.absorb_slice(seed);",
    'challenger.absorb_slice(b"Recovery placement v1");',
)
source.replace("basis: &NovelBasis, seed: &Hash)", "basis: &NovelBasis)")
source.replace(
    "self.bind_policy(&mut challenger, root, seed);",
    "self.bind_policy(&mut challenger, root);",
)
source.replace("message: &[F], mixer_seed: Hash)", "message: &[F])")
source.replace("new(self.packed_log), &mixer_seed", "new(self.packed_log)")
source.replace("Binding { mixer_seed, values }", "Binding { values }")
source.replace_until(
    "    weights = policy\n        .mask_layout()",
    "    let basis = NovelBasis",
    """    let slots=policy.placement();
    weights=policy.place(&weights,&slots,&vec![F::ZERO;slots.len()])?;
""",
)
source.replace("root, &binding.mixer_seed);", "root);")
source.replace(
    "let pins = policy.binding_weights(root, &basis, &binding.mixer_seed);",
    """// Fresh coefficients over reserved slots, followed by a mask evaluation
    // and a nonzero batching challenge. Both sides use the native nonce format.
    let coefficients=transcript.points(slots.len());
    let mu=transcript.fields(1,|| {
        let word=&witness.as_ref().unwrap().message;
        vec![dot(&coefficients,&slots.iter().map(|&i|word[i]).collect::<Vec<_>>())]
    })?[0];
    transcript.work(8,Work::Batch)?;
    let alpha=transcript.points(1)[0];
    if alpha==F::ZERO{return None;}
    for (&i,w) in slots.iter().zip(coefficients) { weights[i]=w*alpha; }
    let target=target+alpha*mu;
    let pins = policy.binding_weights(root, &basis);""",
)
source.write()

source = Source(root / "pcs/mod.rs")
source.replace("    mixer_seed: Hash,", "")
source.replace(
    "let (message, mixer_seed) = policy.prepare_message",
    "let message = policy.prepare_message",
)
source.replace("            mixer_seed,", "")
source.replace("&self.message, self.mixer_seed", "&self.message")
source.write()

source = Source(root / "proof/proof_encoding.rs")
source.replace("        bytes.extend_from_slice(&self.binding.mixer_seed);", "")
source.replace("            mixer_seed: take(&mut bytes)?,", "")
source.write()


(crate / "orchard/src/circuit_data/circuit_description_ironwood_recovery").write_bytes(
    bytes.fromhex("34fbdf000f5017bbe49c4b0018e629559e0a5372355fca2f0a51b3ee7dbd33f6")
)
