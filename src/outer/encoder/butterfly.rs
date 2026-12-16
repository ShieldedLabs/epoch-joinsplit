//! Fixed upper contraction followed by cache-tiled radix-four butterflies.
use super::{
    domain::Domain,
    kernel::{butterfly, two_layers_butterfly},
};
use crate::{
    F128,
    field::{Gf64Reducer, PrecompGf64, gf64_mul},
};
// Fuse the upper two layers before reducing each output.
pub(super) fn contract(d: &Domain, msg: &[F128], width: usize, pos: usize, buf: &mut [F128]) {
    let len = buf.len();
    assert_eq!(msg.len(), 4 * len);
    let depth = (len / width).ilog2() as usize;
    let b = pos >> depth;
    let t = d.tw[depth + 1][b >> 2] ^ ((b >> 1) & 1) as u64;
    let u = d.tw[depth][b >> 1] ^ (b & 1) as u64;
    // For a single quarter these four weights are constants. Expand
    // (m0 + t m2) + u (m1 + t m3) before multiplying so no intermediate
    // value needs reduction.
    let tu = gf64_mul(t, u);
    let [a, b, c] = [u, t, tu].map(PrecompGf64::new);
    let red = Gf64Reducer::new();
    let (m0, rest) = msg.split_at(len);
    let (m1, rest) = rest.split_at(len);
    let (m2, m3) = rest.split_at(len);
    let message = |i: usize| {
        a.mul_unred(m1[i])
            .add(b.mul_unred(m2[i]))
            .add(c.mul_unred(m3[i]))
    };
    for i in 0..len {
        buf[i] = red.xor_reduce(m0[i], message(i));
    }
}

#[inline]
fn pair(d: &Domain, l: usize, b: usize, part: &mut [F128]) {
    let size = part.len() / 4;
    let (a, rest) = part.split_at_mut(size);
    let (c, rest) = rest.split_at_mut(size);
    let (e, f) = rest.split_at_mut(size);
    let lower = &d.tw[l - 2];
    two_layers_butterfly(a, c, e, f, d.tw[l - 1][b], lower[b * 2], lower[b * 2 + 1]);
}

pub(super) fn descend(d: &Domain, width: usize, pos: usize, mut l: usize, buf: &mut [F128]) {
    if l >= 2 && size_of_val(buf) > 1 << 15 {
        pair(d, l, pos >> l, buf);
        for (i, child) in buf.chunks_exact_mut(buf.len() / 4).enumerate() {
            descend(d, width, pos + (i << (l - 2)), l - 2, child);
        }
        return;
    }
    while l >= 2 {
        for (j, part) in buf.chunks_exact_mut(width << l).enumerate() {
            pair(d, l, (pos >> l) + j, part);
        }
        l -= 2;
    }
    if l == 1 {
        for (j, part) in buf.chunks_exact_mut(width * 2).enumerate() {
            let (a, b) = part.split_at_mut(width);
            butterfly(a, b, d.tw[0][(pos >> 1) + j]);
        }
    }
}
