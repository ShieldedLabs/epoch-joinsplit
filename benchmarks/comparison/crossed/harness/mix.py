import re
import sys
from pathlib import Path

root = Path(sys.argv[1]) / "src"


def sub(a, b):
    global s
    assert a in s, a
    s = s.replace(a, b)


def cut(a, b, repl):
    global s
    i = s.index(a)
    j = s.index(b, i)
    s = s[:i] + repl + s[j:]


(root / "outer/mixing.rs").write_bytes(
    Path(__file__).with_name("mixing.rs").read_bytes()
)
f = root / "outer/mod.rs"
s = f.read_text()
sub("mod rank;", "mod rank; pub(crate) mod mixing;")
s = re.sub(r'(pub const PROTOCOL_DOMAIN: &str = "[^"]+)"', r'\1/pad-mixing-4096/v1"', s)
f.write_text(s)
f = root / "composition/recovery.rs"
s = f.read_text()
s = re.sub("RS([FCM])2", r"MX\g<1>2", s)
s = re.sub(
    r"(pub const MAX_PROOF_BYTES: usize = )([\d_]+);",
    lambda m: m[1] + str(int(m[2]) + 14) + ";",
    s,
)
sub("1922 + 32 + 2 * 16 + 16 + 2", "1922 + 32 + 2 * 16 + 32")
sub(
    "let masks = outer::MaskSchedule::build",
    "outer::mixing::check();\n        let masks = outer::MaskSchedule::build",
)
sub("self.outer.masks.fill_masks_from_seed(&mut word, seed);", "")
sub("self.outer.execute(&mut io, word, |", "self.outer.execute(&mut io, word, seed, |")
sub(
    "let entry = self.outer.bind_first",
    "let mixer_seed = reader.read_digest()?;\nchannel.observe_digest(&mixer_seed);\nlet entry = self.outer.bind_first",
)
cut(
    "let crossing = bridge::verify_crossing(",
    "crate::record(7,phase_clock);",
    """let batch=bridge::verify_batch(port_log,&chals,&inner.cts,&responses,&mut channel)?;
""",
)
sub("crossing.target", "batch.target()")
sub(
    "crate::record(8,phase_clock);\nlet phase_clock = std::time::Instant::now();\nlet eq = crate::eq::eq_table_boolean(&claim.folds);",
    """let eq = crate::eq::eq_table_boolean(&claim.folds);
let weights=outer::mixing::pullback(&h,&eq,&mixer_seed);
crate::record(8,phase_clock);
let phase_clock = std::time::Instant::now();""",
)
sub("&crossing.batch,\n            &h,", "&batch,\n            &weights,")
sub(
    "claim.terminal(&crossing.mask_weights, crossing.alpha, &h, &eq)",
    "claim.terminal(&h)",
)
f.write_text(s)
f = root / "composition/bridge.rs"
s = f.read_text()
sub(
    "let sum = batch.eval_pads_and_helpers(layout, h, eq);",
    "let mut sum=F128::ZERO;\n    batch.visit(layout,|i,w|sum=sum.xor(w.mul(h[i])));",
)
f.write_text(s)
f = root / "frobenius/evaluate.rs"
s = f.read_text()
sub("let e = eq.len().ilog2();", "")
sub("h[m >> e].mul(eq[m & mask])", "h[m]")
sub("let eq_axes = [const { OnceLock::new() }; usize::BITS as usize];", "")
cut(
    "if tiles.len() >= 8",
    "let body = tiles",
    "// Mixed weights are dense, so use the general contraction.\n                ",
)
f.write_text(s)
f = root / "outer/claim.rs"
s = f.read_text()
sub("outer::{LinearClaim, layout::MaskWeights}", "outer::LinearClaim")
cut(
    "pub(super) struct Running<'a>",
    "    pub fn polynomial(",
    """pub(super) struct Running {claim:LinearClaim}
impl Running {
    pub fn start(mut claim:LinearClaim,seed:&[u8;32])->Self{
        super::mixing::extend(&mut claim.q,seed);
        Self{claim}
    }
""",
)
sub(
    '#[cfg(feature = "rs-privacy-trial")]\n        self.audit.replay(&self.masks)?;', ""
)
cut(
    "    pub(crate) fn terminal(",
    "        for (e, w) in &self.probes",
    """    pub(crate) fn terminal(&self, h:&[F128])->F128{
        let mut y=F128::ZERO;
""",
)
f.write_text(s)
f = root / "outer/protocol.rs"
s = f.read_text()
sub("    outer::layout::MaskWeights,", "")
sub("Running<'_>", "Running")
sub("claim.record(&self.anchors.live, &points, r, s.width() >> (i + 1))?;", "")
sub("claim.audit.open(code, &positions)?;", "")
sub("app: impl FnOnce(", "secret:&[u8;32],\n        app: impl FnOnce(")
sub(
    "let mut entry = Entry::bind(io, &self.encoders[0], word);",
    """let mut seed=[0;32];
getrandom::fill(&mut seed).map_err(|e|e.to_string())?;
io.digest(seed);
let message=super::mixing::encode(&word,secret,&seed);
let mut entry=Entry::bind(io,&self.encoders[0],message);""",
)
sub("app(&mut io.channel, &entry.word)?;", "app(&mut io.channel, &word)?;\ndrop(word);")
cut(
    "let weights = MaskWeights::draw(self.masks",
    "        for (i, code) in self.encoders.iter()",
    """let mut claim=Running::start(application,&seed);
""",
)
f.write_text(s)
