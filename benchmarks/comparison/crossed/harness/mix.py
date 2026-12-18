"""Apply the pad mixing port to a staged Recovery crate."""

import sys
from pathlib import Path

from edits import Source

root = Path(sys.argv[1]) / "src"
(root / "outer/mixing.rs").write_bytes(
    Path(__file__).with_name("mixing.rs").read_bytes()
)
source = Source(root / "outer/mod.rs")
source.replace("mod rank;", "mod rank; pub(crate) mod mixing;")
source.regex(r'(pub const PROTOCOL_DOMAIN: &str = "[^"]+)"', r'\1/pad-mixing-4096/v1"')
source.write()

source = Source(root / "composition/recovery.rs")
source.regex("RS([FCM])2", r"MX\g<1>2", expected=5)
source.regex(
    r"(pub const MAX_PROOF_BYTES: usize = )([\d_]+);",
    lambda m: m[1] + str(int(m[2]) + 14) + ";",
)
source.replace("1922 + 32 + 2 * 16 + 16 + 2", "1922 + 32 + 2 * 16 + 32")
source.replace(
    "let masks = outer::MaskSchedule::build",
    "outer::mixing::check();\n        let masks = outer::MaskSchedule::build",
)
source.replace("self.outer.masks.fill_masks_from_seed(&mut word, seed);", "")
source.replace(
    "self.outer.execute(&mut io, word, |", "self.outer.execute(&mut io, word, seed, |"
)
source.replace(
    "let entry = self.outer.bind_first",
    "let mixer_seed = reader.read_digest()?;\nchannel.observe_digest(&mixer_seed);\nlet entry = self.outer.bind_first",
)
source.replace_until(
    "let crossing = bridge::verify_crossing(",
    "crate::record(7,phase_clock);",
    """let batch=bridge::verify_batch(port_log,&chals,&inner.cts,&responses,&mut channel)?;
""",
)
source.replace("crossing.target", "batch.target()")
source.replace(
    "crate::record(8,phase_clock);\nlet phase_clock = std::time::Instant::now();\nlet eq = crate::eq::eq_table_boolean(&claim.folds);",
    """let eq = crate::eq::eq_table_boolean(&claim.folds);
let weights=outer::mixing::pullback(&h,&eq,&mixer_seed);
crate::record(8,phase_clock);
let phase_clock = std::time::Instant::now();""",
)
source.replace("&crossing.batch,\n            &h,", "&batch,\n            &weights,")
source.replace(
    "claim.terminal(&crossing.mask_weights, crossing.alpha, &h, &eq)",
    "claim.terminal(&h)",
)
source.write()

source = Source(root / "composition/bridge.rs")
source.replace(
    "let sum = batch.eval_pads_and_helpers(layout, h, eq);",
    "let mut sum=F128::ZERO;\n    batch.visit(layout,|i,w|sum=sum.xor(w.mul(h[i])));",
)
source.write()

source = Source(root / "frobenius/evaluate.rs")
source.replace("let e = eq.len().ilog2();", "")
source.replace("h[m >> e].mul(eq[m & mask])", "h[m]")
source.replace("let eq_axes = [const { OnceLock::new() }; usize::BITS as usize];", "")
source.replace_until(
    "if tiles.len() >= 8",
    "let body = tiles",
    "// Mixed weights are dense, so use the general contraction.\n                ",
)
source.write()

source = Source(root / "outer/claim.rs")
source.replace("outer::{LinearClaim, layout::MaskWeights}", "outer::LinearClaim")
source.replace_until(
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
source.replace(
    '#[cfg(feature = "rs-privacy-trial")]\n        self.audit.replay(&self.masks)?;', ""
)
source.replace_until(
    "    pub(crate) fn terminal(",
    "        for (e, w) in &self.probes",
    """    pub(crate) fn terminal(&self, h:&[F128])->F128{
        let mut y=F128::ZERO;
""",
)
source.write()

source = Source(root / "outer/protocol.rs")
source.replace("    outer::layout::MaskWeights,", "")
source.replace("Running<'_>", "Running")
source.replace(
    "claim.record(&self.anchors.live, &points, r, s.width() >> (i + 1))?;", ""
)
source.replace("claim.audit.open(code, &positions)?;", "", expected=2)
source.replace("app: impl FnOnce(", "secret:&[u8;32],\n        app: impl FnOnce(")
source.replace(
    "let mut entry = Entry::bind(io, &self.encoders[0], word);",
    """let mut seed=[0;32];
getrandom::fill(&mut seed).map_err(|e|e.to_string())?;
io.digest(seed);
let message=super::mixing::encode(&word,secret,&seed);
let mut entry=Entry::bind(io,&self.encoders[0],message);""",
)
source.replace(
    "app(&mut io.channel, &entry.word)?;", "app(&mut io.channel, &word)?;\ndrop(word);"
)
source.replace_until(
    "let weights = MaskWeights::draw(self.masks",
    "        for (i, code) in self.encoders.iter()",
    """let mut claim=Running::start(application,&seed);
""",
)
source.write()
