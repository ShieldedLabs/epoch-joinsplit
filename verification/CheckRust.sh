#!/bin/bash
# Extract the verifier driver and its callees, generic over the compression oracle and circuit evaluator.
set -euo pipefail
cd "$(dirname "$0")/.."
tools="${AENEAS_HOME:-$HOME/.local/share/aeneas-tools/aeneas}"
backend="$tools/backends/lean"
"$tools/aeneas" -version
"$tools/charon" version
if [[ $(cat "$backend/lean-toolchain") != $(cat verification/lean-toolchain) ]]; then
    echo 'The Aeneas Lean backend must match verification/lean-toolchain.' >&2
    exit 1
fi
if [[ ! -f "$backend/.lake/build/lib/lean/Aeneas.olean" ]]; then
    (cd "$backend" && lake build Aeneas)
fi
mkdir -p verification/.lake
build=$(mktemp -d "$PWD/verification/.lake/extract.XXXXXXXX")
trap 'rm -rf "$build"' EXIT
roots=(
    --start-from 'crate::composition::recovery::_::new'
    --start-from 'crate::composition::layout::_::extras'
    --start-from 'crate::composition::recovery::_::verify_with_oracle'
    --opaque crate::field
    --start-from 'crate::field::linear::_::build'
    --include 'crate::field::linear::_::build'
    --include 'crate::field::linear::_::trace_dual'
    --include 'crate::field::linear::_::from_dual'
    --include 'crate::field::linear::_::word_basis'
    --include 'crate::field::linear::_::square_basis'
    --include 'crate::field::gf128::_::basis'
    --include crate::field::linear::GaloisTables
    --start-from crate::frobenius::algebra::switch_basis
    --start-from crate::frobenius::algebra::encode_omega
    --start-from crate::frobenius::algebra::tower_poly_mul_adj
    --start-from crate::frobenius::evaluate::columns
    --start-from "crate::frobenius::evaluate::_::prepare"
    --start-from "crate::frobenius::evaluate::_::lane_table"
    --start-from "crate::frobenius::evaluate::_::invocation_table"
    --start-from "crate::frobenius::evaluate::_::contract"
    --start-from "crate::frobenius::evaluate::_::indexed"
    --start-from "crate::frobenius::evaluate::_::copies"
    --include crate::field::linear::apply_limb
    --include crate::field::linear::fill
    --include crate::field::linear::fill_byte
    --start-from crate::field::linear::apply_byte_table
    --include crate::field::linear::apply_byte_table
    --start-from crate::field::linear::build_byte_table
    --include crate::field::linear::build_byte_table
    --start-from crate::field::linear::fill_byte_table
    --include crate::field::linear::fill_byte_table
    --start-from crate::field::linear::apply_u64_byte_table
    --include crate::field::linear::apply_u64_byte_table
    --start-from crate::field::linear::build_u64_byte_table
    --include crate::field::linear::build_u64_byte_table
    --start-from crate::field::linear::fill_u64_byte_table
    --include crate::field::linear::fill_u64_byte_table
    --include 'crate::field::gf128::_::new'
    --include 'crate::field::gf128::_::lo'
    --include 'crate::field::gf128::_::hi'
    --include crate::field::gf128::clmul64
    --include crate::field::gf128::gf64_mul
    --include crate::field::gf128::reduce_monbijou_u128
    --include crate::field::gf128::MONBIJOU_POLY
    --include crate::field::gf128::gf64_inv
    --include crate::field::gf128::clmul64_portable
    --include 'crate::field::gf128::_::inv'
    --include 'crate::field::gf128::_::xor'
    --include 'crate::field::gf128::_::mul'
    --include crate::field::gf128::fast_monbijou_reduce_neon
    --include crate::field::gf128::monbijou_terms
    --include crate::field::gf128::MONBIJOU_POLY_HI
    --include crate::field::gf128::DIRECT_SPILL_TBL
    --include crate::field::gf128::mul_x
    --include 'crate::field::gf128::_::from_gf64'
    --include 'crate::field::gf128::_::mul_gf64'
    --include 'crate::field::gf128::_::eq'
    --include 'crate::field::gf128::_::sq'
    --include crate::field::gf8::ALPHA_8
    --include crate::field::gf8::phi8_byte
    --include crate::field::gf8::friendly_coords
    --start-from crate::inner::replay::verify_inner_transcript
    --start-from crate::composition::bridge::verify_crossing
    --start-from 'crate::composition::bridge::_::eval_pads_and_helpers'
    --start-from crate::r1cs::witness::pack_witness_f128
    --include crate::field::gf128::UnredGf64
    --include crate::field::gf128::PrecompGf64
    --include crate::field::gf128::PrecompR
    --start-from crate::eq::eq_table_boolean
    --include crate::field::gf128::Gf64Reducer
    --include 'crate::field::gf128::_::add'
    --include 'crate::field::gf128::_::mul_unred'
    --start-from 'crate::outer::_::new'
    --start-from 'crate::outer::layout::_::build'
    --start-from 'crate::outer::layout::_::terminal'
    --start-from 'crate::outer::_::verify_stages'
    --start-from 'crate::outer::claim::_::terminal'
    --include crate::field::gf128::dot
    --include crate::field::gf128::UnredAcc
    --include 'crate::field::gf128::{core::clone::Clone<crate::field::gf128::UnredAcc>}::clone'
    --include 'crate::field::gf128::_::default'
    --include 'crate::field::gf128::_::mac'
    --include 'crate::field::gf128::_::reduce'
    --start-from 'crate::field::gf128::_::sq'
    --start-from crate::composition::recovery::begin_with_oracle
    --start-from 'crate::transcript::_::verify_fields'
    --start-from 'crate::outer::_::bind_first'
    --start-from 'crate::codec::_::finish'
)
CARGO_TARGET_DIR="$PWD/target/charon" "$tools/charon" cargo --preset=aeneas \
    "${roots[@]}" \
    --dest-file "$build/leaf.llbc" -- --lib --locked
"$tools/aeneas" -backend lean -no-progress-bar -split-files -subdir Rust/Leaf \
    -dest "$build" "$build/leaf.llbc"
if ! grep -q '^def field.gf128.fast_monbijou_reduce_neon' "$build/Rust/Leaf/Funs.lean"; then
    echo 'Expected an AArch64 extraction with the NEON reduction kernel.' >&2
    exit 1
fi
extract_kernel() {
    CARGO_TARGET_DIR="$PWD/target/charon" "$tools/charon" cargo --preset=aeneas \
        --start-from "$1" --dest-file "$build/$2.llbc" -- --lib --locked
    "$tools/aeneas" -backend lean -no-progress-bar -subdir Rust -dest "$build" "$build/$2.llbc"
}
extract_kernel crate::recovery::public_words public
cd verification
lake --wfail build Checks Boundary.Compression.Implementation Ironwood.Verifier.Subspace Ironwood.Inner.Profiles Ironwood.Inner.Dual
export LEAN_PATH="$build:$backend/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)"
for part in TypesExternal Types FunsExternal Funs; do
    case "$part" in
        Types|Funs) source_file="$build/Rust/Leaf/$part.lean" ;;
        *) source_file="Rust/Leaf/$part.lean" ;;
    esac
    lean -DwarningAsError=true -o "$build/Rust/Leaf/$part.olean" "$source_file"
done
lean -DwarningAsError=true -o "$build/Rust/Public.olean" "$build/Rust/Public.lean"
for part in Arithmetic Simd Scalar Precomp Equality SkipDomain FriendlyPoint Statement Fields EntryCodec InnerCodec InnerParser EntryParser InnerFrame \
    FrameGate Dispatch CompressionWords Framing Absorption Observe PublicChannel Begin Cursor FieldTrial Draw Positions Replay Wire \
    Digests MerkleParent MerkleLeaf Frontier MerklePrefix Reconstruct MerkleBatch Authentication \
    Anchors First ProbeDraw FoldValue Fresh OuterFields OuterDraw Opening History \
    FoldDraw FoldMessage FoldTranscript FoldCalls Mix FoldStep FoldRound Ordered Resume \
    Subfield Monomials TerminalValues Coordinates Evaluation Scale FoldedValue FoldedSum LowWeights Correction Basis Layer Domain \
    Siblings StageCalls StageOpening Schedule Key FoldLoop FoldStage StageLink StageLast \
    MaskRuns MaskIterator MaskOrder Masks \
    InnerDraw ScalarDraw RoundOrder Rounds Frobenius InnerReplay \
    Accumulator Convolution SmallProduct Middle Karatsuba PolyReduction PolyProduct \
    Hankel Encode64 Transpose64 TowerInput TowerLoop \
    Eliminate Clear Pivot Search Echelon Back InnerAlgebraic BridgeDraw Crossing MaskDot MaskTerminal Offset FoldEntry LinkBatch Stages Transition \
    Residual System Solve Disclosure Pipeline ProbeTerms LinkTerm Buffers Deferred \
    Adjoint ProbeDot ChainDot LinkDot HistoryDot FinalEquation Consumption \
    PublicPairs ByteTable ByteLookup ByteMap WordBasis SwitchBasis Galois TraceDual TowerAdjoint Digit EmitColumns Scatter Columns \
    SwitchTable Coefficient Profile Indexed Relocate CopyBatches CopySlots CopyRun \
    PadSum PadArrays PadEval PadClaim Addresses FreeSlots Extras Verification Application Knowledge Prepared; do
    lean -DwarningAsError=true -o "$build/Rust/$part.olean" "Rust/$part.lean"
done
lean -DwarningAsError=true AuditRust.lean
