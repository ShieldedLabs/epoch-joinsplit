#!/bin/bash
# Check the extracted AArch64 kernels against the RSM2 model.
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
case "$*" in
    "") arithmetic_only=false ;;
    --arithmetic) arithmetic_only=true ;;
    *) echo "Usage: $0 [--arithmetic]" >&2; exit 2 ;;
esac
mkdir -p verification/.lake
build=$(mktemp -d "$PWD/verification/.lake/extract.XXXXXXXX")
trap 'rm -rf "$build"' EXIT
roots=(
    --opaque crate::field
    --include crate::field::gf128::clmul64
    --include crate::field::gf128::gf64_mul
    --include crate::field::gf128::reduce_monbijou_u128
    --include crate::field::gf128::MONBIJOU_POLY
    --include crate::field::gf128::gf64_inv
    --start-from crate::field::gf128::clmul64_portable
    --include crate::field::gf128::clmul64_portable
    --include 'crate::field::gf128::_::inv'
    --include 'crate::field::gf128::_::xor'
    --include 'crate::field::gf128::_::mul'
    --include crate::field::gf128::fast_monbijou_reduce_neon
    --include crate::field::gf128::monbijou_terms
    --include crate::field::gf128::MONBIJOU_POLY_HI
    --include crate::field::gf128::DIRECT_SPILL_TBL
    --include crate::field::gf128::mul_x
    --start-from crate::field::gf128::dot
    --include crate::field::gf128::dot
    --include crate::field::gf128::UnredAcc
    --include crate::field::gf128::UnredGf64
    --include 'crate::field::gf128::_::default'
    --include 'crate::field::gf128::_::mac'
    --include 'crate::field::gf128::_::mac_fixed'
    --include 'crate::field::gf128::_::add'
    --include 'crate::field::gf128::_::reduce'
    --start-from 'crate::field::gf128::_::mac_fixed'
    --start-from 'crate::field::gf128::_::add'
    --start-from crate::sumcheck::kernel::fold_into_chunk
    --start-from crate::sumcheck::kernel::fold_tile
    --include crate::field::gf128::PrecompR
    --include 'crate::field::gf128::_::fold'
    --include 'crate::field::gf128::_::new'
    --start-from 'crate::field::gf128::_::new'
    --include crate::field::gf128::PrecompGf64
    --include crate::field::gf128::Gf64Reducer
    --include 'crate::field::gf128::_::mul_unred'
    --include 'crate::field::gf128::_::xor_reduce'
    --include 'crate::field::gf128::_::from_gf64'
    --include 'crate::field::gf128::_::mul_gf64'
    --start-from 'crate::field::gf128::_::from_gf64'
    --start-from 'crate::field::gf128::_::mul_gf64'
    --start-from crate::outer::encoder::kernel::butterfly_step
    --start-from crate::outer::encoder::kernel::radix4_step
    --start-from crate::inner::skip_claim
)
if "$arithmetic_only"; then
    roots+=(--start-from crate::outer::leaf
        --include 'crate::field::gf128::_::eq'
        --include 'crate::field::gf128::_::sq')
else
    roots+=(
        --start-from crate::outer::opening
        --start-from "crate::codec::_::new"
        --include 'crate::field::gf128::_::eq'
        --include 'crate::field::gf128::_::sq'
        --include crate::field::gf8::ALPHA_8
        --include crate::field::gf8::phi8_byte
        --include crate::field::gf8::friendly_coords
        --start-from crate::field::gf8::phi8_byte
        --start-from crate::field::gf8::friendly_coords
        --start-from crate::inner::replay::verify_inner_transcript
        --start-from crate::transcript::cursor
        --start-from crate::transcript::channel
        --start-from crate::composition::recovery::begin
        --start-from "crate::codec::_::read_digest"
        --start-from "crate::codec::_::read_nonce"
        --start-from crate::codec::read_fields
        --start-from crate::commitment::merkle::frontier
        --opaque crate::compression::hash_bytes
        --opaque crate::compression::derive_key_concat
        --start-from crate::compression::compress_cv
        --start-from crate::compression::compress_xof
        --start-from crate::eq::eq_bit
        --start-from crate::frobenius::algebra::frob_inv_direct
        --start-from crate::frobenius::algebra::frobenius_sq_weights
        --start-from crate::frobenius::algebra::replay_frobenius_target
        --start-from crate::inner::skip::inv_or_zero
        --start-from crate::inner::skip::coset63_weights_and_lanes
        --start-from crate::inner::sumcheck_abc::sumcheck_suffix_weights
        --start-from crate::inner::replay::replay_inner_algebraic
        --start-from crate::composition::bridge::expand
        --start-from 'crate::composition::bridge::_::target'
        --start-from 'crate::composition::bridge::_::eval_pads_and_helpers'
        --start-from crate::composition::bridge::verify_batch
        --start-from crate::composition::bridge::verify_crossing
        --start-from crate::outer::layout::draw_mask_weights
        --start-from crate::outer::layout::eval_mask_terminal
        --start-from crate::outer::exchange::read_and_observe_fields
        --start-from crate::outer::exchange::read_and_observe_field
        --start-from crate::outer::exchange::read_and_draw_bounded
        --start-from 'crate::compression::_::compress_cv'
        --start-from 'crate::compression::_::compress_xof'
        --start-from crate::commitment::merkle::blake3::hash_leaf_with
        --start-from crate::commitment::merkle::blake3::hash_parent_with
        --start-from crate::commitment::merkle::digest_eq
        --start-from crate::commitment::merkle::check_sorted_positions
        --start-from 'crate::codec::_::collect_digest_window'
        --start-from crate::codec::collect_digests_from
        --start-from 'crate::codec::_::finish'
        --start-from crate::eq::eq_eval
        --start-from crate::eq::eq_table_boolean_scaled
        --start-from crate::eq::eq_table_boolean
        --start-from crate::eq::monomial_weights_gf64
        --start-from crate::sumcheck::evaluate_linear_round
    )
fi
CARGO_TARGET_DIR="$PWD/target/charon" "$tools/charon" cargo --preset=aeneas \
    "${roots[@]}" \
    --dest-file "$build/leaf.llbc" -- --lib --locked
"$tools/aeneas" -backend lean -no-progress-bar -split-files -subdir Rust/Leaf \
    -dest "$build" "$build/leaf.llbc"
# The proof below refers to the little-endian AArch64 implementation.
if ! grep -q '^def field.gf128.fast_monbijou_reduce_neon' "$build/Rust/Leaf/Funs.lean"; then
    echo 'Expected an AArch64 extraction with the NEON reduction kernel.' >&2
    exit 1
fi
extract_kernel() {
    CARGO_TARGET_DIR="$PWD/target/charon" "$tools/charon" cargo --preset=aeneas \
        --start-from "$1" --dest-file "$build/$2.llbc" -- --lib --locked
    "$tools/aeneas" -backend lean -no-progress-bar -subdir Rust -dest "$build" "$build/$2.llbc"
}
if ! "$arithmetic_only"; then
    extract_kernel crate::recovery::public_words public
fi
cd verification
targets=(Checks Ironwood.Verifier.Arithmetic Ironwood.Verifier.Leaf Ironwood.Outer.Batch Ironwood.Inner.Replay)
if ! "$arithmetic_only"; then
    targets+=(Ironwood.Verifier.Authentication Ironwood.Verifier.Recovery Boundary.Matched Boundary.Exhaustion Boundary.InnerGame Boundary.Front Boundary.PositionReplay Boundary.OuterGame Boundary.Circuit Spec.Blake3 Ironwood.Privacy.Algebra.Order)
fi
lake --wfail build "${targets[@]}"
export LEAN_PATH="$build:$backend/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)"
for part in TypesExternal Types FunsExternal Funs; do
    case "$part" in
        Types|Funs) source_file="$build/Rust/Leaf/$part.lean" ;;
        *) source_file="Rust/Leaf/$part.lean" ;;
    esac
    lean -DwarningAsError=true -o "$build/Rust/Leaf/$part.olean" "$source_file"
done
for part in Arithmetic Simd Subfield Folding Accumulator Leaf/Proof; do
    lean -DwarningAsError=true -o "$build/Rust/$part.olean" "Rust/$part.lean"
done
lean -DwarningAsError=true -o "$build/AuditArithmetic.olean" AuditArithmetic.lean
if "$arithmetic_only"; then exit 0; fi
lean -DwarningAsError=true -o "$build/Rust/Public.olean" "$build/Rust/Public.lean"
for part in Authentication Batch Fields Opening Statement Cursor Sampling Framing Absorption Serialization Observe PublicChannel PositionTrial PositionReplay FieldTrial FieldGame CheckedBlock FieldChannel FieldDraw Tagged Entry EntryCodec InnerCodec InnerParser EntryParser InnerFrame FrameGate Dispatch EntryDriver Compare Verifier ScalarDraw RoundOrder Frobenius Rounds SkipDomain FriendlyPoint InnerReplay Compression InnerAlgebraic Bridge; do
    lean -DwarningAsError=true -o "$build/Rust/$part.olean" "Rust/$part.lean"
done
lean -DwarningAsError=true AuditRust.lean
