#!/bin/bash
# Extract the production frame reader, public packing and transcript draws.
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
    --opaque crate::field
    --include 'crate::field::gf128::_::new'
    --include 'crate::field::gf128::_::lo'
    --include 'crate::field::gf128::_::hi'
    --start-from crate::composition::recovery::begin_with_oracle
    --start-from 'crate::transcript::_::verify_fields'
    --start-from crate::outer::exchange::read_and_verify_positions
    --start-from 'crate::outer::_::bind_first'
    --start-from 'crate::codec::_::finish'
)
CARGO_TARGET_DIR="$PWD/target/charon" "$tools/charon" cargo --preset=aeneas \
    "${roots[@]}" \
    --dest-file "$build/leaf.llbc" -- --lib --locked
"$tools/aeneas" -backend lean -no-progress-bar -split-files -subdir Rust/Leaf \
    -dest "$build" "$build/leaf.llbc"
extract_kernel() {
    CARGO_TARGET_DIR="$PWD/target/charon" "$tools/charon" cargo --preset=aeneas \
        --start-from "$1" --dest-file "$build/$2.llbc" -- --lib --locked
    "$tools/aeneas" -backend lean -no-progress-bar -subdir Rust -dest "$build" "$build/$2.llbc"
}
extract_kernel crate::recovery::public_words public
cd verification
lake --wfail build Checks Boundary.Compression.Implementation
export LEAN_PATH="$build:$backend/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)"
for part in TypesExternal Types FunsExternal Funs; do
    case "$part" in
        Types|Funs) source_file="$build/Rust/Leaf/$part.lean" ;;
        *) source_file="Rust/Leaf/$part.lean" ;;
    esac
    lean -DwarningAsError=true -o "$build/Rust/Leaf/$part.olean" "$source_file"
done
lean -DwarningAsError=true -o "$build/Rust/Public.olean" "$build/Rust/Public.lean"
for part in Arithmetic Statement Fields EntryCodec InnerCodec InnerParser EntryParser InnerFrame \
    FrameGate Dispatch CompressionWords Framing Absorption Observe PublicChannel Begin Cursor FieldTrial Draw Positions Replay Wire Anchors First Knowledge; do
    lean -DwarningAsError=true -o "$build/Rust/$part.olean" "Rust/$part.lean"
done
lean -DwarningAsError=true AuditRust.lean
