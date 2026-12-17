set -eu
cd "${3:-target/cross-replay}"
if [ "$2" = mac ]; then
 export CARGO_TARGET_DIR="$PWD/mac/build-$1" RUSTFLAGS="-C target-cpu=native" CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1
 if [ "$1" = hinoki ]; then
 cd hinoki; cargo build --locked --release --offline; cp "$CARGO_TARGET_DIR/release/hinoki-bench" ../mac/hinoki
 else
 cd "$1"; cargo build --locked --release --offline --example session; cp "$CARGO_TARGET_DIR/release/examples/session" "../mac/$1"
 fi
else
 export SDKROOT="$(xcrun --sdk iphoneos --show-sdk-path)" IPHONEOS_DEPLOYMENT_TARGET=18.0 RUSTFLAGS="-C target-cpu=apple-a17"
 export CARGO_TARGET_DIR="$PWD/ios-build-$1"
 cd "iphone/$1"
 cargo build --locked --offline --release --target aarch64-apple-ios
 mkdir -p target/aarch64-apple-ios/release
 lib=libphone_rsm1.a
 if [ "$1" = hinoki ]; then lib=libphone_hinoki.a; fi
 cp "$CARGO_TARGET_DIR/aarch64-apple-ios/release/$lib" target/aarch64-apple-ios/release/
fi
