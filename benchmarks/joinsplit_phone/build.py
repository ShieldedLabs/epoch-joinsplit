"""Stage the Recovery JoinSplit benchmark and compile it for the attached iPhone."""

import argparse
import os
import shutil
import subprocess
from pathlib import Path

here = Path(__file__).resolve().parent
repo = here.parent.parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--work", type=Path, default=repo / "target/phone")
parser.add_argument("--profile", choices=["epoch", "hinoki"], default="epoch")
args = parser.parse_args()
work = args.work.resolve() / args.profile
# The comparison runner stages Hinoki with the public input embedded in its crate.
crate = here if args.profile == "epoch" else work
fixture = work / "Fixture"
fixture.mkdir(parents=True, exist_ok=True)
if args.profile == "epoch":
    for name in ["public.bin", "private.bin"]:
        shutil.copyfile(repo / "fixtures/recovery" / name, fixture / name)
    (fixture / "recovery.iwk").unlink(missing_ok=True)
    shutil.copyfile(repo / "circuits/recovery.bin", fixture / "recovery.bin")
shutil.copyfile(here / "Main.m", work / "Main.m")
shutil.copytree(
    here / "JoinSplitBench.xcodeproj",
    work / "JoinSplitBench.xcodeproj",
    dirs_exist_ok=True,
)
sdk = subprocess.check_output(
    ["xcrun", "--sdk", "iphoneos", "--show-sdk-path"], text=True
).strip()
subprocess.run(
    [
        "cargo",
        "build",
        "--manifest-path",
        crate / "Cargo.toml",
        "--locked",
        "--release",
        "--target",
        "aarch64-apple-ios",
    ],
    cwd=crate,
    check=True,
    env=dict(
        os.environ,
        CARGO_TARGET_DIR=str(work / "target"),
        SDKROOT=sdk,
        IPHONEOS_DEPLOYMENT_TARGET="18.0",
        RUSTFLAGS="-C target-cpu=apple-a17",
    ),
)
