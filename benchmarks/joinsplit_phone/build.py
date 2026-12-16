"""Stage the Recovery JoinSplit benchmark and compile it for the attached iPhone."""

import argparse
import os
import shutil
import subprocess
from pathlib import Path

here = Path(__file__).resolve().parent
repo = here.parent.parent
parser = argparse.ArgumentParser(description=__doc__)
args = parser.parse_args()
work = repo / "target/phone" / "rsm1"
fixture = work / "Fixture"
fixture.mkdir(parents=True, exist_ok=True)
for name in ["public.bin", "private.bin"]:
    shutil.copyfile(repo / "fixtures/recovery" / name, fixture / name)
shutil.copyfile(repo / "circuits/recovery.iwk", fixture / "recovery.iwk")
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
        "--locked",
        "--release",
        "--target",
        "aarch64-apple-ios",
    ],
    cwd=here,
    check=True,
    env=dict(
        os.environ,
        CARGO_TARGET_DIR=str(work / "target"),
        SDKROOT=sdk,
        IPHONEOS_DEPLOYMENT_TARGET="18.0",
        RUSTFLAGS="-C target-cpu=apple-a17",
    ),
)
