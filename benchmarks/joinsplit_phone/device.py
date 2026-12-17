import argparse
import fcntl
import json
import shutil
import subprocess
import time
import uuid
from pathlib import Path

HERE = Path(__file__).resolve().parent
repo = HERE.parent.parent
parser = argparse.ArgumentParser(
    description="Install the Recovery app, then run the named cases sequentially."
)
parser.add_argument(
    "cases", nargs="+", help="case/worker-count, for instance rsm3@1/1 rsm3@1/8"
)
parser.add_argument("--work", type=Path, required=True)
parser.add_argument("--output", type=Path, required=True)
parser.add_argument("--device", required=True)
parser.add_argument("--bundle", required=True)
parser.add_argument("--team", required=True)
parser.add_argument(
    "--skip-install",
    action="store_true",
    help="Reuse the signed app installed by an earlier block of the same run.",
)
parser.add_argument(
    "--cool",
    action="store_true",
    help="Wait up to 90 seconds for nominal thermal state before each measurement.",
)
args = parser.parse_args()
profile = args.cases[0].split("@")[0].split("/")[0]
if profile not in {"rsm1", "rsm2", "rsm3", "fast", "compact", "hinoki"} or any(
    key.split("@")[0].split("/")[0] != profile for key in args.cases
):
    parser.error("select one profile per launch group")
root = args.work.resolve()
out = args.output.resolve()
out.mkdir(parents=True, exist_ok=True)
device, bundle, team = args.device, args.bundle, args.team


def ctl(*args, check=True):
    r = subprocess.run(
        ["xcrun", "devicectl", *args], capture_output=True, text=True, timeout=100
    )
    if r.returncode and check:
        raise RuntimeError((r.stdout + r.stderr)[-2400:])
    return r


def install():
    p = root / profile
    project = p / "JoinSplitBench.xcodeproj"
    dest = p / "xcode"
    with (p / "xcode.log").open("w") as log:
        subprocess.run(
            [
                "xcodebuild",
                "-quiet",
                "-project",
                project,
                "-scheme",
                "JoinSplitBench",
                "-configuration",
                "Release",
                "-destination",
                "generic/platform=iOS",
                "-derivedDataPath",
                dest,
                "-allowProvisioningUpdates",
                "INFOPLIST_KEY_UIApplicationSceneManifest_Generation=YES",
                "DEVELOPMENT_TEAM=" + team,
                "PRODUCT_BUNDLE_IDENTIFIER=" + bundle,
                "LIBRARY_SEARCH_PATHS=" + str(p / "target/aarch64-apple-ios/release"),
                "build",
            ],
            stdout=log,
            stderr=subprocess.STDOUT,
            check=True,
        )
    ctl(
        "device",
        "install",
        "app",
        "--device",
        device,
        str(dest / "Build/Products/Release-iphoneos/JoinSplitBench.app"),
    )


def run(name, w):
    # devicectl occasionally loses the PID when replacing a foreground app.
    # Retry only this launch error, with a new token so an old result cannot
    # be counted. Never retry a failed proof or an interrupted measurement.
    for attempt in range(3):
        token = "js-" + uuid.uuid4().hex[:12]
        launch = ctl(
            "device",
            "process",
            "launch",
            "--device",
            device,
            "--terminate-existing",
            bundle,
            name,
            str(w),
            token,
            *(["cool"] if args.cool else []),
            check=False,
        )
        if launch.returncode == 0:
            break
        error = launch.stdout + launch.stderr
        if attempt == 2 or "CoreDeviceError error 10004" not in error:
            raise RuntimeError(error[-2400:])
        print(f"Retrying launch of {name}/{w} after missing PID", flush=True)
        time.sleep(3)
    dest = root / (token + ".json")
    last = ""
    for i in range(110):
        time.sleep(2)
        r = ctl(
            "device",
            "copy",
            "from",
            "--device",
            device,
            "--domain-type",
            "appDataContainer",
            "--domain-identifier",
            bundle,
            "--source",
            "Documents/" + token + ".json",
            "--destination",
            str(dest),
            check=False,
        )
        if r.returncode == 0:
            d = json.loads(dest.read_text())
            assert d["run_id"] == token
            if d["status"] != last:
                print(name, w, d, flush=True)
                last = d["status"]
            if last != "running":
                shutil.copyfile(dest, out / f"{name}-{w}.json")
                if last == "failed":
                    raise RuntimeError(f"case failed: {name}/{w}")
                return
        if i >= 2 and i % 2 == 0:
            proc = ctl("device", "info", "processes", "--device", device, check=False)
            if proc.returncode == 0 and "JoinSplitBench" not in proc.stdout:
                if dest.exists():
                    shutil.copyfile(dest, out / f"{name}-{w}-interrupted.json")
                print("process exited without result", name, w, flush=True)
                raise RuntimeError(f"process stopped before reporting {name}/{w}")
    raise RuntimeError(f"timeout {name}/{w}")


if __name__ == "__main__":
    lock = (root / "phone.lock").open("a")
    fcntl.flock(lock, fcntl.LOCK_EX)
    if not args.skip_install:
        install()
    for key in args.cases:
        n, w = key.split("/")
        run(n, int(w))
