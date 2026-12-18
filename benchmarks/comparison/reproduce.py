"""Run one system at a time, without changing the repository's prover or fixtures."""

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PHONE = HERE.parent / "joinsplit_phone"
TARGET = ROOT / "target"
PINS = {
    "orchard": ("zcash", "b1914ed266ba738fe560aa1ad8272015daef4d0f"),
    "halo2": ("zcash", "687299c0d0002c7cc9521eb68eef061ad8ff9f05"),
}
# The Zcash pin with faster key construction and parallel binary projection.
FORK = ("suyash67", "9a210b2287e187a3700e2582fe8e87203807939c")
HALO2_PATCH = """
[patch."https://github.com/zcash/halo2.git"]
halo2_proofs = { path = "pinned/halo2_proofs" }
halo2_gadgets = { path = "pinned/halo2_gadgets" }
halo2_poseidon = { path = "pinned/halo2_poseidon" }
"""
PHONE_DIR = "/data/local/tmp/epoch-comparison"
# LLVM's cortex-x3 omits the crypto extensions. Qualcomm kernels do not expose SVE.
ANDROID_CPU = "-C target-cpu=cortex-x3 -C target-feature=+aes,+sha2,+sha3,-sve,-sve2"


def upstream(name, dest, source=None):
    cache = TARGET / "benchmark-sources" / name
    owner, pin = source or PINS[name]
    if not cache.exists():
        subprocess.run(["git", "init", "-q", cache], check=True)
    git = ["git", "-C", cache]
    if subprocess.run(
        [*git, "cat-file", "-e", pin + "^{commit}"], capture_output=True
    ).returncode:
        subprocess.run(
            [*git, "fetch", "--depth=1", f"https://github.com/{owner}/{name}.git", pin],
            check=True,
        )
    dest.mkdir()
    archive = dest.with_suffix(".tar")
    subprocess.run([*git, "archive", "-o", archive, pin], check=True)
    subprocess.run(["tar", "-xf", archive, "-C", dest], check=True)
    archive.unlink()


def replace(path, old, new, count=1):
    text = path.read_text()
    if text.count(old) != count:
        raise ValueError(f"unexpected source in {path} for {old!r}")
    path.write_text(text.replace(old, new))


def stage_epoch(dest):
    """Use the checked-out prover, schedule and fixtures together."""
    dest.mkdir()
    for name in ("src", "fixtures"):
        shutil.copytree(ROOT / name, dest / name)
    for name in ("Cargo.toml", "Cargo.lock"):
        shutil.copyfile(ROOT / name, dest / name)


def stage_hinoki(dest, platform, fork=False):
    dest.mkdir()
    upstream("orchard", dest / "orchard")
    shutil.copyfile(HERE / platform / "Cargo.toml.in", dest / "Cargo.toml")
    shutil.copyfile(HERE / platform / "Cargo.lock", dest / "Cargo.lock")
    # Both wrappers check the public input while preparing the fixture.
    shutil.copyfile(ROOT / "fixtures/recovery/public.bin", dest / "public.bin")
    anchor = "        let circuit = circuit.with_blake2b::<true>();"
    replace(
        dest / "orchard/src/circuit/recovery/testing.rs",
        anchor,
        (HERE / "check_public.inc").read_text() + anchor,
    )
    halo2 = FORK if fork else PINS["halo2"]
    if platform == "cli" or fork:
        upstream("halo2", dest / "pinned", halo2)
    if platform == "iphone":
        lib = dest / "lib.rs"
        shutil.copyfile(HERE / "iphone/hinoki.rs", lib)
        replace(lib, "@HALO2_REV@", halo2[1])
        replace(lib, "@ORCHARD_REV@", PINS["orchard"][1])
    if fork:
        # The fork hashes on the pool, so BLAKE3 gains one dependency.
        lock = dest / "Cargo.lock"
        used = ' "constant_time_eq 0.6.2",\n "cpufeatures",\n'
        replace(lock, used + "]", used + ' "rayon-core",\n]')
        if platform == "iphone":
            # The CLI manifest already takes Halo 2 from the staged copy.
            with open(dest / "Cargo.toml", "a") as manifest:
                manifest.write(HALO2_PATCH)
            pin = PINS["halo2"][1]
            git = f'source = "git+https://github.com/zcash/halo2.git?rev={pin}#{pin}"\n'
            replace(lock, git, "", 3)


def stage_cli(work, profile, fork):
    """Stage one profile with the shared command-line driver."""
    hinoki = profile == "hinoki"
    crate = work / profile
    if hinoki:
        stage_hinoki(crate, "cli", fork)
    else:
        stage_epoch(crate)
    src = crate / ("src" if hinoki else "examples")
    src.mkdir(exist_ok=True)
    shutil.copyfile(
        HERE / "cli/driver.rs", src / ("main.rs" if hinoki else "session.rs")
    )
    case = HERE / "cli" / f"{profile}.rs"
    shutil.copyfile(case, src / "case.rs")
    build = ["cargo", "build", "--release", "--locked"]
    if not hinoki:
        build += ["--example", "session"]
    return crate, build, "hinoki-bench" if hinoki else "examples/session"


COLUMNS = (
    "profile,workers,run,prep_ms,prove_ms,verify_ms,proof_bytes,"
    "proving_peak_bytes,through_proof_peak_bytes"
)


def build_cli(work, profile, fork, platform):
    android = platform == "android"
    target = (
        TARGET / ("benchmark-build-android" if android else "benchmark-build") / profile
    )
    env = dict(
        os.environ,
        CARGO_TARGET_DIR=str(target),
        RUSTFLAGS=ANDROID_CPU if android else "-C target-cpu=native",
        CARGO_PROFILE_RELEASE_LTO="thin",
        CARGO_PROFILE_RELEASE_CODEGEN_UNITS="1",
    )
    if android:
        if "ANDROID_NDK_HOME" not in os.environ:
            sys.exit("Set ANDROID_NDK_HOME to an Android NDK")
        ndk = Path(os.environ["ANDROID_NDK_HOME"])
        compiler = next(
            ndk.glob("toolchains/llvm/prebuilt/*/bin/aarch64-linux-android30-clang"),
            None,
        )
        if compiler is None:
            sys.exit(f"Missing Android ARM64 compiler under {ndk}")
        env.update(
            CARGO_TARGET_AARCH64_LINUX_ANDROID_LINKER=str(compiler),
            CC_aarch64_linux_android=str(compiler),
            AR_aarch64_linux_android=str(compiler.with_name("llvm-ar")),
        )
    crate, build, name = stage_cli(work, profile, fork)
    if android:
        build += ["--target", "aarch64-linux-android"]
        target /= "aarch64-linux-android"
    subprocess.run(build, cwd=crate, env=env, check=True)
    return target / "release" / name


def adb(*command):
    return subprocess.check_output(["adb", *command], text=True).strip()


def push_circuit(circuit):
    """A rebuilt image can have the same size as the previous one."""
    dest = f"{PHONE_DIR}/circuits/recovery.bin"
    remote = adb("shell", f"sha256sum {dest} 2>/dev/null || true").split()
    if not remote or remote[0] != hashlib.sha256(circuit.read_bytes()).hexdigest():
        adb("push", str(circuit), dest)


def thermal():
    """Android's thermal status, and whether the kernel has lowered a frequency limit."""
    status = re.search(r"Thermal Status: (\d+)", adb("shell", "dumpsys thermalservice"))
    cpus = "/sys/devices/system/cpu/cpu*/cpufreq/"
    limits = adb("shell", f"cat {cpus}scaling_max_freq {cpus}cpuinfo_max_freq").split()
    if not status or not limits or len(limits) % 2:
        raise ValueError("incomplete Android thermal or CPU frequency readings")
    half = len(limits) // 2
    return int(status[1]), limits[:half] != limits[half:]


def android_launch(profile, workers, run):
    # Wait up to 90 seconds for the phone to stop throttling.
    for attempt in range(10):
        if attempt:
            time.sleep(10)
        before, limited = thermal()
        if not before and not limited:
            break
    else:
        print(f"Run {run} at {workers} workers starts throttled", file=sys.stderr)
    line = adb(
        "shell",
        f"cd {PHONE_DIR} && RAYON_NUM_THREADS={workers} ./{profile} {workers}",
    )
    return f"{line},{before},{thermal()[0]}"


def cli(work, args):
    profile = args.profile
    binary = build_cli(work, profile, args.halo2 == "fork", args.platform)
    android = args.platform == "android"
    if android:
        adb("shell", f"mkdir -p {PHONE_DIR}/circuits")
        adb("push", str(binary), f"{PHONE_DIR}/{profile}")
        if profile == "epoch":
            push_circuit(ROOT / "circuits/recovery.bin")
    print(COLUMNS + (",thermal_before,thermal_after" if android else ""))
    repeats = args.repeats or (3 if profile == "hinoki" else 5)
    for run in range(1, repeats + 1):
        for w in args.workers:
            if android:
                line = android_launch(profile, w, run)
            else:
                line = subprocess.check_output(
                    [binary, str(w)],
                    cwd=ROOT,
                    env=dict(os.environ, RAYON_NUM_THREADS=str(w)),
                    text=True,
                ).strip()
            print(f"{profile},{w},{run},{line}", flush=True)


def iphone(work, args):
    profile = args.profile
    if profile == "hinoki":
        stage_hinoki(work / profile, "iphone", args.halo2 == "fork")
    subprocess.run(
        [sys.executable, PHONE / "build.py", "--work", work, "--profile", profile],
        check=True,
    )
    if args.workers == [1, 4, 6, 8, 10] and args.repeats is None:
        blocks = [[6, 1, 8, 4, 10], [10, 4, 6, 8, 1], [8, 10, 1, 6, 4], [6], [6]]
    else:
        blocks = [args.workers] * (args.repeats or 1)
    launches = [(str(i), counts) for i, counts in enumerate(blocks, 1)]
    if profile != "hinoki" and args.repeats is None:
        launches.insert(0, ("warmup", [blocks[0][0]]))
    for i, (name_of_block, counts) in enumerate(launches):
        subprocess.run(
            [
                sys.executable,
                PHONE / "device.py",
                *[f"{profile}@1/{w}" for w in counts],
                "--work",
                work,
                "--output",
                work / "results" / name_of_block,
                "--cool",
                "--device",
                args.device,
                "--bundle",
                args.bundle,
                "--team",
                args.team,
                *([] if i == 0 else ["--skip-install"]),
            ],
            check=True,
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("platform", choices=["mac", "iphone", "android"])
    parser.add_argument("profile", choices=["epoch", "hinoki"])
    parser.add_argument("--workers", nargs="+", type=int, default=[1, 4, 6, 8, 10])
    parser.add_argument("--repeats", type=int)
    parser.add_argument("--halo2", choices=["fork", "upstream"], default="fork")
    for key in ("device", "bundle", "team"):
        parser.add_argument("--" + key)
    args = parser.parse_args()
    if (args.repeats is not None and args.repeats < 1) or min(args.workers) < 1:
        parser.error("workers and repeats must be positive")
    if args.halo2 == "upstream" and args.profile != "hinoki":
        parser.error("--halo2 applies to the hinoki profile")
    if args.platform == "iphone" and not all((args.device, args.bundle, args.team)):
        parser.error("iPhone runs require --device, --bundle and --team")
    TARGET.mkdir(exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="comparison-", dir=TARGET))
    print(f"Benchmark directory: {work}", file=sys.stderr)
    if args.platform == "iphone":
        iphone(work, args)
    else:
        cli(work, args)


if __name__ == "__main__":
    main()
