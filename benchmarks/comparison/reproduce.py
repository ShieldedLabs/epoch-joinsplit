"""Run one system at a time, without changing the repository's prover or fixtures."""

import argparse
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
# Wire tag, first two log lengths, query counts, work bits, maximum bytes.
VARIANTS = {
    "fast": ("RSF1", (19, 17), (78, 47), 14, 98444),
    "compact": ("RSC1", (21, 19), (45, 32), 18, 74060),
}
# These slide labels refer to the measured RSM2 implementation.
CURRENT = {"current-fast": ("RSF2", 99_372), "current-compact": ("RSC2", 74_988)}
HISTORICAL = ("default", *VARIANTS)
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


def stage_historical(dest, profile):
    # The RSM3 rank certificate is specific to the standard query counts.
    base = ("621562a2937939814017682dd7b204318a342828" if profile in HISTORICAL
            else "0065fe2995c9fca7b3bbb6ea4d149451915d0143")
    archive = dest.with_suffix(".tar")
    subprocess.run(
        [
            "git", "-C", ROOT, "archive", "-o", archive, base,
            "src", "fixtures", "Cargo.toml", "Cargo.lock",
            "benchmarks/comparison/mac/epoch.rs", "benchmarks/joinsplit_phone/lib.rs",
        ],
        check=True,
    )
    subprocess.run(["tar", "-xf", archive, "-C", dest], check=True)
    archive.unlink()


def stage_epoch(dest, profile):
    dest.mkdir()
    current = profile not in HISTORICAL
    if profile == "rsm3":
        for name in ("src", "fixtures"):
            shutil.copytree(ROOT / name, dest / name)
        for name in ("Cargo.toml", "Cargo.lock"):
            shutil.copyfile(ROOT / name, dest / name)
    else:
        stage_historical(dest, profile)
    if profile in ("rsm3", "rsm2", "default"):
        return
    variant = profile.removeprefix("current-")
    tag, lengths, queries, work, size = VARIANTS[variant]
    if current:
        tag, size = CURRENT[profile]
    outer = dest / "src/outer/mod.rs"
    domain = f"benchmark/{tag}/rs/" + ("draw96/" if variant == "fast" else "") + "v1"
    text, n = re.subn(
        r'(pub const PROTOCOL_DOMAIN: &str = )"[^"]+";',
        rf'\1"{domain}";',
        outer.read_text(),
    )
    assert n == 1
    for field, pair in (
        ("log_n", lengths),
        ("queries", queries),
        ("query_bits", (work, work)),
    ):
        values = iter(pair)
        text, n = re.subn(
            rf"        {field}: [0-9]+,",
            lambda _: f"        {field}: {next(values)},",
            text,
            count=2,
        )
        assert n == 2
    outer.write_text(text)
    recovery = dest / "src/composition/recovery.rs"
    if current:
        replace(recovery, "83_564", str(size))
        replace(recovery, "RSM2", tag, 5)
        if variant == "fast":
            # Fast requests 78 distinct positions in its first stage.
            replace(
                dest / "src/transcript/cursor.rs",
                "let mut remaining = 64;",
                "let mut remaining = 96;",
            )
        return
    replace(recovery, "82_636", str(size))
    replace(recovery, "RSM1", tag, 6)
    if profile == "fast":
        replace(
            dest / "src/transcript.rs",
            "positions_oracle(log_n, count, 64,",
            "positions_oracle(log_n, count, 96,",
            2,
        )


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
    if platform == "mac" or fork:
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
            # The Mac manifest already takes Halo 2 from the staged copy.
            with open(dest / "Cargo.toml", "a") as manifest:
                manifest.write(HALO2_PATCH)
            pin = PINS["halo2"][1]
            git = f'source = "git+https://github.com/zcash/halo2.git?rev={pin}#{pin}"\n'
            replace(lock, git, "", 3)


def stage_cli(work, profile, platform, fork):
    """Stage one profile as a command-line crate with the platform's driver."""
    hinoki = profile == "hinoki"
    crate = work / profile
    if hinoki:
        stage_hinoki(crate, "mac", fork)
    else:
        stage_epoch(crate, profile)
    src = crate / ("src" if hinoki else "examples")
    src.mkdir(exist_ok=True)
    shutil.copyfile(
        HERE / platform / "driver.rs", src / ("main.rs" if hinoki else "session.rs")
    )
    case = HERE / "mac" / ("hinoki.rs" if hinoki else "epoch.rs")
    if not hinoki and profile in HISTORICAL:
        case = crate / case.relative_to(ROOT)
    shutil.copyfile(case, src / "case.rs")
    build = ["cargo", "build", "--release", "--locked"]
    if not hinoki:
        build += ["--example", "session"]
    return crate, build, "hinoki-bench" if hinoki else "examples/session"


COLUMNS = (
    "profile,workers,run,prep_ms,prove_ms,verify_ms,proof_bytes,"
    "proving_peak_bytes,through_proof_peak_bytes"
)


def mac(work, profile, workers, repeats, fork):
    crate, build, name = stage_cli(work, profile, "mac", fork)
    target = TARGET / "benchmark-build" / profile
    env = dict(
        os.environ,
        CARGO_TARGET_DIR=str(target),
        RUSTFLAGS="-C target-cpu=native",
        CARGO_PROFILE_RELEASE_LTO="thin",
        CARGO_PROFILE_RELEASE_CODEGEN_UNITS="1",
    )
    subprocess.run(build, cwd=crate, env=env, check=True)
    binary = target / "release" / name
    print(COLUMNS)
    for run in range(1, repeats + 1):
        for w in workers:
            line = subprocess.check_output(
                [binary, str(w)],
                cwd=ROOT,
                env=dict(os.environ, RAYON_NUM_THREADS=str(w)),
                text=True,
            )
            print(f"{profile},{w},{run},{line.strip()}", flush=True)


def adb(*command):
    return subprocess.check_output(["adb", *command], text=True).strip()


def thermal():
    """Android's thermal status, and whether the kernel has lowered a frequency limit."""
    status = re.search(r"Thermal Status: (\d+)", adb("shell", "dumpsys thermalservice"))
    cpus = "/sys/devices/system/cpu/cpu*/cpufreq/"
    limits = adb("shell", f"cat {cpus}scaling_max_freq {cpus}cpuinfo_max_freq").split()
    half = len(limits) // 2
    return int(status[1]), limits[:half] != limits[half:]


def android(work, profile, workers, repeats, fork):
    if "ANDROID_NDK_HOME" not in os.environ:
        sys.exit("Set ANDROID_NDK_HOME to an Android NDK")
    ndk = next(
        Path(os.environ["ANDROID_NDK_HOME"]).glob("toolchains/llvm/prebuilt/*/bin")
    )
    clang = str(ndk / "aarch64-linux-android30-clang")
    crate, build, name = stage_cli(work, profile, "android", fork)
    target = TARGET / "benchmark-build-android" / profile
    env = dict(
        os.environ,
        CARGO_TARGET_DIR=str(target),
        RUSTFLAGS=ANDROID_CPU,
        CARGO_PROFILE_RELEASE_LTO="thin",
        CARGO_PROFILE_RELEASE_CODEGEN_UNITS="1",
        CARGO_TARGET_AARCH64_LINUX_ANDROID_LINKER=clang,
        CC_aarch64_linux_android=clang,
        AR_aarch64_linux_android=str(ndk / "llvm-ar"),
    )
    subprocess.run(
        [*build, "--target", "aarch64-linux-android"], cwd=crate, env=env, check=True
    )
    adb("shell", f"mkdir -p {PHONE_DIR}/circuits")
    adb(
        "push",
        str(target / "aarch64-linux-android/release" / name),
        f"{PHONE_DIR}/{profile}",
    )
    circuit = ROOT / "circuits/recovery.iwk"
    size = f"stat -c %s {PHONE_DIR}/circuits/recovery.iwk 2>/dev/null || true"
    if profile != "hinoki" and adb("shell", size) != str(circuit.stat().st_size):
        adb("push", str(circuit), f"{PHONE_DIR}/circuits/recovery.iwk")
    print(COLUMNS + ",thermal_before,thermal_after")
    for run in range(1, repeats + 1):
        for w in workers:
            # Wait up to 90 seconds for the phone to stop throttling.
            for _ in range(9):
                before, limited = thermal()
                if not before and not limited:
                    break
                time.sleep(10)
            else:
                print(f"Run {run} at {w} workers starts throttled", file=sys.stderr)
            line = adb(
                "shell", f"cd {PHONE_DIR} && RAYON_NUM_THREADS={w} ./{profile} {w}"
            )
            print(f"{profile},{w},{run},{line},{before},{thermal()[0]}", flush=True)


def iphone(work, args):
    profile = args.profile
    name = "rsm1" if profile == "default" else profile.removeprefix("current-")
    app = work / name
    if profile == "hinoki":
        stage_hinoki(app, "iphone", args.halo2 == "fork")
    else:
        stage_epoch(work / "epoch", profile)
        app.mkdir()
        for f in ("Cargo.toml", "Cargo.lock", "lib.rs"):
            shutil.copyfile(PHONE / f, app / f)
        replace(app / "Cargo.toml", 'path = "../.."', 'path = "../epoch"')
        lib = app / "lib.rs"
        if profile in HISTORICAL:
            # Replay the historical prover API with its matching harness.
            shutil.copyfile(work / "epoch/benchmarks/joinsplit_phone/lib.rs", lib)
            replace(lib, ".num_threads(1)", ".num_threads(workers)")
            replace(lib, '"verify_workers":1', '"verify_workers":workers')
        if profile != "default":
            replace(lib, "if case != wire.to_ascii_lowercase()", f'if case != "{name}"')
    fixture = app / "Fixture"
    fixture.mkdir()
    if profile != "hinoki":
        for file in ("public.bin", "private.bin"):
            shutil.copyfile(ROOT / "fixtures/recovery" / file, fixture / file)
        shutil.copyfile(ROOT / "circuits/recovery.iwk", fixture / "recovery.iwk")
    project = app / "JoinSplitBench.xcodeproj"
    shutil.copytree(PHONE / project.name, project)
    if profile == "hinoki":
        replace(project / "project.pbxproj", "libphone_rsm1.a", "libphone_hinoki.a")
    shutil.copyfile(PHONE / "Main.m", app / "Main.m")
    sdk = subprocess.check_output(
        ["xcrun", "--sdk", "iphoneos", "--show-sdk-path"], text=True
    ).strip()
    subprocess.run(
        ["cargo", "build", "--release", "--locked", "--target", "aarch64-apple-ios"],
        cwd=app,
        check=True,
        env=dict(
            os.environ,
            CARGO_TARGET_DIR=str(app / "target"),
            SDKROOT=sdk,
            IPHONEOS_DEPLOYMENT_TARGET="18.0",
            RUSTFLAGS="-C target-cpu=apple-a17",
        ),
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
                *[f"{name}@1/{w}" for w in counts],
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
    parser.add_argument("profile", choices=["rsm3", "rsm2", *CURRENT, *HISTORICAL, "hinoki"])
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
        repeats = args.repeats or (3 if args.profile == "hinoki" else 5)
        run = mac if args.platform == "mac" else android
        run(work, args.profile, args.workers, repeats, args.halo2 == "fork")


if __name__ == "__main__":
    main()
