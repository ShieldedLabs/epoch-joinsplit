"""Rebuild the instrumented December controls, then apply the two benchmark ports."""

from pathlib import Path
import importlib.util
import shutil
import subprocess
import sys

from instrument import instrument

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
RUNNER = "399e696db6c1e9cad3033171967ba977734b798a"
WORK = ROOT / "target" / "cross-replay"


def run(*args, **kwargs):
    subprocess.run(args, check=True, **kwargs)


def runner():
    archived = WORK / "control"
    archived.mkdir()
    archive = WORK / "control.tar"
    run(
        "git",
        "-C",
        ROOT,
        "archive",
        "-o",
        archive,
        RUNNER,
        "benchmarks/comparison",
        "benchmarks/joinsplit_phone",
    )
    run("tar", "-xf", archive, "-C", archived)
    archive.unlink()
    path = archived / "benchmarks/comparison/reproduce.py"
    spec = importlib.util.spec_from_file_location("control", path)
    control = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(control)
    control.ROOT = ROOT
    control.TARGET = ROOT / "target"
    return control


def prepare(control, name):
    hinoki = name == "hinoki"
    profile = "current-" + name if name in ("fast", "compact") else name
    crate, _, _ = control.stage_cli(WORK, profile, "mac", True)
    if name != profile:
        crate = crate.rename(WORK / name)
    instrument(
        crate,
        crate / ("src/main.rs" if hinoki else "examples/session.rs"),
        hinoki,
        False,
    )
    phone = control.PHONE
    app = WORK / "iphone" / name
    if hinoki:
        control.stage_hinoki(app, "iphone", True)
        instrument(app, app / "lib.rs", True, True)
    else:
        app.mkdir()
        for f in ("Cargo.toml", "Cargo.lock", "lib.rs"):
            shutil.copyfile(phone / f, app / f)
        control.replace(app / "Cargo.toml", 'path = "../.."', f'path = "../../{name}"')
        control.replace(
            app / "lib.rs",
            "if case != wire.to_ascii_lowercase()",
            f'if case != "{name}"',
        )
        # The Mac and iPhone drivers share one instrumented crate.
        control.replace(
            app / "lib.rs",
            '"samples":samples',
            '"phase_ns":epoch_joinsplit::PROFILE.each_ref().map(|x|x.load(std::sync::atomic::Ordering::Relaxed)),"samples":samples',
        )
    fixture = app / "Fixture"
    fixture.mkdir()
    if not hinoki:
        for f in ("public.bin", "private.bin"):
            shutil.copyfile(crate / "fixtures/recovery" / f, fixture / f)
        shutil.copyfile(ROOT / "circuits/recovery.iwk", fixture / "recovery.iwk")
    project = app / "JoinSplitBench.xcodeproj"
    shutil.copytree(phone / project.name, project)
    if hinoki:
        control.replace(
            project / "project.pbxproj", "libphone_rsm1.a", "libphone_hinoki.a"
        )
    shutil.copyfile(phone / "Main.m", app / "Main.m")


if __name__ == "__main__":
    WORK.mkdir()
    (WORK / "mac").mkdir()
    (WORK / "iphone").mkdir()
    control = runner()
    for name in ("rsm2", "fast", "compact", "hinoki"):
        prepare(control, name)
        run(
            sys.executable,
            HERE / ("place.py" if name == "hinoki" else "mix.py"),
            WORK / name,
        )
        if name == "hinoki":
            run(sys.executable, HERE / "place.py", WORK / "iphone/hinoki")
        run(sys.executable, HERE / "negative.py", WORK / name)
