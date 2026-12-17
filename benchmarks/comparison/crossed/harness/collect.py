import csv, json
from pathlib import Path
from statistics import median, mean
import sys

out = Path(__file__).resolve().parents[1]
out.mkdir(exist_ok=True)
root = Path(sys.argv[1])
devices = {"iphone": "iPhone 16", "mac": "MacBook Air M4"}
systems = {
    "fast": "R1CS + Mixing Fast",
    "compact": "R1CS + Mixing Compact",
    "rsm2": "R1CS + Mixing",
    "hinoki": "Hinoki + Placement",
}


def write(name, rows):
    with (out / (name + ".csv")).open("w") as f:
        w = csv.DictWriter(
            f,
            fieldnames=list(dict.fromkeys(k for a in rows for k in a)),
            lineterminator="\n",
        )
        w.writeheader()
        for a in rows:
            w.writerow(
                {k: round(v, 6) if isinstance(v, float) else v for k, v in a.items()}
            )


runs = []
parts = []
phases = []
measure = []
summ = []
for platform, dev in devices.items():
    for system, sys in systems.items():
        h = system == "hinoki"
        group = []
        for w in [1, 4, 6, 8, 10]:
            key = dict(device=dev, profile=sys, workers=w)
            g = []
            pt = []
            for i in range(1, 6):
                x = json.loads(
                    (
                        root
                        / platform
                        / "samples"
                        / system
                        / str(i)
                        / f"{system}@1-{w}.json"
                    ).read_text()
                )
                assert x["workers"] == w
                if platform == "iphone":
                    assert (
                        not x["low_power"]
                        and x["model"] == "iPhone17,3"
                        and x["status"] == "verified"
                    )
                    d = x["series"]
                    (r,) = d["samples"]
                    assert (
                        d["case"] == system and w == d["verify_workers"] == d["workers"]
                    )
                    assert (
                        x["thermal_before"]
                        == x["thermal_after"]
                        == r["thermal_before"]
                        == r["thermal_after"]
                        == 0
                    )
                    if h:
                        assert (
                            d["halo2"] == "9a210b2287e187a3700e2582fe8e87203807939c"
                            and d["orchard"]
                            == "b1914ed266ba738fe560aa1ad8272015daef4d0f"
                            and d["packed_words"] == 32768
                        )
                    else:
                        tag, blowups, cap = {
                            "fast": ("MXF2", [8, 32, 1024], 99386),
                            "compact": ("MXC2", [32, 128, 1024], 75002),
                            "rsm2": ("MXM2", [16, 64, 1024], 83578),
                        }[system]
                        assert (
                            d["wire"] == tag
                            and d["blowups"] == blowups
                            and r["max_bytes"] == cap
                        )
                        assert (
                            d["digest"]
                            == Path("fixtures/recovery/kernel.blake3")
                            .read_text()
                            .strip()
                        )
                    peak = d["proof_sampled_bytes"]
                    life = x["peak_footprint_through_proof_bytes"]
                else:
                    d = r = x
                    assert x["profile"] == system
                    peak = d["peak_prove_bytes"]
                    life = d["through_proof_peak_bytes"]
                prep, p, v = d["prep_ms"], r["prove_ms"], r["verify_ms"]
                assert min(prep, p, v, peak, life, r["bytes"]) > 0
                ident = dict(**key, trial=i)
                g.append(
                    dict(
                        **ident,
                        prep_ms=prep,
                        prove_ms=p,
                        verify_ms=v,
                        first_proof_ms=prep + p,
                        through_verify_ms=prep + p + v,
                        proof_bytes=r["bytes"],
                        proving_peak_bytes=peak,
                        through_proof_peak_bytes=life,
                        thermal_before=x.get("thermal_before"),
                        thermal_after=x.get("thermal_after"),
                        load_ms=d.get("load_ms"),
                        setup_ms=d.get("setup_ms"),
                    )
                )
                a = [n / 1e6 for n in d["phase_ns"]]
                assert len(a) == 20 and (
                    0 < a[18] <= a[16] <= a[13] and 0 < a[19] < a[5]
                    if h
                    else a[2] > 0 and 0 < a[11] <= a[9]
                )
                pm = dict(
                    witness=a[0],
                    commit=a[1],
                    inner=a[3] + a[4] + (a[5] - a[15] if h else 0),
                    outer=a[5] - a[1] if not h else a[15],
                )
                vm = dict(
                    inner=a[6]
                    + a[7]
                    + (a[8] - a[14] - a[18] - a[9] - a[10] if h else 0),
                    outer=a[14] if h else a[8],
                    evaluation=a[9] + a[10] + (a[18] if h else 0),
                )
                pm["other"] = p - sum(pm.values())
                vm["other"] = v - sum(vm.values())
                assert min(*pm.values(), *vm.values()) > 0
                metrics = {}
                for prefix, total, fields in [("prove", p, pm), ("verify", v, vm)]:
                    metrics[prefix + "_ms"] = total
                    for field, num in fields.items():
                        metrics[prefix + "_" + field + "_ms"] = num
                more = (
                    dict(
                        p_full_opening_call=a[5],
                        p_opening_except_beep=a[5] - a[15],
                        p_arithmetic=a[3],
                        p_bits_claim=a[4],
                        p_beep=a[15],
                        v_arithmetic_incl_projection=a[6],
                        v_bits_claim_incl_weights=a[7],
                        v_project_factors=a[9],
                        v_evaluate_weights=a[10],
                        v_bitz=a[12],
                        v_opening_incl_binary=a[8],
                        v_binary_batch_switch=a[13],
                        v_beep=a[14],
                        v_masked_binary=a[16],
                        v_ring_switch=a[17],
                        v_binary_project=a[18],
                        p_binary_project=a[19],
                    )
                    if h
                    else dict(
                        p_all_commitments=a[1] + a[2],
                        p_outer_except_commits=a[5] - a[1] - a[2],
                        p_initial_commit=a[1],
                        p_later_commits=a[2],
                        p_inner_core=a[3],
                        p_bridge_wire=a[4],
                        v_inner_transcript=a[6],
                        v_crossing=a[7],
                        v_linear_with_eq=a[9],
                        v_outer_terms=a[10],
                        v_circuit_terminal=a[11],
                    )
                )
                more["commit_and_outer"] = pm["commit"] + pm["outer"]
                metrics.update({key + "_ms": val for key, val in more.items()})
                pt.append(
                    dict(**ident, prep_ms=prep, first_proof_ms=prep + p, **metrics)
                )
            phases.append(
                dict(
                    **key,
                    trials=5,
                    **{k: mean(t[k] for t in pt) for k in pt[0] if k.endswith("_ms")},
                )
            )
            parts.extend(pt)
            group.extend(g)
            measure.append(
                dict(
                    **key,
                    launches=len(g),
                    **{
                        "median_" + k: median(r[k] for r in g) for k in list(g[0])[4:12]
                    },
                    **{
                        "max_" + k: max(r[k] for r in g)
                        for k in ["proving_peak_bytes", "through_proof_peak_bytes"]
                    },
                )
            )
        peak = max(group, key=lambda r: r["proving_peak_bytes"])
        summ.append(
            dict(
                device=dev,
                profile=sys,
                launches=len(group),
                median_proof_bytes=median(r["proof_bytes"] for r in group),
                max_proving_peak_bytes=peak["proving_peak_bytes"],
                workers_at_peak=peak["workers"],
                max_through_proof_peak_bytes=max(
                    r["through_proof_peak_bytes"] for r in group
                ),
            )
        )
        runs.extend(group)
for name, items in [
    ("measurements", measure),
    ("summary", summ),
    ("runs", runs),
    ("phase-trials", parts),
    ("phases", phases),
]:
    write(name, items)
for row in measure:
    if (row["device"], int(row["workers"])) in [
        ("iPhone 16", 6),
        ("MacBook Air M4", 8),
    ]:
        print(
            *list(row.values())[:4],
            *[round(float(x), 2) for x in list(row.values())[4:10]],
        )
print(*summ, sep="\n")

initial = []
for d, label in devices.items():
    for sys, name in systems.items():
        raw = json.loads((root / f"{d}/samples/{sys}/0/{sys}@1-6.json").read_text())
        if d == "iphone":
            assert raw["status"] == "verified"
        data = raw.get("series", raw)
        r = data["samples"][0] if d == "iphone" else raw
        assert raw["workers"] == 6 and r["bytes"] > 0
        initial.append(
            dict(
                device=label,
                profile=name,
                workers=6,
                prep_ms=data["prep_ms"],
                prove_ms=r["prove_ms"],
                verify_ms=r["verify_ms"],
                first_proof_ms=data["prep_ms"] + r["prove_ms"],
                proof_bytes=r["bytes"],
            )
        )
write("initial-launches", initial)

# Keep the per-launch environment separate so the six original tables
# retain exactly the same schema as the controls.
conditions = []
tokens = set()
for platform, device in devices.items():
    for profile, label in systems.items():
        for trial in range(6):
            for w in [6] if trial == 0 else [1, 4, 6, 8, 10]:
                raw = json.loads(
                    (
                        root
                        / platform
                        / "samples"
                        / profile
                        / str(trial)
                        / f"{profile}@1-{w}.json"
                    ).read_text()
                )
                if platform == "iphone":
                    assert raw["run_id"] not in tokens
                    tokens.add(raw["run_id"])
                    assert raw["status"] == "verified" and not raw["low_power"]
                    (sample,) = raw["series"]["samples"]
                    assert raw["thermal_before"] == raw["thermal_after"] == 0
                    assert sample["thermal_before"] == sample["thermal_after"] == 0
                    assert raw["series"]["case"] == profile
                    assert raw["series"]["verify_workers"] == w
                else:
                    assert 0 <= raw["prior_cpu_pct"] <= 100 and raw["profile"] == profile
                assert raw["bytes"] % 32 == (6 if profile == "hinoki" else 26)
                if profile != "hinoki":
                    cap = {"fast": 99386, "compact": 75002, "rsm2": 83578}[profile]
                    assert 0 < raw["bytes"] <= cap
                conditions.append(
                    dict(
                        device=device,
                        profile=label,
                        workers=w,
                        trial=trial,
                        prior_cpu_pct=raw.get("prior_cpu_pct"),
                        thermal_before=raw.get("thermal_before"),
                        thermal_after=raw.get("thermal_after"),
                        low_power=raw.get("low_power"),
                        cooldown_seconds=raw.get("cooldown_seconds"),
                    )
                )
assert len(conditions) == 208 and len(tokens) == 104
write("conditions", conditions)
