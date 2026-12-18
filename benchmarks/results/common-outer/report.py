"""Summarize paired samples. Arithmetic means keep the phase breakdown additive."""
from pathlib import Path
import csv
from statistics import mean, median
import sys

path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("eight.csv")
with path.open() as f:
    data = list(csv.DictReader(f))
assert len(data) and len(data) % 4 == 0 and len({r["workers"] for r in data}) == 1
names = ["ironwood", "hinoki"]
for j, r in enumerate(data):
    pair, order = divmod(j, 2)
    assert int(r["pair"]) == pair and int(r["order"]) == order
    assert r["scheme"] == names[order ^ (pair % 2)]
    assert int(r["prove_ns"]) == sum(
        int(r[k + "_ns"]) for k in ("witness", "commit", "inner", "outer")
    )
    assert int(r["total_b"]) == sum(int(r[k + "_b"]) for k in ("inner", "outer", "tag"))


def values(name, field):
    return [
        int(r[field]) / (1e6 if field.endswith("_ns") else 1)
        for r in data
        if r["scheme"] == name
    ]


print(len(data) // 2, "pairs,", data[0]["workers"], "workers")
print("                      Ironwood      Hinoki       I - H")
for field in list(data[0])[4:]:
    a, b = (mean(values(n, field)) for n in names)
    print(f"{field.replace('_ns','_ms'):18} {a:11.3f} {b:11.3f} {a-b:11.3f}")
for field in ("prove_ns", "verify_ns"):
    a, b = (values(n, field) for n in names)
    print(
        field,
        "medians in ms",
        median(a),
        median(b),
        "Ironwood faster in",
        sum(x < y for x, y in zip(a, b)),
        "pairs",
    )
