"""Compare update sizes and validation scores without treating local error as test KL."""

import sys, statistics, json, math
from pathlib import Path


def analysis(out):
    reports = {}
    for run, key in [("small", "S14"), ("1", "1"), ("2", "2")]:
        path = out / f"fit_{run}.json"
        if not path.exists():
            continue
        data = json.loads(path.read_text())
        report = reports[key] = {}
        for g in (48, 192):
            rows = [v for v in data.values() if v["groups"] == g]

            def mean(f):
                return sum(f(v) * v["rows"] for v in rows) / sum(
                    v["rows"] for v in rows
                )

            report[str(g)] = dict(
                projections=len(rows),
                group_selected=sum(v["index"] >= 3 for v in rows),
                rms_delta=math.sqrt(mean(lambda v: v["rms_delta"] ** 2)),
                clip_fraction=mean(lambda v: v["clip_fraction"]),
                median_cv_gain_vs_scalar=statistics.median(
                    1 - min(v["cv_sse"]) / min(v["cv_sse"][:3]) for v in rows
                ),
            )
    return reports


if __name__ == "__main__":
    results = analysis(Path(sys.argv[1]))
    print(json.dumps(results, indent=2))
