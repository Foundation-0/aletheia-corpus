"""CPU-only numerical tests and replay of the recorded gates and power trace."""

import ast
import csv
import gzip
import hashlib
import json
import math
import os
import sys
from pathlib import Path
from statistics import mean

os.environ["CUDA_VISIBLE_DEVICES"] = ""
HERE = Path(__file__).resolve().parent
PRIOR = (
    HERE.parents[1] / "gpu_strike12_fullstack_observer_and_kv_bifurcation/deliverable"
)
sys.path[:0] = [str(HERE), str(PRIOR / "src")]
from gates import CANDIDATES, gates
from meter import integrate, aggregate


def check(ok, message):
    if not ok:
        raise ValueError(message)


def near(a, b):
    check(math.isclose(a, b, rel_tol=1e-10, abs_tol=1e-12), f"{a} != {b}")


def numeric():
    import torch
    from calibrate_cascade import estimate, folded, permute, spectrum

    torch.set_num_threads(1)
    s = torch.tensor([[0.5, 0.75], [1.0, 1.25], [1.5, 1.75]], dtype=torch.float16)
    g = torch.tensor([0.5, 2.0, 1.0])
    z = folded(s, g)
    check(
        z.nbytes == s.nbytes and z.dtype == s.dtype and z.data_ptr() != s.data_ptr(),
        "storage",
    )
    check(torch.equal(folded(s, torch.ones(3)), s), "identity")
    codes = torch.tensor([[2.0, -1.0], [-1.0, 2.0], [1.0, 1.0]])
    vector = torch.tensor([2.0, -1.0])
    check(
        torch.equal((z * codes) @ vector, g * ((s * codes) @ vector)),
        "exact dyadic case",
    )
    for bad in (torch.ones(2), torch.tensor([1.0, 1.0, float("inf")])):
        try:
            folded(s, bad)
        except ValueError:
            continue
        raise ValueError("invalid gain accepted")
    nonexact = torch.tensor([1.003, 1.0, 1.0])
    check(
        not torch.equal(folded(s, nonexact).float(), s.float() * nonexact[:, None]),
        "FP16 rounding",
    )
    x = torch.arange(-8.0, 8.0).view(1, 16, 1).expand(8, -1, 3)
    ols, eb, b, w = estimate(x, x * g)
    check(torch.equal(ols, g) and torch.equal(eb, g) and b is None, "known slope")
    _, eb, b, _ = estimate(x, x * g + 3, bias=True)
    check(
        torch.equal(eb, g) and torch.equal(b, torch.full_like(g, 3.0)), "known offset"
    )
    mult = torch.tensor([0.5, 1.5] * 4).view(8, 1, 1)
    _, eb, _, w = estimate(x, x * mult)
    check(torch.equal(eb, torch.ones_like(g)) and not w.any(), "noise prior")
    _, eb, _, _ = estimate(x * 0, x)
    check(torch.equal(eb, torch.ones_like(g)), "unexcited")
    m, c, a = spectrum(x * 0.5, x)
    near(m["relative_rmse"], 0.5)
    check(
        torch.allclose(c, torch.ones_like(c))
        and torch.allclose(a, torch.full_like(a, 0.5)),
        "attenuation",
    )
    seq = [torch.arange(64.0)] * 2
    p = permute(seq)
    check(not torch.equal(*p) and torch.equal(permute(seq)[0], p[0]), "permutation")
    check(not torch.cuda.is_initialized(), "unexpected GPU use")


def decisions():
    q = {
        "raw": dict(kl=0.1, ppl=10.0),
        "diag_affine": dict(kl=0.095, ppl=9.9),
        "ols": dict(kl=0.092, ppl=10.0),
        "wiener": dict(kl=0.09, ppl=9.6),
        "cascade": dict(kl=0.08, ppl=9.5),
        "null": dict(kl=0.11, ppl=10.1),
    }
    timing = [
        dict(arm=k, rep=i, event_tps=40.0) for k in ("raw", "cascade") for i in range(3)
    ]
    fold = dict(extra_weight_bytes=0, max_logit_diff={"id": 0.0, "ood": 0.0})

    def run():
        return gates({"eval_ood": q}, {"cascade": fold}, timing)["verdict"]

    check(run() == "PROMOTE", "positive control")
    for fields, name, new in (
        (q["null"], "ppl", 10.0),
        (fold, "extra_weight_bytes", 1),
        (fold["max_logit_diff"], "id", 1e-4),
        (q["cascade"], "ppl", 9.9),
    ):
        old = fields[name]
        fields[name] = new
        check(run() == "NO_RELEASE", name)
        fields[name] = old
    for row in timing[3:]:
        row["event_tps"] = 41.0
    check(run() == "NO_RELEASE", "timing threshold")


def replay(path):
    def read(name):
        return json.loads((path / name).read_text())

    s, n, l = map(read, ("summary.json", "nvml.json", "layer_spectrum.json"))
    baseline = json.loads((PRIOR / "results/lens.json").read_text())
    check(
        s["sources"] == baseline["sources"] and s["revision"] == baseline["revision"],
        "split identity",
    )
    check(
        s["weights_saved"] == 0 and len({r["ids_sha256"] for r in s["sources"]}) == 3,
        "inputs",
    )
    check(set(s["quality"]) == {"eval_in", "eval_ood"}, "eval splits")
    for split, arms in s["quality"].items():
        check(set(arms) == {"raw", "diag_affine", *CANDIDATES, "bias", "null"}, "arms")
        for k, m in arms.items():
            check(len(m["windows"]) == 8, "window count")
            nll, kl, agreement = map(mean, zip(*m["windows"], strict=True))
            near(nll, m["nll"])
            near(math.exp(nll), m["ppl"])
            near(kl, m["kl"])
            near(agreement * 100, m["top1_pct"])
            check(0 <= agreement <= 1 and kl >= 0, "metrics")
            if k in ("raw", "diag_affine"):
                prior = baseline["quality"][split]["raw_v4_turbo" if k == "raw" else k]
                for metric in ("ppl", "kl"):
                    near(prior[metric], m[metric])
                near(prior["top1"], m["top1_pct"])
    for name in (*CANDIDATES, "null", "bias"):
        f = s["folds"][name]
        check(
            f["extra_weight_bytes"] == (52 * 3072 * 4 if name == "bias" else 0),
            "extra bytes",
        )
        check(0 < f["changed_scales"] <= s["scale_count"], "empty fold")
        if name in CANDIDATES:
            check(
                set(f["max_logit_diff"]) == set(s["quality"])
                and all(
                    math.isfinite(d) and d >= 0 for d in f["max_logit_diff"].values()
                ),
                "equivalence coverage",
            )
    check(
        [r["layer"] for r in l["trajectory"]]
        == list(range(1, 15)) + list(range(15, 39)) * 4 + list(range(39, 53)),
        "loop order",
    )
    check(len(l["layers"]) == 52, "coverage")
    for i, r in enumerate(l["layers"], 1):
        local = r["local"]
        check(
            r["layer"] == i
            and len(local["cosine"]) == len(local["attenuation"]) == 3072,
            "channel count",
        )
        check(all(-1.000001 <= v <= 1.000001 for v in local["cosine"]), "cosine")
        check(abs(mean(local["cosine"]) - local["cosine_mean"]) < 1e-6, "cosine mean")
    for i, r in enumerate(l["trajectory"]):
        for name in ("raw", "cascade", "bias"):
            check(0 <= r[name]["dark_fraction"] <= 1, "DC fraction")
            if i:
                near(
                    r[name]["rmse_step_ratio"],
                    r[name]["rmse"] / l["trajectory"][i - 1][name]["rmse"],
                )
    with gzip.open(path / "samples.csv.gz", "rt") as stream:
        reader = csv.reader(stream)
        next(reader)
        samples = [tuple(map(float, row)) for row in reader]
    check(len(samples) == n["monitor_samples"], "sample count")
    near(n["nvml_peak_mib"], max(row[5] for row in samples))
    check(
        n["cleanup_bytes"] == 0
        and n["post_exit_mib"] < 50
        and n["post_exit_util_pct"] == 0,
        "teardown",
    )
    check(
        max(n["nvml_peak_mib"], n["pytorch_peak_mib"]) < 7680
        and n["cuda_wall_seconds"] <= 900,
        "budget",
    )
    for row in n["timed"] + [n["session"]]:
        measured = integrate(samples, row["start"], row["end"], row.get("tokens", 1))
        for key in measured.keys() & row.keys():
            near(measured[key], row[key])
        if "tokens" in row:
            near(row["event_tps"], row["tokens"] * 1000 / row["event_ms"])
    for arm, stats in [*n["by_arm"].items(), (None, n["decode"])]:
        group = [row for row in n["timed"] if arm is None or row["arm"] == arm]
        for key, val in aggregate(group).items():
            near(val, stats[key])
    for key, value in gates(s["quality"], s["folds"], n["timed"]).items():
        check(s[key] == value, key)
    print(
        "PASS CPU fold, controls, split hashes, metric replay, depth, NVML and gates",
        s["verdict"],
    )


if __name__ == "__main__":
    for file in HERE.glob("*.py"):
        check(
            not any(
                isinstance(n, ast.Assert) for n in ast.walk(ast.parse(file.read_text()))
            ),
            file.name,
        )
    for name, expected in json.loads(
        (HERE / "strike12_sha256.json").read_text()
    ).items():
        check(hashlib.sha256((PRIOR / name).read_bytes()).hexdigest() == expected, name)
    numeric()
    decisions()
    if sys.argv[1:] == ["--synthetic"]:
        print("PASS synthetic")
    else:
        replay(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "results")
