"""Recompute the decision from unrounded scores and verify the NVML integrals."""

import sys, math, statistics, json, gzip, csv
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from meter import aggregate, integrate

KEYS = ("eval_in", "eval_ood", "arc")


def require(b, msg):
    if not b:
        raise ValueError(msg)


def gates(q, best, parent, delta):
    criteria = {}
    for k, threshold, cap, ppl_limit in zip(
        KEYS, (30, 20, 15), (0.036365, 0.031545, 0.027049), (21.0163, 5.1309, 9.3441)
    ):
        row = q[k]
        a, t, m, n = [row[j] for j in ("A", "teacher", best, "4")]
        wins = sum(u[1] < v[1] for u, v in zip(m["windows"], a["windows"], strict=True))
        pct = 100 * (1 - m["kl"] / a["kl"])
        criteria[k] = dict(
            reduction_pct=pct,
            threshold=pct >= threshold and m["kl"] <= cap,
            wins=wins,
            top1=m["top1_pct"] > a["top1_pct"],
            null=n["kl"] > a["kl"],
            raw=m["ppl"] < min(a["ppl"], ppl_limit),
            anchored=abs(m["ppl"] - t["ppl"]) < abs(a["ppl"] - t["ppl"])
            if k != "eval_in" and t["ppl"] > a["ppl"]
            else m["ppl"] < min(a["ppl"], ppl_limit),
        )
    ppl = any(all(v[j] for v in criteria.values()) for j in ["raw", "anchored"])
    k1 = ppl and all(
        v["wins"] == 8 and v["threshold"] and v["top1"] and v["null"]
        for v in criteria.values()
    )

    def mechanism(name):
        return all(
            q[k][name]["kl"] < min(cap, q[k]["S14"]["kl"])
            for k, cap in zip(KEYS[1:], (0.032861, 0.027142))
        )

    return dict(
        criteria=criteria,
        ppl=ppl,
        K1=k1,
        K2=mechanism(parent),
        chosen_K2=mechanism(best),
        speed_ok=abs(delta) <= 1,
    )


def verification(out):
    import hashlib

    root = Path(__file__).resolve().parent
    manifest = root / "SHA256SUMS"
    if out.resolve() != root / "results" or not manifest.exists():
        return None
    if not (out / "tests.log").is_file() or not (out / "prose.log").is_file():
        return None
    entries = dict()
    for line in manifest.read_text().splitlines():
        checksum, path = line.split("  ", 1)
        entries[path] = checksum
    files = {
        str(p.relative_to(root))
        for p in root.rglob("*")
        if p.is_file() and p != manifest
    }
    if files != set(entries):
        return None
    for path, expected in entries.items():
        if hashlib.sha256((root / path).read_bytes()).hexdigest() != expected:
            return None
    tests = (out / "tests.log").read_text()
    prose = (out / "prose.log").read_text()
    return tests.splitlines().count("OK") == 3 and "0 failure(s), 0 warning(s)" in prose


def run(out):
    def read(name):
        return json.loads((out / (name + ".json")).read_text())

    require(read("pre") == read("post"), "model fingerprints")
    fit = read("fit")
    small = read("small") if (out / "small.json").is_file() else None
    prior = json.loads(Path(__file__).with_name("prior.json").read_text())
    if small:
        import hashlib

        require(
            hashlib.sha256((out / "fit_small.json").read_bytes()).hexdigest()
            == "d29921574bbe7f4674d175cb30616caef572ef9d728bce433a0816c421b40faa",
            "2K fit reference",
        )
        require(fit["calibration"] == small["calibration"], "small calibration")
    require(prior["sources"] == fit["sources"], "source SHA")
    locked = read("selection")
    require(
        all(locked[k] == fit[k] for k in ("best", "cascade", "cv", "readout")),
        "selection changed",
    )
    require(min(fit["cv"], key=fit["cv"].get) == fit["cascade"], "parent selection")
    norm = fit["readout"]
    index = norm["loss"].index(min(norm["loss"]))
    require(
        index == norm["winner"]
        and fit["best"]
        == (fit["cascade"] if index == 0 else "T" if index < 4 else "3"),
        "norm selection",
    )
    corpus = read("corpus")
    require(
        len(corpus["windows"]) == 64
        and all(
            t["common_8grams"] == t["common_64chars"] == 0
            for t in corpus["tests"].values()
        ),
        "disjoint",
    )
    require(
        fit["calibration"] == read("trace")["calibration"] == corpus["sha256"],
        "calibration drift",
    )
    for stage in ["teacher", "trace", "fit"] + (["small"] if small else []):
        r = read(stage)
        require(
            r["cleanup_bytes"] == 0
            and int((out / (stage + ".post_exit_mib")).read_text()) < 50,
            "cleanup",
        )
        require(r["sources"] == read("teacher")["sources"], "sources")
    require(fit["permutations_checked"] == 231, "null")
    q = fit["quality"]
    for k in KEYS:
        if small:
            q[k]["S14"] = small["quality"][k]["S14"]
        else:
            historic = read("teacher")["historical"][k]["3"]
            historic["nll_residual"] = (
                historic["nll"] - q[k]["teacher"]["nll"] - historic["kl"]
            )
            historic["wins"] = sum(
                u[1] < v[1] for u, v in zip(historic["windows"], q[k]["A"]["windows"])
            )
            q[k]["S14"] = historic
        for field in ("ppl", "nll", "kl", "top1_pct"):
            for a, ref in [("A", "raw"), ("S14", "3")]:
                require(
                    q[k][a][field] == prior["quality"][k][ref][field],
                    "baseline mismatch",
                )
        for name, old in [("A", "raw"), ("S14", "3")]:
            expected = prior["quality"][k][old]["windows"]
            require(
                [r[:3] for r in q[k][name]["windows"]] == expected,
                "baseline window drift",
            )
        for arm, m in q[k].items():
            require(len(m["windows"]) == 8 and math.exp(m["nll"]) == m["ppl"], "ppl")
            if arm != "teacher":
                require(
                    m["ppl_gap"] == m["ppl"] - q[k]["teacher"]["ppl"]
                    and m["abs_ppl_gap"] == abs(m["ppl_gap"]),
                    "gap",
                )
                require(
                    abs(m["nll"] - q[k]["teacher"]["nll"] - m["kl"] - m["nll_residual"])
                    < 1e-7,
                    "decomposition",
                )
    with gzip.open(out / "fit.csv.gz", "rt") as f:
        reader = csv.reader(f)
        next(reader)
        samples = [list(map(float, row)) for row in reader]
    best = fit["best"]
    orders = ["raw", best, best, "raw"] * 2
    require([r["arm"] for r in fit["timed"]] == orders, "order")
    for r in fit["timed"]:
        obs = integrate(samples, r["start"], r["end"], 64)
        require(all(r[k] == v for k, v in obs.items()), "integration")
    timing = {}
    for name in ("raw", best):
        trials = [r for r in fit["timed"] if r["arm"] == name]
        obs = aggregate(trials)
        require(obs == fit["by_arm"][name], "NVML")
        timing[name] = dict(
            **obs, median_tps=statistics.median(t["event_tps"] for t in trials)
        )
    delta = statistics.median(fit["deltas_pct"])
    pairs = [
        100 * (v["event_tps"] / u["event_tps"] - 1)
        for u, v in zip(
            [r for r in fit["timed"] if r["arm"] == "raw"],
            [r for r in fit["timed"] if r["arm"] == best],
        )
    ]
    require(pairs == fit["deltas_pct"] and delta == fit["paired_median_pct"], "pairs")
    result = gates(q, best, fit["cascade"], delta)
    require(
        all(v == 0 for v in fit["memory_roundtrip"]["max_logit_diff"].values()), "RAM"
    )
    require(fit["layout_check"]["extra_bytes"] == 0, "layout")
    cv = {}
    for arm in ("1", "2"):
        details = read("fit_" + arm)
        require(len(details) == 231, "projection count")
        down = [j for k, j in details.items() if k.endswith(".down_proj")]
        require(len(down) == 23 and all(j["groups"] == 192 for j in down), "down")
        for j in details.values():
            require(j["cv_sse"][j["index"]] == min(j["cv_sse"]), "CV minimum")
            require(
                math.isclose(
                    sum(j["cv_delta_by_fold"]) + j["base_sse"],
                    min(j["cv_sse"]),
                    rel_tol=1e-9,
                ),
                "fold sum",
            )
        avg = statistics.mean(
            min(j["cv_sse"]) / j["base_sse"] for j in details.values()
        )
        require(avg == fit["cv"][arm], "CV score")
        cv[arm] = dict(
            scalar_or_identity=sum(j["index"] < 3 for j in down),
            sse_gain_vs_scalar_pct=100
            * (
                1
                - sum(min(j["cv_sse"]) for j in down)
                / sum(min(j["cv_sse"][:3]) for j in down)
            ),
            changed=sum(j["changed"] for j in details.values()),
        )
    rmse = {**(small["rmse"] if small else {}), **fit["rmse"]}
    greedy = {**(small["greedy"] if small else {}), **fit["greedy"]}
    for seq in greedy.values():
        for k, d in seq.items():
            ref = read("trace")["greedy"][k]
            eq = [
                [u == v for u, v in zip(a, b, strict=True)]
                for a, b in zip(d["tokens"], ref, strict=True)
            ]
            require(
                d["exact"] == sum(map(all, eq)) and d["matched"] == sum(map(sum, eq)),
                "greedy",
            )
    result.update(
        best=best,
        small_source="reproduced" if small else "imported",
        parent=fit["cascade"],
        timing=timing,
        cv=cv,
        delta=delta,
        disk_reload=None,
        K3=False if not result["speed_ok"] else None,
        K4=verification(out),
        reload=fit["memory_roundtrip"],
        layout=fit["layout_check"],
        passed_before_disk=all(
            result[v] for v in ("K1", "K2", "chosen_K2", "speed_ok")
        ),
        quality=q,
        rmse=rmse,
        greedy=greedy,
    )
    result["verdict"] = (
        "PROMOTE"
        if all(result.get(k) for k in ("K1", "K2", "K3", "K4"))
        else "NO_RELEASE"
    )
    (out / "audit.json").write_text(
        json.dumps(result, allow_nan=False, indent=2) + "\n"
    )
    print({k: v for k, v in result.items() if k not in ("quality", "greedy", "rmse")})


if __name__ == "__main__":
    run(Path(sys.argv[1]))
