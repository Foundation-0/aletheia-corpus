"""Standalone deterministic certificate checker. No Torch, network or GPU needed."""

from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from itertools import product
from statistics import median
import ast, json, re, random, math

ROOT = Path(__file__).resolve().parent
REG = "b5a7ae92442e226e594a84c32697e3ba7bc8f8a4b29bf7f43405ce8297b383be"
TELEMETRY = "1c3ca8c209f1f9e85bebf386e4fea812b006b13baef3dbb1d884d6264d3378bc"
SHA = re.compile("[0-9a-f]{64}")
LIMIT = F(36, 5) * 2**30
NAMES = ("wiki", "python", "arabic")


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def hashfile(path):
    return sha256((ROOT / path).read_bytes()).hexdigest()


def digest(v):
    return sha256(
        json.dumps(v, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()


def read(path):
    def reject(s):
        raise ValueError("nonfinite JSON " + s)

    return json.loads((ROOT / path).read_text(), parse_float=F, parse_constant=reject)


def close(x, y, atol=F(1, 10**11)):
    check(abs(x - y) <= atol * max(1, abs(x), abs(y)), "numerical receipt mismatch")


def rne(x, bits, emin):
    if not x:
        return F(0)
    # Enumerate the binade by exact comparisons, round ties by parity.
    u = F(2) ** emin
    while u * 2 <= abs(x):
        u *= 2
    u /= 2 ** (bits - 1)
    n, r = divmod(abs(x), u)
    n += int(2 * r > u or (2 * r == u and n % 2))
    return n * u if x > 0 else -n * u


def half(x):
    return rne(x, 11, -14)


def bf(x):
    return rne(x, 8, -126)


def bf_value(word):
    w = word & 65535
    sign = -1 if w >> 15 else 1
    exponent = (w >> 7) & 255
    check(exponent < 255 and w != 32768, "nonfinite or negative zero")
    return (
        sign * ((128 if exponent else 0) + (w & 127)) * F(2) ** (max(1, exponent) - 134)
    )


def ptx(i):
    # Literal prmt byte selectors in the unpatched runtime, including sign reflection.
    j = 7 - i if i < 8 else i - 8
    lo = (0x772379068A41351C >> (8 * j)) & 255
    hi = (0x41403E3D3B393630 >> (8 * j)) & 255
    word = lo + 256 * hi
    return (-1 if i < 8 else 1) * (1024 + (word & 1023)) * F(2) ** ((word >> 10) - 25)


def exact_lut(code, lut, scale):
    # All 64 Walsh characters at coordinate 0 equal +1. Activation is 1/8.
    return bf(64 * half(lut[code] * scale) / 8) / 8


def check_row(row, perm, lut, mode):
    check(
        row["error"] == 0 and row["mode"] == mode and row["permutation"] == perm,
        "fixture",
    )
    check(len(row["bits"]) == len(row["expected"]) == 16, "width")
    moved = [None] * 16
    for i, k in enumerate(perm):
        moved[k] = lut[i]
    for i in range(16):
        c = 2 if mode == "basis" else i
        scale = {"zero": 0, "subnormal": F(i + 1, 2**24)}.get(mode, 1)
        value = exact_lut(c, lut, scale)
        check(
            value
            == exact_lut(perm[c], moved, scale)
            == F(row["expected"][i])
            == bf_value(row["bits"][i]),
            "relabel",
        )


def kernel(data):
    lut = [ptx(i) for i in range(16)]
    parsed = ast.parse((ROOT / "kernel/runtime.py").read_text())
    src = next(
        n
        for n in parsed.body
        if isinstance(n, ast.Assign) and n.targets[0].id == "GAUSSIAN"
    )
    check(lut == list(map(F, ast.literal_eval(src.value))), "PTX constants")
    swap = list(range(16))
    swap[2], swap[13] = 13, 2
    fixed = [lut[i] for i in swap]
    truth = exact_lut(2, lut, 1)
    bad = exact_lut(13, lut, 1)
    tests = data["tests"]
    check(
        tests["gpu"] and truth == exact_lut(13, fixed, 1) == -F(207, 128), "basis sign"
    )
    check(
        bad == F(tests["broken"]) == F(207, 128)
        and bad - truth == F(tests["residual"]) == F(207, 64),
        "defect",
    )
    fit = half(8 * lut[15] / (lut[15] ** 2 + 63 * lut[7] ** 2))
    gap = abs(2 * 63 * half(fit * lut[7]) / 8)
    ties = tests["ties"]
    check(fit == ties["scale"] and gap == F(10647, 2048) == F(ties["odd"]), "oddness")
    check(
        ties["first"] == [127, 112]
        and ties["symmetric_odd"] == 0
        and lut[7] + lut[8] == 0,
        "tie",
    )
    rng = random.Random(6017)
    ids = list(range(16))
    permutations = [ids, swap] + [rng.sample(ids, 16) for _ in range(24)] + [swap]
    check(len(tests["rows"]) == 108, "fixtures missing")
    for i, perm in enumerate(permutations):
        if i == 26:
            lut[2] = F(-3, 4)
            lut[8] = F(1, 2**24)
        for j, mode in enumerate(["all", "basis", "zero", "subnormal"]):
            check_row(tests["rows"][4 * i + j], perm, lut, mode)
    check(data["token_mismatches"] == 0, "greedy")
    for mode, n in [("cached", 96), ("bank", 192)]:
        m = data["metrics"][mode]
        check(len(m["pairs"]) == 3, "pair count")
        ratios = []
        for pair in m["pairs"]:
            a, b = pair["A"], pair["B"]
            if mode == "cached":
                check(a["ids"] == b["ids"] and len(a["ids"]) == 96, "decode")
            for r in (a, b):
                power(r, n)
            ratios.append(a["wall_s"] / b["wall_s"])
        close(median(ratios), m["median"])
        check(median(ratios) >= F(95, 100), "speed gate")


def groups(rows, strict=False):
    components = []
    for row in rows:
        axes = [
            "root",
            "domain",
            "split_family",
            "source_lexer",
            "plan_sha256",
            "study",
        ]
        if strict:
            axes += ["model_tokenizer"]
        check(
            all(isinstance(row.get(k), str) and row[k].strip() for k in axes), "source"
        )
        keys = {(axis, row[axis].strip().casefold()) for axis in axes}
        check(
            row.get("files") and all(SHA.fullmatch(h) for h in row["files"].values()),
            "raw hashes",
        )
        keys.update(("raw", s) for s in row["files"].values())
        merged = []
        for component in components:
            if keys & component:
                keys |= component
            else:
                merged.append(component)
        components = merged + [keys]
    return len(components)


def gate(rows, deltas):
    check(len(rows) == len(deltas), "qualification")
    if groups(rows) < 3:
        return "insufficient"
    return "accepted" if all(d > 0 for d in deltas) else "insufficient"


def provenance(reg):
    check(
        hashfile("plans/sources.json") == reg["source_manifest_sha256"],
        "graph checksum",
    )
    check(read("plans/sources.json") == reg["graph"], "graph bytes")
    check(hashfile("prepare.py") == reg["graph"]["preparer"], "preparer")
    rows = reg["graph"]["lineages"]
    check(tuple(r["name"] for r in rows) == NAMES, "study set")
    check(groups(rows) == 3 and groups(rows, True) == 1, "study scope")
    seen = set()
    for r in rows:
        path = "plans/" + r["name"] + ".json"
        check(hashfile(path) == r["plan_sha256"], "study checksum")
        plan = read(path)
        check(
            all(plan[k] == v for k, v in r.items() if k != "plan_sha256"), "plan header"
        )
        check(plan.pop("study") == digest(plan), "study fingerprint")
        check(len(plan["windows"]) == 64, "windows")
        for split, n in [("train", 48), ("validation", 8), ("test", 8)]:
            ww = [w for w in plan["windows"] if w["split"] == split]
            check(len(ww) == n and digest(ww) == r["split_digests"][split], "split")
            for w in ww:
                check(
                    w["file"] in r["files"]
                    and w["start_char"] >= 0
                    and len(w["ids"]) == 64,
                    "window",
                )
                grams = {tuple(w["ids"][i : i + 8]) for i in range(57)}
                check(not seen & grams, "overlap")
                seen.update(grams)
    dup = [dict(rows[0], name=s) for s in ["train", "validation", "test"]]
    check(gate(dup, [1] * 3) == "insufficient", "clone gate")
    signs = list(product((-1, 1), repeat=3))
    check(
        sum(gate(rows, s) == "accepted" for s in signs) == 1
        and not any(gate(dup, s) == "accepted" for s in signs),
        "null",
    )
    return rows


def morph(shift=0, sign=-1, factor=2):
    # Affine branch and quadratic loss give an exact finite-step polynomial.
    x = [F(2, 3), F(-3, 5), F(7, 4)]
    phi = [F(2, 7), F(1, 4), F(-1, 9)]
    dot = lambda u, v: sum(a * b for a, b in zip(u, v, strict=True))
    base, target = F(4, 9), F(-5, 8)

    def out(a, b):
        return base + dot(a, x) + sign * dot(b, x)

    minus = [p + shift for p in phi]
    check(out(phi, minus) == base, "shock")
    g = base - target
    grad = [g * t for t in x]
    check([sign * g * t for t in x] == [-v for v in grad], "gradient sign")
    eta = F(1, 8192)
    a = [p - eta * v for p, v in zip(phi, grad)]
    b = [p + eta * v for p, v in zip(minus, grad)]
    change = ((out(a, b) - target) ** 2 - g * g) / 2
    linear = -factor * eta * dot(grad, grad)
    check(
        change == linear + 2 * eta**2 * dot(grad, x) ** 2 and change < 0,
        "first derivative",
    )
    return linear, change


def power(d, n):
    tr = d["trace_ns_mW_bytes"]
    check(len(tr) >= 2 and d["tokens"] == n, "samples")
    check(
        all(
            type(t) == type(p) == type(m) == int and 0 < p < 500000 and 0 < m < LIMIT
            for t, p, m in tr
        ),
        "board",
    )
    check(all(b[0] > a[0] for a, b in zip(tr, tr[1:])), "clock")
    s = F(tr[-1][0] - tr[0][0], 10**9)
    j = F(sum((b[0] - a[0]) * (a[1] + b[1]) for a, b in zip(tr, tr[1:])), 2 * 10**12)
    for k, x in dict(
        wall_s=s,
        tok_s=n / s,
        nvml_avg_power_w=j / s,
        energy_wh_run=j / 3600,
        energy_tok_per_j=n / j,
        energy_j_per_tok=j / n,
        latency_ms=1000 * s / n,
    ).items():
        close(d[k], x)


def cold(a, b):
    check(
        a["sha256"] == b["sha256"]
        and SHA.fullmatch(a["sha256"])
        and b["bit_errors"] == b["max_abs_diff"] == 0,
        "reload",
    )
    check(a["elements"] == b["elements"] == 512 * 128000, "head width")


def study(w, c, row, arms):
    check(w["study"] == c["study"] == row["study"], "binding")
    check(
        w["weights_sha256"]
        == c["weights_sha256"]
        == hashfile("receipts/" + row["name"] + "_receivers.safetensors"),
        "weights",
    )
    check(
        w["receivers_sha"] == c["receivers_sha"] == hashfile("receivers.py"),
        "receivers",
    )
    check(
        w["layout"]
        == dict(changed=153, extra_bytes=0, extra_flops=0, bytes=1304068752),
        "layout",
    )
    check(set(w["receiver_bytes"].values()) == {16384}, "storage")
    check(set(w["arms"]) == set(c["arms"]) == set(arms), "arms")
    for arm in arms:
        a, b = w["arms"][arm], c["arms"][arm]
        cold(a["logits"], b["logits"])
        for item in (a, b):
            power(item["power"], 512)
            if arm in ("u7_observer", "braid_obs_m2", "reversed_null"):
                check(
                    0 <= item["scan"]["discrepancy"] <= F(1, 10**12)
                    and 0 < item["scan"]["max_alpha"] < 1,
                    "scan",
                )
            for key in ("kl", "nll"):
                v = item["test"]["window_" + key]
                check(len(v) == 8, "window count")
                close(sum(v) / 8, item["test"][key])
            close(F(math.exp(float(item["test"]["nll"]))), item["test"]["ppl"])
        check(a["test"] == b["test"], "cold metrics")
    raw, m2, null = [
        w["arms"][k]["test"] for k in ("raw_lut4", "m2_cov", "reflected_null")
    ]
    return raw["kl"] - m2["kl"], sum(
        y < x for x, y in zip(raw["window_kl"], null["window_kl"])
    )


def birth_point(d):
    check(d["held_bit_errors"] == d["held_shock"] == 0, "held-out identity")
    check(d["shock"] == d["logit_shock"] == d["opposite"] == 0, "pair identity")
    check(d["g2"] > 0 and d["actual"] < 0 and d["eta"] == F(1, 100000), "descent")
    close(d["predicted"], -2 * d["eta"] * d["g2"], F(1, 10**16))
    close(d["actual"] - d["predicted"], d["residual"], F(1, 10**16))
    check(-F(1, 10**12) <= d["residual"] <= d["bound"] + F(1, 10**12), "curvature")


def births(data):
    seen = set()
    for name in NAMES:
        for seed in ("6061", "6067", "6073"):
            d = data[name][seed]
            check(d["graph_sha256"] not in seen and d["graph_test"] == 1024, "graph")
            seen.add(d["graph_sha256"])
            arms = d["arms"]
            check(
                set(arms)
                == set(
                    "static paired unpaired global_cosine reset_cosine df_eff shuffled dead".split()
                ),
                "birth arms",
            )
            for k, arm in arms.items():
                power(arm["power"], 16384)
                if k in ("paired", "global_cosine", "reset_cosine", "df_eff"):
                    birth_point(arm["birth"])
                close(arm["joint"], (arm["nll"] + arm["graph_nll"]) / 2)
            check(
                arms["dead"]["birth"]["g2"] == 0
                and arms["unpaired"]["birth"]["logit_shock"] > 0,
                "controls",
            )
            check(
                arms["df_eff"]["lambda_disp"] == 2 * arms["paired"]["lambda_disp"] + 1,
                "df_eff",
            )


def load_data():
    check(hashfile("TELEMETRY.sha256") == TELEMETRY, "telemetry manifest")
    pins = {
        p: h
        for h, p in (
            line.split()
            for line in (ROOT / "TELEMETRY.sha256").read_text().splitlines()
        )
    }
    files = {str(f.relative_to(ROOT)) for f in (ROOT / "receipts").glob("*.json")}
    check(set(pins) == files and len(files) == 9, "telemetry inventory")
    out = {}
    for path, h in pins.items():
        check(hashfile(path) == h, "receipt checksum")
        d = read(path)
        m = d["meta"]
        script = {"kernel": "bench_kernel", "mixed": "mixed", "birth": "birth"}.get(
            Path(path).stem, "braid2"
        )
        check(
            m["prereg"] == REG
            and "RTX 3080" in m["device"]
            and m["script"] == hashfile(script + ".py"),
            "device/code",
        )
        check(
            m["runtime"] == hashfile("kernel/runtime.py")
            and m["common"] == hashfile("common.py"),
            "dispatch",
        )
        check(
            m["cleanup_bytes"] == 0
            and max(m[k] for k in ("peak_nvml", "peak_allocated", "peak_reserved"))
            < LIMIT,
            "VRAM",
        )
        log = (ROOT / path).with_suffix(".log").read_text()
        match = re.search(r"post_exit_mib=(\d+) rc=0", log)
        check(match and int(match[1]) < 50 and "no lake or leanchecker" in log, "K06")
        out[Path(path).stem] = d["result"]
    return out


def mutations(rows, data):
    caught = []

    def reject(label, fn, *args):
        try:
            fn(*args)
        except ValueError:
            caught.append(label)
        else:
            raise RuntimeError("undetected mutation " + label)

    def accept(g, d=(1, 1, 1)):
        check(gate(g, d) == "accepted", "veto")

    a, b, c = rows
    for key in [
        "root",
        "domain",
        "split_family",
        "study",
        "source_lexer",
        "plan_sha256",
    ]:
        reject(key, accept, [a, b, dict(c, **{key: " " + a[key].upper() + " "})])
    reject(
        "raw alias",
        accept,
        [a, b, dict(c, files={"aliased": next(iter(a["files"].values()))})],
    )
    reject("lost raw", accept, [a, b, dict(c, files={})])
    reject("forged pin", accept, [a, b, dict(c, files={"unknown": "x"})])
    reject("bridge", accept, [a, b, c, dict(a, root=b["root"])])
    reject("zero", accept, rows, [1, 0, 1])
    reject("negative", accept, rows, [1, 1, -1])
    reject("twin mismatch", morph, 1)
    reject("branch addition", morph, 0, 1)
    reject("single factor", morph, 0, -1, 1)
    d = data["kernel"]
    for k, v in [("residual", "1/2"), ("broken", "-207/128"), ("gpu", False)]:
        reject(k, kernel, dict(d, tests=dict(d["tests"], **{k: v})))
    rec = d["tests"]["rows"][5]
    lut = [ptx(i) for i in range(16)]
    for key, value in [
        ("bits", [0] * 16),
        ("permutation", list(range(16))),
        ("expected", ["0"] * 16),
        ("error", 1),
    ]:
        reject(
            key, check_row, dict(rec, **{key: value}), rec["permutation"], lut, "basis"
        )
    z = data["python_warm"]["arms"]["raw_lut4"]
    log = data["python_cold"]["arms"]["raw_lut4"]["logits"]
    for k, v in [
        ("max_abs_diff", 1),
        ("bit_errors", 1),
        ("elements", 1),
        ("sha256", "0" * 64),
    ]:
        reject(k, cold, z["logits"], dict(log, **{k: v}))
    for k in [
        "energy_j_per_tok",
        "energy_tok_per_j",
        "nvml_avg_power_w",
        "energy_wh_run",
        "tokens",
    ]:
        reject(k, power, dict(z["power"], **{k: 0}), 512)
    reject(
        "clock",
        power,
        dict(
            z["power"],
            trace_ns_mW_bytes=list(reversed(z["power"]["trace_ns_mW_bytes"])),
        ),
        512,
    )
    point = data["birth"]["wiki"]["6061"]["arms"]["paired"]["birth"]
    for k in ["shock", "opposite", "residual", "predicted", "actual"]:
        reject(k, birth_point, dict(point, **{k: 1}))
    check(len(caught) >= 15, "mutation coverage")
    return len(caught)


def decisions(data, rows, gains, reflection):
    upstream = read("LINEAGE_RECEIPT.json")
    check(
        upstream["independent"]["status"]
        == upstream["permuted"]["status"]
        == gate(rows, gains),
        "upstream verdict",
    )
    check(
        upstream["clones"]["effective_lineages"]
        == upstream["pooled"]["effective_lineages"]
        == 1,
        "upstream clone",
    )
    check(
        all(F(upstream["exact_gain"][n]) == g for n, g in zip(NAMES, gains)),
        "upstream contrasts",
    )

    def total(k):
        return sum(data[n + "_warm"]["arms"][k]["test"]["kl"] for n in NAMES)

    def wins(k):
        return total(k) < min(total("blind_pair"), total("m2_cov"))

    def wiki_gate(k):
        a = data["wiki_warm"]["arms"]
        for size, count in [("256", 8), ("512", 32)]:

            def score(arm):
                x = a[arm]["supplement"][size]
                check(len(x["window_kl"]) == count, "extra windows")
                close(sum(x["window_kl"]) / count, x["kl"])
                return x["kl"]

            best = min(score(arm) for arm in ("raw_lut4", "ema_ctrl", "blind_pair"))
            if 100 * (best - score(k)) < 2 * score("raw_lut4"):
                return False
        return True

    votes = []
    for n in NAMES:
        count = 0
        for v in data["birth"][n].values():
            a = v["arms"]
            paired = a["paired"]
            b = min(
                (a[k] for k in ("static", "global_cosine", "reset_cosine")),
                key=lambda i: i["joint"],
            )
            count += int(
                paired["joint"] < b["joint"]
                and paired["correct"] == 1024
                and abs(paired["power"]["wall_s"] / b["power"]["wall_s"] - 1)
                <= F(1, 20)
            )
        votes.append(count)
    ok = gate(rows, gains) == "accepted" and reflection == 0 and wiki_gate("m2_cov")
    print(
        "M2 frozen source gate",
        ok,
        "| U7 beats both",
        wins("u7_observer"),
        "| braid beats both",
        wins("braid_obs_m2"),
    )
    print("birth promotion votes", votes, "| promote", min(votes) >= 2)


def main():
    check(hashfile("PREREGISTRATION.json") == REG, "registration SHA")
    check(
        (ROOT / "PREREGISTRATION.sha256").read_text().split()
        == [REG, "PREREGISTRATION.json"],
        "freeze",
    )
    reg = read("PREREGISTRATION.json")
    rows = provenance(reg)
    data = load_data()
    kernel(data["kernel"])
    check(data["mixed"]["errors"] == [0] * 4 and data["mixed"]["cases"] == 25, "mixed")
    results = [
        study(data[n + "_warm"], data[n + "_cold"], r, reg["braid2"]["arms"])
        for n, r in zip(NAMES, rows)
    ]
    gains = [d[0] for d in results]
    wins = sum(d[1] for d in results)
    linear, change = morph()
    births(data["birth"])
    count = mutations(rows, data)
    decisions(data, rows, gains, wins)
    print(
        "PASS | basis -207/128 | PTX +207/128 | gap 207/64 | corrected 0 | legacy oddness 10647/2048"
    )
    print(
        "source classes 3 | clones insufficient | tokenizer sensitivity 1 | measured",
        gate(rows, gains),
        "| reflected wins",
        wins,
    )
    print("PASS | exact birth 0 | linear", linear, "| finite quadratic change", change)
    print(
        "PASS | rejected mutations",
        count,
        "| GPU JSONs",
        len(data),
        "| telemetry",
        TELEMETRY,
    )


if __name__ == "__main__":
    main()
