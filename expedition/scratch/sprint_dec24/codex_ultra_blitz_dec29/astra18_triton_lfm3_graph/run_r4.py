#!/usr/bin/env python3
"""Standalone offline CPU replay. Uses cached pyarrow, numpy and tokenizers only."""

import sys, os
from pathlib import Path

os.environ.update(
    CUDA_VISIBLE_DEVICES="",
    HF_HUB_OFFLINE="1",
    HF_HUB_DISABLE_TELEMETRY="1",
    PYTHONDONTWRITEBYTECODE="1",
    OPENBLAS_NUM_THREADS="1",
    OMP_NUM_THREADS="1",
    TOKENIZERS_PARALLELISM="false",
)
sys.dont_write_bytecode = True
root = Path(__file__).resolve().parent
os.chdir(root)
venv = Path.home() / ".venvs/aletheia-gpu"
if Path(sys.prefix) != venv:
    args = [str(venv / "bin/python3"), "-I", "-B"] + ["-O"] * sys.flags.optimize
    for w in sys.warnoptions:
        args += ["-W", w]
    os.execv(args[0], args + [str(Path(__file__).resolve())])
sys.path.insert(0, str(root))
import ast, csv, json, math
from protocol import HOME, LF, A16, T, D, SEEDS, ENV, sha, need, plan, enc
from audit import check_seal, same, numeric, audit_meta, audit_power, first, second
from audit_graph import third
import replay_data, mutations, modal_check

LEDGER = "9f9d151bc1283817c931739a9fb9ca05ca385c1d97aae9f86e65f9ff250db070"


def keys(pairs):
    d = dict(pairs)
    need(len(d) == len(pairs), "duplicate key")
    return d


def finite(s):
    x = float(s)
    need(math.isfinite(x), "finite")
    return x


def load(path):
    return json.loads(
        Path(path).read_bytes(),
        object_pairs_hook=keys,
        parse_constant=finite,
        parse_float=finite,
    )


def table(k):
    with open(k + ".csv", newline="") as f:
        reader = csv.DictReader(f)
        fields = reader.fieldnames
        need(len(fields) == len(set(fields)), "CSV schema")
        data = list(reader)
        need(
            all(None not in row and None not in row.values() for row in data),
            "CSV length",
        )
        return data


def manifest():
    need(sha("RECEIPTS.sha256") == LEDGER, "receipt anchor")
    files = {
        f.name for f in root.iterdir() if f.suffix in (".json", ".csv", ".post_mib")
    } | {"PREREGISTRATION.sha256"}
    for line in Path("RECEIPTS.sha256").read_text().splitlines():
        h, name = line.split("  ")
        need(name in files and sha(name) == h, name)
        files.remove(name)
    need(not files, "unsealed receipts")
    for path in root.rglob("*"):
        if path.is_dir():
            continue
        need(
            path.suffix
            not in {
                ".pt",
                ".bin",
                ".pth",
                ".ckpt",
                ".safetensors",
                ".gguf",
                ".onnx",
                ".pkl",
                ".npz",
                ".pyc",
            },
            "weights or bytecode",
        )
    for name in root.glob("*.py"):
        need(
            not any(
                isinstance(v, ast.Assert) for v in ast.walk(ast.parse(name.read_text()))
            ),
            name.name,
        )


def main():
    manifest()
    p, h = plan()
    check_seal(h)
    same(load("PREREGISTRATION.json"), p)
    need(
        p["env"] == ENV
        and p["seeds"] == SEEDS
        and p["windows"] == sha(A16 / "windows.json"),
        "input pins",
    )
    for file, pin in p["sources"].items():
        need(sha(HOME / file) == pin, file)
    raw = {}
    powers = {}
    meters = {}
    post = {}
    meta = {}
    csv1, csv2, csv3, energy = [table(k) for k in ["E1", "E2", "E3", "POWER"]]
    last = p["sealed_ns"]
    for phase in ["NUM", "E1", "E2", "E3"]:
        raw[phase] = load(phase + ".json")
        for path in sorted(root.glob(phase + ".*.run.json")):
            name = path.name.removesuffix(".run.json")
            r = load(path)
            end = list(map(int, Path(name + ".post_mib").read_text().split()))
            need(len(end) == 3 and last < r["begin"], "trial timeline")
            last = end[0]
            audit_meta(r, name, end, p)
            powfile = name + ".power.json"
            need(r["power"] == sha(powfile), "trace pin")
            power = load(powfile)
            measured = audit_power(r, power, energy)
            if r["state"] == "RECORDED":
                need(
                    r["result"] == sha(phase + ".json") and phase not in meta,
                    "result pin",
                )
                meta[phase] = r
                post[phase] = end
                powers[phase] = power
                meters[phase] = measured
        need(phase in meta, "missing trial")
    need(not energy and not meters["NUM"], "telemetry coverage")
    need(len(raw["NUM"]) == 24, "numerical coverage")
    numerics = [
        numeric(row, t, d)
        for row, (t, d) in zip(raw["NUM"], [(t, d) for t in T for d in D])
    ]
    errs = list(map(max, zip(*numerics)))
    ctrl = modal_check.check()
    a = first(raw["E1"], replay_data.wiki(p), meters["E1"], csv1, errs)
    b = second(
        raw["E2"], {s: replay_data.oscillator(s) for s in SEEDS}, meters["E2"], csv2
    )
    c = third(raw["E3"], p, meters["E3"], csv3)
    replay_data.token_check(raw["E3"])
    expected = dict(E1=a, E2=b, E3=c, seal=h)
    same(load("VERDICTS.json"), expected)
    neg = mutations.run(
        p,
        meta,
        post,
        powers,
        raw["NUM"],
        raw["E1"],
        raw["E2"],
        raw["E3"],
        csv1,
        expected,
    )
    need(
        "torch" not in sys.modules
        and "triton" not in sys.modules
        and os.environ["CUDA_VISIBLE_DEVICES"] == "",
        "CPU only",
    )
    ans = dict(
        status="PASS",
        protocol=h,
        receipt_sha=LEDGER,
        mutations=neg,
        modal_control=ctrl,
        grid=24,
        E1=len(raw["E1"]),
        E2=len(raw["E2"]),
        structured=1120,
        contrasts=560,
        fuzz=512,
        logits=c["text"]["elements"] + c["fuzz"]["elements"],
        verdicts={
            k: {x: y for x, y in expected[k].items() if type(y) == str}
            for k in ("E1", "E2", "E3")
        },
        intervals=sum(len(v) for v in meters.values()),
        samples=sum(m["samples"] for v in meters.values() for m in v.values()),
        weights=0,
        cleanup=[v["cleanup_bytes"] for v in meta.values()],
        post_mib=[v[-1] for v in post.values()],
    )
    print(enc(ans).decode())


if __name__ == "__main__":
    main()
