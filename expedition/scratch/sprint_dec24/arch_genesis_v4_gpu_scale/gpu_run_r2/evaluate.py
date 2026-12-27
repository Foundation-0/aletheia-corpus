"""Frozen R1 FP32 scoring, leak checks, Q15.16 and native PTQ. No training."""

import sys, json
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from runtime import execute, torch, require, digest, ROOT
from cdqi_1m_models import Model, leak_oracle
from train_falsify_cdqi_1m import evaluate
from cdqi_1m_eval_hardware import quantized
from exact_bounds import ane
from cdqi_1m_protocol import ALL, ARMS
from wd import benchmark
from scan_graph import cached_scan


def add_non_state(record):
    for rec in record.values():
        rec["non_state_macro"] = (
            sum(rec["tasks"][task]["accuracy"] for task in ("recall", "induction", "overwrite")) / 3
        )


@torch.no_grad()
@cached_scan()
def assess(monitor):
    tr = json.loads((ROOT / (source + ".json")).read_bytes())
    seed, arm = tr["seed"], tr["arm"]
    path = Path(dest) / (source + ".pt")
    require(
        path.resolve().parent.parent == Path("/tmp")
        and digest(path.read_bytes()) == tr["weights_sha256"],
        "weights binding",
    )
    model = Model(arm, seed)
    model.load_state_dict(torch.load(path, map_location="cpu", weights_only=True))
    model.cuda().eval()
    doc = dict(source=source, arm=arm, seed=seed, steps=tr["steps"], weights_sha256=tr["weights_sha256"])
    doc["leaks"] = [
        leak_oracle(model, torch.float64, seed),
        leak_oracle(model, torch.bfloat16, seed, "cuda"),
        leak_oracle(model, torch.bfloat16, seed, "cuda", amp=True),
    ]
    dense, reference = (evaluate(model, seed, lengths=(128,)) if source.endswith(("370b", "370c"))
                        else evaluate(model, seed))
    add_non_state(dense)
    doc["dense"] = dense
    print(tag, "dense", [x["non_state_macro"] for x in dense.values()], flush=True)
    monitor.check()
    if source.endswith(("370b", "370c")):
        return doc
    if arm in ALL:
        doc["ane"] = ane(model)
        print(
            tag,
            "ane",
            sum(c["stress"]["overflow_rows"] for c in doc["ane"].values() if "stress" in c),
            flush=True,
        )
        doc["ptq"] = {}
        for mode in ("W4-H64", "IH-4"):
            ptq, _ = evaluate(quantized(model, mode), seed, lengths=(128, 1024, 2048), reference=reference)
            add_non_state(ptq)
            for n, r in ptq.items():
                r["drop_pp"] = 100 * (dense[n]["macro"] - r["macro"])
                r["non_state_drop_pp"] = 100 * (dense[n]["non_state_macro"] - r["non_state_macro"])
            doc["ptq"][mode] = ptq
            print(tag, mode, [r["drop_pp"] for r in ptq.values()], flush=True)
            monitor.check()
    if arm in ARMS:
        doc["wd"] = {}
        for n in (1024, 4096):
            checks = benchmark(model, seed, n)
            doc["wd"][str(n)] = checks
            print(
                tag,
                "WD",
                n,
                sum(c["same_argmax"] for c in checks),
                max(c["max_logit_error"] for c in checks),
                flush=True,
            )
            monitor.check()
    return doc


if __name__ == "__main__":
    tag, source, dest = sys.argv[1:]
    require(tag == source + ".eval", "eval name")
    execute(tag, assess)
