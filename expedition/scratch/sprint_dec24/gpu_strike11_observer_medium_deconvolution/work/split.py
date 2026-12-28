from pathlib import Path
p=Path('../deliverable/src/verify_cpu.py')
t=p.read_text()
t=t[:t.index('if __name__')]+'''def tail():
    base = ROOT / "reference-lens"
    ref = json.loads(base.with_suffix(".json").read_text())
    meta = json.loads(base.with_suffix(".nvml.json").read_text())
    trace = audit_trace(base, meta, [])
    lens = json.loads((ROOT/"experiment-lens.json").read_text())
    check(ref["inputs"] == lens["inputs"][-1:] and len(ref["loss"]) == 2048, "reference")
    check(all(math.isfinite(x) and x >= 0 for x in ref["loss"]), "reference losses")
    order = sorted(range(2048), key=lambda i: (-ref["loss"][i], i))
    q = lens["quality"]
    def terms(indices):
        a, b = (q[k]["observations"] for k in ("rank8", "raw"))
        nll, kl = [math.fsum(a[i][field]-b[i][field] for i in indices)/2048 for field in (0, 2)]
        return dict(n=len(indices), nll=nll, kl=kl, label=nll-kl)
    return dict(telemetry=trace, indices=order[:21], tail=terms(order[:21]),
                bulk=terms(order[21:]), total=terms(order))


if __name__ == "__main__":
    result = {k: audit(k) for k in STAGES}
    result["reference"] = tail()
    print(json.dumps(result, allow_nan=False, sort_keys=True, separators=(",", ":")))
'''
p.write_text(t)
