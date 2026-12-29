"""Pre-test ranking, storage audit and dispatch of the locked measurements."""

from core import *
from types import SimpleNamespace
from readout import fit_norm


def result(stage):
    return read(RES / (stage + ".json"))["result"]


def slots(tag):
    if tag in ("A", "v1"):
        path = A if tag == "A" else V
        with safe_open(path / "model.safetensors", framework="pt") as src:
            return {
                k: src.get_tensor(k)
                for k in src.keys()
                if k == norm or (".mixer." in k and k.endswith(".scales_f16"))
            }
    path = WORK / (tag + ".safetensors")
    if tag == "Refit":
        expected = result("select")["refit_sha256"]
    else:
        expected = result({"G90": "gs90", "G100": "gs100"}.get(tag, "jacobi"))[
            "hashes"
        ][tag]
    check(sha(path) == expected, "slot hash " + tag)
    return load_file(path)


def install(m, s):
    check(len(s) == 232, "slots")
    for k, v in s.items():
        p = (
            m.model.norm_f.weight
            if k == norm
            else m.get_submodule(k.rsplit(".", 1)[0]).scales
        )
        check(p.dtype == v.dtype and p.shape == v.shape, k)
        p.copy_(v)


def reflect(s, base):
    errors = {k: dict(rounded=0, max_abs=0.0) for k in ("norm", "scale")}
    mirror = {}
    for k, x in s.items():
        target = 2 * base[k].float() - x.float()
        mirror[k] = target.to(x.dtype)
        check(torch.isfinite(mirror[k]).all(), k)
        if k != norm:
            check((mirror[k] >= 0).all(), k)
        e = errors["norm" if k == norm else "scale"]
        diff = (mirror[k].float() - target).abs()
        e["rounded"] += int((diff != 0).sum())
        e["max_abs"] = max(e["max_abs"], float(diff.max()))
    return mirror, errors


def rank(scores):
    damp = min(["J85", "J90"], key=lambda k: scores[k]["hyper"]["kl"])
    gs = min(["G90", "G100"], key=lambda k: scores[k]["hyper"]["kl"])
    pool = ["M2", damp, gs]
    valid = [
        k
        for k in pool
        if scores[k]["selection"]["ppl"] <= scores["v1"]["selection"]["ppl"]
    ]
    parent = min(valid or pool, key=lambda k: scores[k]["selection"]["objective"])
    return dict(M2_damp=damp, GS_S1=gs, BEST_scale=parent)


def select():
    check(not (RES / "freeze.sha256").exists(), "frozen")
    scores = result("controls")["scores"]
    m = rt.load_packed(V, "cuda")

    def assess(tag):
        scores[tag] = {k: validate(m, k) for k in ("hyper", "selection")}
        print(tag, [(k, v["kl"], v["ppl"]) for k, v in scores[tag].items()])

    for tag in ["M2", "J85", "J90", "G90", "G100"]:
        install(m, slots(tag))
        assess(tag)
    choices = rank(scores)
    parent = choices["BEST_scale"]
    state = slots(parent)
    install(m, state)
    idx = pins["mixed"]
    y = train()[idx]
    tail = []

    def capture(mod, args):
        tail.append(args[0].cpu())

    with m.model.norm_f.register_forward_pre_hook(capture):
        for b in y.split(8):
            m.model(input_ids=ids(b), num_loops=4)
    report = {}
    norms, _ = fit_norm(
        m,
        SimpleNamespace(base=Store(root)),
        torch.cat(tail),
        reference()[idx],
        y,
        report,
    )
    state[norm] = norms["3"].contiguous().clone()
    file = WORK / "Refit.safetensors"
    save_file(state, file)
    install(m, state)
    assess("Refit")
    r, p = [scores[k]["selection"] for k in ("Refit", parent)]
    best = (
        "Refit" if r["objective"] < p["objective"] and r["ppl"] <= p["ppl"] else parent
    )
    print("BEST", best, choices)
    return dict(scores=scores, **choices, BEST=best, refit_sha256=sha(file), **report)


def verify_freeze():
    f = RES / "freeze.sha256"
    for line in f.read_text().splitlines():
        h, name = line.split("  ")
        check(sha(HERE / name) == h, name)
    return sha(f)


def candidate():
    binding = verify_freeze()
    best = result("select")["BEST"]
    updates = slots(best)
    folder = WORK / "candidate"
    folder.mkdir(exist_ok=True)
    import shutil

    for name in ["config.json", "configuration_dory2.py", "modeling_dory2.py"]:
        shutil.copyfile(V / name, folder / name)
    original = A / "model.safetensors"
    file = folder / "model.safetensors"
    check(sha(original) == pins["A"], "base")
    # Keep the exact header, offsets and all unaffected bytes.
    shutil.copyfile(original, file)
    with file.open("r+b") as f:
        n = int.from_bytes(f.read(8), "little")
        header = json.loads(f.read(n))
        for k, x in updates.items():
            lo, hi = header[k]["data_offsets"]
            raw = x.contiguous().view(torch.uint8).numpy().tobytes()
            check(len(raw) == hi - lo, "size")
            f.seek(n + 8 + lo)
            f.write(raw)
    changed = []
    packed = 0
    with (
        safe_open(original, framework="pt") as src,
        safe_open(file, framework="pt") as dst,
    ):
        check(src.keys() == dst.keys(), "keys")
        for k in src.keys():
            a, b = src.get_tensor(k), dst.get_tensor(k)
            check(a.shape == b.shape and a.dtype == b.dtype, k)
            if not torch.equal(a.view(torch.uint8), b.view(torch.uint8)):
                changed.append(k)
            if k in updates:
                check(torch.equal(b, updates[k]) and torch.isfinite(b).all(), k)
            if ".mixer." in k and k.endswith((".qindices_u4", ".qweight_i8")):
                packed += 1
                check(k not in changed, "packed")
        keys = len(src.keys())
    check(
        packed == 231
        and set(changed) <= updates.keys()
        and file.stat().st_size == original.stat().st_size,
        "layout",
    )
    return dict(
        BEST=best,
        sha256=sha(file),
        bytes=file.stat().st_size,
        keys=keys,
        packed=packed,
        changed=changed,
        delta_bytes=0,
        extra_flops=0,
        freeze=binding,
    )


def run(stage):
    if stage == "select":
        return select()
    verify_freeze()
    from evaluate import measure_stage

    return measure_stage(stage)
