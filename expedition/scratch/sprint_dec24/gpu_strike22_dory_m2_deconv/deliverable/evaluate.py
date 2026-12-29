"""Read the locked evaluation rows, compare all states and test disk parity."""

from contextlib import ExitStack
from study import *
from scoring import metrics
from lens import predict
from meter import integrate, aggregate
import statistics, subprocess

splits = ["eval_in", "eval_ood", "arc"]


def greedy(model, data):
    # A fresh per-loop cache and independent greedy continuation for each prompt.
    pairs = ["eval_ood", "arc"]
    x = F.pad(torch.cat([data[k][:, :32] for k in pairs]), (1, 0), value=1).cuda()
    cache = None
    seq = []
    for _ in range(16):
        pred = model(
            input_ids=x,
            past_key_values=cache,
            use_cache=True,
            num_loops=4,
            kv_cache_mode="per_loop",
            logits_to_keep=1,
        )
        cache = pred.past_key_values
        x = pred.logits[:, -1].argmax(1, keepdim=True)
        seq.append(x)
    return {k: v.tolist() for k, v in zip(pairs, torch.cat(seq, 1).cpu().chunk(2))}


def data():
    seal = verify_freeze()
    f = WORK / "heldout.safetensors"
    audit = read(RES / "overlap.json")
    check(audit["freeze"] == seal and sha(f) == audit["sha256"], "sealed IDs")
    return load_file(f)


def raw(t):
    return t.contiguous().view(torch.uint8).numpy().tobytes()


def trace(m, b, filename, record=False):
    """Record or compare output states in execution order, one four-window batch."""
    i = 0
    terms = []
    with filename.open("wb" if record else "rb") as f:

        def hook(layer, args, h):
            nonlocal i
            if record:
                f.write(raw(h.cpu()))
            else:
                t = (
                    torch.frombuffer(bytearray(f.read(h.nbytes)), dtype=torch.bfloat16)
                    .view_as(h)
                    .cuda()
                )
                terms.append(
                    torch.stack(
                        [
                            (t.float() - h.float()).square().sum(dtype=torch.double),
                            t.float().square().sum(dtype=torch.double),
                        ]
                    )
                )
            i += 1

        with ExitStack() as stack:
            for layer in m.model.layers:
                stack.enter_context(layer.register_forward_hook(hook))
            h = m.model(input_ids=ids(b), num_loops=4)[0].flatten(0, 1).cpu()
        check(i == 124 and (record or not f.read(1)), "layer visits")
    return h, None if record else torch.stack(terms).cpu()


def reference_stage(test):
    model = teacher()
    predictions = greedy(model, test)
    hashes = {}
    scores = {}
    for key in splits:
        h = torch.cat(
            [
                trace(model, b, WORK / (key + str(j) + ".act"), True)[0]
                for j, b in enumerate(test[key].split(4))
            ]
        )
        z = torch.cat([model.lm_head(x.cuda()).cpu() for x in h.split(32)])
        scores[key] = metrics(z, z, test[key])
        path = WORK / (key + ".ref")
        save_file({"logits": z}, path)
        hashes[key] = sha(path)
        del z
    return dict(hashes=hashes, scores=scores, greedy=predictions)


def score(m, test, tag, do_greedy=False, drift=True):
    scores = {}
    ref = result("reference")
    for key in splits:
        if drift:
            rows = [
                trace(m, b, WORK / (key + str(j) + ".act"))
                for j, b in enumerate(test[key].split(4))
            ]
            sums = sum(pair[1] for pair in rows)
            h = torch.cat([pair[0] for pair in rows])
        else:
            h = extract(m, {key: test[key]}, False)[0][key]
        z = predict(h, (), weight(m))
        p = WORK / (key + ".ref")
        q = metrics(z, load_file(p)["logits"], test[key])
        q["logit_sha256"] = digest(raw(z))
        if drift:
            q["drift"] = (sums[:, 0] / sums[:, 1]).sqrt().tolist()
        scores[key] = q
        print(tag, key, q["kl"], q["ppl"])
        del z
    if do_greedy:
        for key, seq in greedy(m, test).items():
            eq = torch.tensor(seq) == torch.tensor(ref["greedy"][key])
            scores[key]["greedy"] = dict(
                exact=int(eq.all(1).sum()), matched=int(eq.sum()), tokens=seq
            )
    return scores


def controls_test(test):
    receipt = read(V / "verification_receipt.json")
    scores = {"BF16": result("reference")["scores"]}
    for tag, path in [("A", A), ("v1", V)]:
        m = rt.load_packed(path, "cuda")
        scores[tag] = score(m, test, tag, True)
        del m
        cleanup()
    errors = {}
    for label, key in zip(("WikiText-2", "GSM8K", "ARC-Challenge"), splits):
        for tag, name in [("BF16", "BF16"), ("A", "original"), ("v1", "Deconv")]:
            orig = receipt["metrics"][label][name]
            actual = scores[tag][key]
            errors[key + "_" + tag] = max(
                abs(orig[k] - actual[k]) for k in ("kl", "ppl", "top1_pct")
            )
        check(
            scores["v1"][key]["logit_sha256"] == receipt["cold_logit_sha256"][key],
            "v1 parity",
        )
    check(max(errors.values()) < 1e-6, "controls")
    return dict(scores=scores, errors=errors)


def arms(test):
    check(max(result("parity")["errors"].values()) < 1e-6, "controls")
    m = rt.load_packed(A, "cuda")
    selection = result("select")
    scores, errors = {}, {}
    base = slots("A")
    for tag in selection["scores"]:
        if tag == "A":
            continue
        s = slots(tag)
        if tag != "v1":
            install(m, s)
            scores[tag] = score(m, test, tag, tag == selection["BEST"])
        null, errors[tag] = reflect(s, base)
        if tag != "v1":
            check(errors[tag]["scale"]["rounded"] == 0, "exact scale mirror")
        install(m, null)
        scores["N_" + tag] = score(m, test, "N_" + tag)
        del s, null
    return dict(scores=scores, rounding=errors)


def cold(test):
    b = result("select")["BEST"]
    path = WORK / "candidate"
    check(
        sha(path / "model.safetensors") == read(RES / "candidate.json")["sha256"],
        "checkpoint",
    )
    m = rt.load_packed(path, "cuda")
    scores = score(m, test, b, True, False)
    first = result("arms")["scores"][b]
    for k in splits:
        check(
            all(first[k][x] == value for x, value in scores[k].items()), "disk parity"
        )
    return dict(scores=scores, max_logit_diff=0.0, max_kl_diff=0.0)


def local(test):
    """Hold v1 inputs fixed at all projections. Compute SSE in actual BF16 output space."""
    m = rt.load_packed(V, "cuda")
    b = result("select")["BEST"]
    states = {tag: slots(tag) for tag in dict.fromkeys(["A", "M2", b])}
    store = Store(root)
    terms = {}

    def probe(path):
        def hook(mod, args, h):
            x = args[0]
            target = F.linear(x, store[path + ".weight"].cuda()).float()

            def error(a):
                return (a.float() - target).square().sum(dtype=torch.double)

            row = {"v1": error(h), "energy": target.square().sum(dtype=torch.double)}
            for tag, s in states.items():
                scale = s[path + ".scales_f16"].cuda()
                z = []
                for start in range(0, len(scale), 8192):
                    sl = slice(start, start + 8192)
                    w = rt.expand(
                        mod.data[sl], scale[sl], mod.signs, mod.levels, x.dtype
                    )
                    z.append(F.linear(x, w))
                row[tag] = error(torch.cat(z, -1))
            p = terms.setdefault(path, {})
            for k, v in row.items():
                p[k] = p.get(k, 0) + v

        return hook

    out = {}
    with ExitStack() as stack:
        for key in states["A"]:
            if key == norm:
                continue
            name = key.rsplit(".", 1)[0]
            stack.enter_context(
                m.get_submodule(name).register_forward_hook(probe(name))
            )
        for key in splits:
            terms = {}
            m.model(input_ids=ids(test[key]), num_loops=4)
            check(len(terms) == 231, "local coverage")
            out[key] = {
                k: {t: float(u) for t, u in v.items()} for k, v in terms.items()
            }
            print("common input", key)
    return out


def measure(model, runtime, install, sampler, prompt, name, rep):
    def prefill():
        return model(
            input_ids=prompt,
            use_cache=True,
            num_loops=4,
            kv_cache_mode="per_loop",
            logits_to_keep=1,
        )

    warm, pre = prefill(), prefill()
    install(model)
    model(
        input_ids=warm.logits[0, -1].argmax().view(1, 1),
        past_key_values=warm.past_key_values,
        use_cache=True,
        num_loops=4,
        kv_cache_mode="per_loop",
        logits_to_keep=1,
    )
    del warm
    model.model.precompute_loop_conditioning(4)
    scores = []
    with model.lm_head.register_forward_hook(
        lambda mod, args, out: scores.append(out.clone())
    ):
        runner = runtime.GraphDecode(
            model, pre.logits[0, -1].argmax().view(1, 1), pre.past_key_values, 72
        )
    check(len(scores) == 1, "capture")
    z = scores[0].flatten()
    buf = z.new_empty(64, z.numel())
    for _ in range(8):
        runner.step()
    start, end = (torch.cuda.Event(enable_timing=True) for _ in range(2))
    generated = []
    torch.cuda.synchronize()
    a = time.monotonic()
    start.record()
    for dest in buf.unbind():
        generated.append(runner.step())
        dest.copy_(z)
    end.record()
    end.synchronize()
    b = time.monotonic()
    ms = start.elapsed_time(end)
    sampler.through(b)
    result = integrate(sampler.samples, a, b, 64)
    sequence = torch.cat(generated).flatten()
    check(torch.equal(sequence, buf.argmax(1)), "decode mismatch")
    result.update(
        arm=name,
        rep=rep,
        event_ms=ms,
        event_tps=64000 / ms,
        tokens_sha256=hashlib.sha256(sequence.cpu().numpy().tobytes()).hexdigest(),
    )
    print("timed", rep, name, result["event_tps"], flush=True)
    return result


def decode(test):
    from telemetry import Sampler
    from v4_turbo import native

    uuid = subprocess.check_output(
        ["nvidia-smi", "--id=0", "--query-gpu=uuid", "--format=csv,noheader"], text=True
    ).strip()
    trials = []
    for j, order in enumerate([("A", "BEST"), ("BEST", "A"), ("A", "BEST")]):
        for arm in order:
            torch.cuda.reset_peak_memory_stats()
            prompt = F.pad(test["eval_in"][j : j + 1, :32], (1, 0), value=1).cuda()
            m = rt.load_packed(A if arm == "A" else WORK / "candidate", "cuda")
            native.prepare(m, rt)
            with Sampler(uuid) as sampler:
                row = measure(
                    m, rt, lambda m: native.install(m, rt), sampler, prompt, arm, j
                )
            row["samples"] = [
                r
                for r in sampler.samples
                if row["start"] - 0.05 <= r.t <= row["end"] + 0.05
            ]
            row["allocated_peak_mib"] = torch.cuda.max_memory_allocated() / 2**20
            trials.append(row)
            del m, prompt
            cleanup()
    groups = {k: [t for t in trials if t["arm"] == k] for k in ["A", "BEST"]}
    ratios = [100 * b["event_tps"] / a["event_tps"] for a, b in zip(*groups.values())]
    return dict(
        trials=trials,
        summary={
            k: dict(
                **aggregate(rows),
                median_tps=statistics.median(r["event_tps"] for r in rows),
            )
            for k, rows in groups.items()
        },
        paired_pct=ratios,
        retention_pct=statistics.median(ratios),
        power_status="UNCONTROLLED_LAPTOP_NOT_CLAIMED",
    )


def measure_stage(stage):
    if stage in ("parity", "arms", "cold"):
        for k, v in result("reference")["hashes"].items():
            check(sha(WORK / (k + ".ref")) == v, "reference hash")
    return dict(
        reference=reference_stage,
        parity=controls_test,
        arms=arms,
        cold=cold,
        local=local,
        decode=decode,
    )[stage](data())
