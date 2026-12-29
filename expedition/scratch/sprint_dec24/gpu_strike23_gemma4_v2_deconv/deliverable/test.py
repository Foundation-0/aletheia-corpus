from engine import *
from lock import *
import math, hashlib


def streamed():
    # The active layer alone is on device in addition to the tied head and small shared modules.
    m = teacher()
    c = m.model
    for mod in (
        c.embed_tokens,
        c.rotary_emb,
        c.per_layer_model_projection,
        c.per_layer_projection_norm,
        c.norm,
    ):
        push(mod)
    m.lm_head.weight = c.embed_tokens.weight

    class Host(torch.nn.Module):
        def __init__(self, emb):
            super().__init__()
            self.emb = emb

        def forward(self, idx):
            return (
                F.embedding(idx.cpu(), self.emb.weight).cuda()
                * self.emb.embed_scale.cuda()
            )

    c.embed_tokens_per_layer = Host(c.embed_tokens_per_layer)

    def register(layer):
        state = layer.state_dict()

        def up(mod, args):
            mod.load_state_dict(
                {k: v.cuda() for k, v in state.items()}, assign=True, strict=True
            )

        def drop(mod, args, y):
            mod.load_state_dict(state, assign=True, strict=True)

        layer.register_forward_pre_hook(up)
        layer.register_forward_hook(drop, always_call=True)

    for layer in c.layers:
        register(layer)
    return m


def greedy(m, prompts):
    qs = prompts["math"] + prompts["arc"]
    maximum = max(map(len, qs))
    check(maximum + 16 <= 512, "prompt length")
    ids = torch.tensor([[0] * (maximum - len(x)) + x for x in qs], device="cuda")
    mask = (
        torch.arange(maximum, device="cuda")[None, :]
        >= torch.tensor([maximum - len(x) for x in qs], device="cuda")[:, None]
    )
    tokens = []
    cache = None
    for j in range(16):
        pos = (mask.long().cumsum(1) - 1).clamp_min(0)[:, -ids.size(1) :]
        out = m(
            input_ids=ids,
            attention_mask=mask,
            position_ids=pos,
            cache=cache,
            use_cache=True,
            logits_to_keep=1,
        )
        check(torch.isfinite(out.logits).all(), "greedy")
        ids = out.logits[:, -1].argmax(-1, keepdim=True)
        tokens.append(ids)
        cache = out.cache
        mask = F.pad(mask, (0, 1), value=True)
    seq = torch.cat(tokens, 1).tolist()
    return dict(math=seq[:8], arc=seq[8:])


def batches(data, key):
    windows = data["eval"][key]
    if key == "long":
        # Match release batches including the extra context-independent row in the last batch.
        extra = next(iter(data["eval"]["wiki"]))
        windows = windows + [extra + data["eval"]["wiki"][1]]
        yield (*batch(windows[:1]), 512)
        for j in range(1, 32, 4):
            yield (*batch(windows[j : j + 4]), min(4, 32 - j) * 512)
    else:
        yield (*batch(windows), 2048)


def hidden(m, data, key):
    items = []
    for ids, _, n in batches(data, key):
        h = m.model(input_ids=ids.cuda(), use_cache=False).last_hidden_state
        items.append(h.flatten(0, 1)[:n].cpu())
    return torch.cat(items)


def scores(m, head, ref, h, y, width, stream):
    digest_all = hashlib.sha256()
    sums = []
    hashes = []
    for x, t, label in zip(h.split(128), ref.split(128), y.split(128), strict=True):
        z = capped(m.lm_head, x.cuda())
        check(torch.isfinite(z).all(), "nonfinite")
        raw = z.contiguous().cpu().view(torch.uint8).numpy()
        digest_all.update(raw)
        hashes.append(digest(raw))
        if stream is not None:
            stream.write(raw)
        r = capped(head, t.cuda())
        lp = r.float().log_softmax(-1)
        lq = z.float().log_softmax(-1)
        kl = (lp.exp() * (lp - lq)).sum(1, dtype=torch.float64)
        nll = -lq.gather(1, label.cuda()[:, None]).flatten()
        top = z.argmax(1) == r.argmax(1)
        sums.append(torch.stack([kl, nll, top], 1))

    def row(s):
        kl, nll, top = s.mean(0).tolist()
        return dict(kl=kl, ppl=math.exp(nll), top1_pct=100 * top, targets=len(s))

    s = torch.cat(sums)
    check(torch.isfinite(s).all(), "scores")
    return dict(
        **row(s),
        logit_sha256=digest_all.hexdigest(),
        windows=[row(w) for w in s.split(width)],
        logit_sha256_128=hashes,
    )


def dataset():
    proof = read(RES / "overlap.json")
    check(
        proof["freeze"] == sha(FREEZE)
        and sha(TMP / "data.json") == proof["data_sha256"],
        "frozen corpus",
    )
    return read(TMP / "data.json")


def run(cal, group):
    sel = verify()
    data = dataset()
    if group == "teacher":
        m = streamed()
        gen = greedy(m, data["prompts"])
        states = {k: hidden(m, data, k) for k in SPLITS}
        return dict(reference=store("test_reference", states), greedy=gen)
    check(sha(path("test_reference")) == record("test_teacher")["reference"], "teacher")
    ref = changes("test_reference")
    m = rt.load_packed(A, "cuda")
    head = teacher().lm_head.cuda()
    default = torch.tensor(rt.GAUSSIAN, dtype=torch.half, device="cuda")
    tags = sel["tags"][int(group) * 5 : int(group) * 5 + 5]
    results = {}
    for tag in tags:
        check_state(sel, tag)
        for p in m.modules():
            if isinstance(p, rt.PackedLinear) and p.signs is not None:
                p.levels = default
        apply(m, slots(tag))
        gen = greedy(m, data["prompts"])
        rows = {}
        warm = {}
        for k in SPLITS:
            y = torch.tensor(data["eval"][k])
            h = hidden(m, data, k)
            rows[k] = scores(m, head, ref[k], h, y.flatten(), y.size(1), None)
            if k in gen:
                rows[k].update(
                    greedy=gen[k],
                    exact16=sum(
                        a == b
                        for a, b in zip(
                            gen[k], record("test_teacher")["greedy"][k], strict=True
                        )
                    ),
                )
            if tag == sel["BEST"]:
                warm[k] = h
            print(tag, k, rows[k]["kl"], rows[k]["ppl"])
        if warm:
            store("warm", warm)
        if tag in ("A", "B3"):
            old = read(PRIOR / ("evaluate_" + tag + ".json"))["result"]
            mismatches = [
                (s, k) for s in SPLITS for k, v in rows[s].items() if v != old[s][k]
            ]
            print("control mismatches", mismatches)
            check(not mismatches and rows == old, "control replay")
        results[tag] = rows
    return results
