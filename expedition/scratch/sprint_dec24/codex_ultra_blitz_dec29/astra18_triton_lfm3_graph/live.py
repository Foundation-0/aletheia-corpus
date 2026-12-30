"""Offline checkpoint streaming, paired full-logit tests and real greedy generation."""

import hashlib, json, math, time, gc
from pathlib import Path
import torch
from protocol import A16, LF, HOME, read, need, sha, digest
from router import HoloGraphRouter
from fixtures import corpus, fuzz, prompt, answer


def log(*args):
    with open("live.progress", "a") as f:
        print(time.time_ns(), *args, file=f)
    print(*args, flush=True)


def load(p):
    from transformers import Lfm3ForCausalLM, Lfm3Config, AutoTokenizer, __version__
    from transformers.models.lfm3.modeling_lfm3 import Lfm3RotaryEmbedding

    for file, h in p["sources"].items():
        if "LFM3" in file:
            need(sha(HOME / file) == h, file)
    tok = AutoTokenizer.from_pretrained(
        str(LF), local_files_only=True, trust_remote_code=False
    )
    cfg = Lfm3Config.from_dict(read(LF / "config.json"))
    # Cached LiquidAI implementation uses zero-tail partial RoPE under the
    # default name. Native HF represents precisely this layout as proportional.
    cfg.rope_parameters["full_attention"]["rope_type"] = "proportional"
    cfg._attn_implementation = "sdpa"
    with torch.device("meta"):
        net = Lfm3ForCausalLM(cfg)
    net.model.rotary_emb = Lfm3RotaryEmbedding(cfg).cuda()
    freq = net.model.rotary_emb.full_attention_inv_freq.cpu()
    need(
        torch.allclose(freq[:32], 1 / (1000000.0 ** (torch.arange(32) / 64)))
        and (freq[32:] == 0).all().item(),
        "partial RoPE",
    )
    seen = set()
    # Read one tensor at a time, without mapping the multi-GiB checkpoint into process RSS.
    with (LF / "model.safetensors").open("rb") as f:
        header = json.loads(f.read(int.from_bytes(f.read(8), "little")))
        start = f.tell()
        header.pop("__metadata__", None)
        for key, v in sorted(
            header.items(), key=lambda item: item[1]["data_offsets"][0]
        ):
            dst = key.replace(".self_attn.gate_proj.", ".self_attn.g_proj.")
            path, name = dst.rsplit(".", 1)
            module = net.get_submodule(path)
            lo, hi = v["data_offsets"]
            need(
                v["dtype"] == "BF16"
                and list(getattr(module, name).shape) == v["shape"]
                and hi - lo == 2 * math.prod(v["shape"])
                and f.tell() == start + lo,
                key,
            )
            data = bytearray(hi - lo)
            need(f.readinto(data) == len(data), "short checkpoint")
            w = (
                torch.frombuffer(data, dtype=torch.bfloat16)
                .reshape(v["shape"])
                .to("cuda")
            )
            setattr(module, name, torch.nn.Parameter(w, requires_grad=False))
            seen.add(dst)
            del data, w
        need(not f.read(1), "trailing checkpoint")
    net.lm_head.weight = net.model.embed_tokens.weight
    need(
        seen == set(dict(net.named_parameters()))
        and all(t.is_cuda and t.dtype == torch.bfloat16 for t in net.parameters()),
        "coverage",
    )
    need(all(t.is_cuda for t in net.buffers()), "buffer placement")
    meta = dict(
        tensors=len(seen),
        params=sum(t.numel() for t in net.parameters()),
        dtype="bfloat16",
        transformers=__version__,
        snapshot=LF.name,
        sha=p["sources"][str((LF / "model.safetensors").relative_to(HOME))],
        rope=freq.tolist(),
        tied=net.lm_head.weight is net.model.embed_tokens.weight,
        attention=cfg._attn_implementation,
    )
    log("loaded", meta["params"], meta["tensors"], torch.cuda.memory_allocated())
    return net.eval(), tok, meta


class Language:
    def __init__(self, model, tok):
        self.model = model
        self.tok = tok

    def pack(self, raw):
        return self.tok(
            [v.decode("utf8", errors="replace") for v in raw],
            padding=True,
            return_tensors="pt",
            return_token_type_ids=False,
        ).to("cuda")

    def __call__(self, raw, resident=None):
        features = self.pack(raw) if resident is None else resident
        return self.model(**features, use_cache=False).logits

    def greedy(self, task, raw):
        ids = self.tok.apply_chat_template(
            prompt(task, raw),
            add_generation_prompt=True,
            enable_thinking=False,
            tokenize=True,
            return_dict=False,
        )
        x = torch.tensor([ids], dtype=torch.long, device="cuda")
        cache = None
        tokens = []
        stop = "limit"
        s = ""
        for _ in range(12):
            out = self.model(input_ids=x, cache=cache, use_cache=True, logits_to_keep=1)
            cache = out.cache
            x = out.logits[:, -1].argmax(dim=-1, keepdim=True)
            token = x.item()
            tokens.append(token)
            if token == self.tok.eos_token_id:
                stop = "eos"
                break
            s = self.tok.decode(tokens, skip_special_tokens=False)
            if "\n" in s:
                stop = "newline"
                s = s.split("\n", 1)[0]
                break
        return dict(
            prompt_sha=digest(ids),
            length=len(ids),
            tokens=tokens,
            stop=stop,
            text=s,
            pred=answer(task, s),
        )


def compare(a, b):
    need(a.shape == b.shape and a.dtype == b.dtype == torch.bfloat16, "logit layout")

    def pin(v):
        return hashlib.sha256(
            memoryview(v.contiguous().view(torch.uint8).cpu().numpy())
        ).hexdigest()

    return dict(
        shape=list(a.shape),
        elements=a.numel(),
        mismatch=torch.count_nonzero(a.view(torch.int16) != b.view(torch.int16)).item(),
        base=pin(a),
        routed=pin(b),
        finite=torch.isfinite(a).all().item() and torch.isfinite(b).all().item(),
    )


def text_test(board, base, router):
    data = read(A16 / "windows.json")
    results = {}
    for tag in ["wiki", "python"]:
        texts = [bytes.fromhex(v) for _, _, v in data[tag + "_test"][:32]]
        batches = [texts[i : i + 4] for i in range(0, 32, 4)]
        packed = [(batch, base.pack(batch)) for batch in batches]
        calls = {"base": base, "routed": router.text_batch}
        checks = []
        for raw, resident in packed:
            a, b = base(raw, resident), router.text_batch(raw, resident)
            checks.append(
                dict(
                    **compare(a, b),
                    ids=resident.input_ids.tolist(),
                    source=digest([v.hex() for v in raw]),
                )
            )
            del a, b
        results[tag] = checks

        def block(fn):
            for _ in range(6):
                for raw, resident in packed:
                    fn(raw, resident)

        for fn in calls.values():
            block(fn)
        for i in range(16):
            for arm in ["base", "routed"] if i % 2 == 0 else ["routed", "base"]:
                board.measure(f"{tag}/{i}/{arm}", 48, lambda: block(calls[arm]))
        log(
            tag,
            "text",
            sum(v["elements"] for v in checks),
            sum(v["mismatch"] for v in checks),
        )
    return results


def fuzz_test(base, router):
    checks = []
    for kind, raw, valid in fuzz():
        result = router(raw)
        row = dict(kind=kind, raw=raw.hex(), typed=isinstance(result, dict))
        if isinstance(result, dict):
            row["witness"] = result
        else:
            row["logits"] = compare(base([raw]), result)
        checks.append(row)
        del result
    log("fuzz", len(checks))
    return checks


@torch.inference_mode()
def study(board, p):
    model, tok, meta = load(p)
    base = Language(model, tok)
    router = HoloGraphRouter(base)
    cases = corpus()
    for i in (0, 224, 504, 840, 1119):
        task, _, _, _, _, raw = cases[i]
        log("warmup", task, base.greedy(task, raw))
        router(raw)
    gc.collect()
    torch.cuda.empty_cache()
    text = text_test(board, base, router)
    fz = fuzz_test(base, router)
    torch.cuda.empty_cache()

    def greedy():
        out = []
        for i, (task, _, _, _, _, raw) in enumerate(cases):
            out.append(base.greedy(task, raw))
            if (i + 1) % 140 == 0:
                log("base", i + 1, "peak", torch.cuda.max_memory_reserved())
        return out

    predictions = board.measure("structured/base", len(cases), greedy)
    # Let board power settle after decoding. This is outside the measured span.
    time.sleep(2)

    def route():
        return [router(raw) for *_, raw in cases]

    route()
    witnesses = board.measure("structured/routed", len(cases), route, True)
    rows = [
        dict(
            task=task,
            depth=h,
            pair=j,
            mode=mode,
            side=side,
            raw=raw.decode(),
            base=pred,
            witness=w,
        )
        for (task, h, j, mode, side, raw), pred, w in zip(cases, predictions, witnesses)
    ]
    log(
        "structured",
        len(rows),
        sum(r["witness"]["answer"] == r["base"]["pred"] for r in rows),
    )
    return dict(model=meta, text=text, fuzz=fz, rows=rows)
