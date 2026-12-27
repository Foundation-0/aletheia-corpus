"""Guarded full-model R4. Reuse the R2 streaming, prompt and chat measurement code."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time
from datetime import datetime, timezone

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from chat_eval_r2 import e, folder, generate, reference, RESIDENT, tier, torch, transformers, work
from chat_eval import dialogue, prompts

MODES = {"direct": (5, 384), "thinking": (2, 512)}


def telemetry(sampler, start, n, window):
    torch.cuda.synchronize()
    end = time.monotonic()
    sampler.through(end)
    samples = tuple(sampler.samples)
    lo = max(i for i, x in enumerate(samples) if x.t <= start)
    hi = next(i for i, x in enumerate(samples) if x.t >= end)
    trace = [x._replace(t=x.t-start) for x in samples[lo:hi+1]]
    stats = e.energy(trace, 0, end-start, n, sampler.source)
    stats.update(window=window, seconds=end-start, tokens=n, tok_s=n/(end-start),
                 trace_columns=e.Sample._fields, trace_time_origin="window start, seconds", trace=trace,
                 peak_sampled_board_mib=max(x.memory_mib for x in trace))
    return stats


def score_chat(model, dialogue_ids, chunk, sampler):
    ids = torch.tensor([dialogue_ids], device="cuda")
    rows, losses, past = [], [], None
    torch.cuda.synchronize()
    start = time.monotonic()
    for i in range(0, len(dialogue_ids)-1, chunk):
        target = ids[0, i+1:i+1+chunk]
        out = model.model(input_ids=ids[:, i:i+len(target)], past_key_values=past, use_cache=True)
        past = out.past_key_values
        logits = e.checked(e.sp.project(model, out.last_hidden_state[0]))
        losses.append((torch.nn.functional.cross_entropy(logits.double(), target, reduction="sum").item(), len(target)))
        rows.append(logits.cpu())
    stats = telemetry(sampler, start, len(dialogue_ids)-1, "teacher forcing including loss and logit copy")
    score = e.perplexity(losses)
    print("chat", chunk, score)
    return dict(**score, chunk_tokens=chunk, nan_logits=0, inf_logits=0, nvml_telemetry=stats), torch.cat(rows).split(8)


def probe(model, prompt, fused):
    # Count actual fused dispatches and layer visits only during the warmup.
    counts = dict(layers=0, ih4=0, head=0)
    def count_layer(*args):
        counts["layers"] += 1
    original = e.sp.PackedLinear._gemv
    def counted(layer, x):
        counts["ih4" if layer.kind == 2 else "head"] += 1
        return original(layer, x)
    hooks = [layer.register_forward_hook(count_layer) for layer in model.model.layers]
    e.sp.PackedLinear._gemv = counted
    try:
        e.greedy(model, prompt, 2, None)
    finally:
        e.sp.PackedLinear._gemv = original
        for hook in hooks:
            hook.remove()
    e.require(counts == dict(layers=88, ih4=308 if fused else 0, head=2 if fused else 0), "dispatch")
    return counts


def decode(model, ids, tok, sampler):
    # Fixed P3 prefix. Exclude prefill and its first output, include all KV,
    # logit checks, argmax and token transfers for the next 128 predictions.
    out = model.model(input_ids=ids, use_cache=True)
    first = int(e.checked(e.sp.project(model, out.last_hidden_state[:, -1])).argmax())
    tokens = [first]
    torch.cuda.synchronize()
    start = time.monotonic()
    for _ in range(128):
        out = model.model(input_ids=ids.new_full((1, 1), tokens[-1]),
                          past_key_values=out.past_key_values, use_cache=True)
        tokens.append(int(e.checked(e.sp.project(model, out.last_hidden_state[:, -1])).argmax()))
    stats = telemetry(sampler, start, 128, "direct P3 outputs 2 through 129, decode only")
    e.require(tok.eos_token_id not in tokens, "short decode")
    print("decode", stats["tok_s"], stats["energy_j_per_tok"])
    return dict(nvml_telemetry=stats, first_token=first, token_ids=tokens[1:], nan_logits=0, inf_logits=0)


def measure(arm, uuid, tok, modes, r1, ids, refs):
    torch.cuda.reset_peak_memory_stats()
    with e.Sampler(uuid) as sampler:
        model = reference() if arm == e.REFERENCE else e.sp.load_packed(folder, "cuda")
        p3 = torch.tensor([modes["direct"]["prompt_ids"][2]], device="cuda")
        result = dict(warmup_prefill_plus_one_step=probe(model, p3, arm == tier))
        for chunk, key in [(8, "corpus"), (1, "autoregressive_corpus")]:
            result[key], rows = score_chat(model, ids, chunk, sampler)
            if arm == e.REFERENCE:
                refs[key] = rows
            else:
                result[key]["comparison"] = e.compare_logits(refs[key], rows)
        result["decode"] = decode(model, p3, tok, sampler)
        for mode, spec in modes.items():
            result[mode] = generate(model, arm, tok, mode, spec, sampler, r1)
            stats = result[mode]["nvml_telemetry"]
            stats.update(tok_s=stats["generated_tokens"]/stats["seconds"],
                         peak_sampled_board_mib=max(row[-1] for row in stats["trace"]))
        result.update(peak_allocated_mib=torch.cuda.max_memory_allocated()/2**20,
                      peak_reserved_mib=torch.cuda.max_memory_reserved()/2**20,
                      peak_sampled_board_mib=max(x.memory_mib for x in sampler.samples))
    return result

@torch.inference_mode()
def run():
    props = e.gpu_setup()
    torch.manual_seed(e.SEED)
    torch.use_deterministic_algorithms(True)
    uuid = subprocess.check_output(["nvidia-smi", "--id=0", "--query-gpu=uuid", "--format=csv,noheader"], text=True).strip()
    digest = (work/"pre_sha").read_text().split()[0]
    r1_path = here/"metrics/nanbeige43_v2_chat_eval_receipt.json"
    r1 = e.read_json(r1_path)
    e.require(digest == e.read_json(folder/"quant_manifest.json")["model_sha256"] == r1["model_sha256"], "packed SHA")
    for name in ["tokenizer.json", "tokenizer_config.json"]:
        src = e.SNAP
        e.require(e.sha256(src/name) == e.sha256(folder/name), name)
    tok = transformers.AutoTokenizer.from_pretrained(e.SNAP, local_files_only=True)
    template = e.read_json(e.SNAP/"tokenizer_config.json")["chat_template"]
    e.require(tok.chat_template == template and tok.eos_token_id == 166101, "template or EOS")
    modes = {}
    for mode, (count, cap) in MODES.items():
        kwargs = dict(enable_thinking=False) if mode == "direct" else {}
        inputs = []
        for i, prompt in enumerate(prompts[:count]):
            e.require(prompt == r1["arms"][e.REFERENCE]["examples"][f"P{i+1}"]["prompt"], "prompt drift")
            chat = [dict(role="user", content=prompt)]
            ids = tok.apply_chat_template(chat, tokenize=True, add_generation_prompt=True, **kwargs)
            suffix = "<think>\n\n</think>\n\n" if mode == "direct" else "<think>\n"
            e.require(tok.decode(ids).endswith(suffix), "unexpected generation prefix")
            if mode == "thinking":
                e.require(ids == r1["protocol"]["prompt_ids"][i], "R1 prefix")
            inputs.append(ids)
        modes[mode] = dict(max_new_tokens=cap, template_kwargs=kwargs, prompt_ids=inputs, assistant_prefix=suffix)
    data = dict(model=e.REPO, revision=e.REV, source_sha256=e.SHARDS, model_sha256=digest,
                gpu=props.name, uuid=uuid, torch=torch.__version__, transformers=transformers.__version__,
                timestamp_utc=datetime.now(timezone.utc).isoformat(), arms={}, r1_sha256=e.sha256(r1_path),
                protocol=dict(template_sha256=hashlib.sha256(template.encode()).hexdigest(),
                              tokenizer=type(tok).__name__, add_generation_prompt=True, modes=modes,
                              greedy=True, batch_size=1, seed=e.SEED, eos=tok.eos_token_id, stop_on_eos=True,
                              bf16_embedding="CPU lookup", streamed_bf16_layers=22-RESIDENT,
                              logits_check="torch.isfinite on every projected logit at every greedy step, abort on failure"))
    ids = tok.apply_chat_template(dialogue, tokenize=True, add_generation_prompt=False)
    e.require(ids == r1["protocol"]["dialogue_ids"] and len(ids) == 290, "R1 chat tokens")
    data["protocol"].update(dialogue=dialogue, dialogue_ids=ids, scoring=r1["protocol"]["scoring"],
                            chunk_tokens=[8, 1], decode="direct P3 after prefill, 128 greedy steps")
    data.update(runtime_sha256=e.sha256(Path(e.sp.__file__)), prompt_rubric=r1["prompt_rubric"])
    refs = {}
    for arm in [e.REFERENCE, tier]:
        print("Starting", arm)
        result = measure(arm, uuid, tok, modes, r1, ids, refs)
        result["post_cleanup_allocated_bytes"] = e.cleanup()
        data["arms"][arm] = result
        (work/"run.json").write_text(json.dumps(data, allow_nan=False))


if __name__ == "__main__":
    run()
