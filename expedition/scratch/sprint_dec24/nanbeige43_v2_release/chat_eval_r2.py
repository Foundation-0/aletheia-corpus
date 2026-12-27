"""R2 generation only. Invoke with bash run_chat_eval_r2.sh."""
import hashlib
import os
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
if os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") != "1":
    raise SystemExit("Run via run_chat_eval_r2.sh")
from chat_eval import e, folder, prompts, tier, torch, transformers, work

MODES = {"direct": (5, 192), "thinking": (2, 512)}
RESIDENT = 20


def stream(layer):
    # Upload one layer at a time on the current stream, including on the second loop.
    cpu = layer.state_dict()

    def upload(module, args):
        state = {name: t.cuda(non_blocking=True) for name, t in cpu.items()}
        module.load_state_dict(state, strict=True, assign=True)

    def release(module, args, output):
        module.load_state_dict(cpu, strict=True, assign=True)

    layer.register_forward_pre_hook(upload)
    layer.register_forward_hook(release, always_call=True)


def reference():
    model = e.sp.architecture(e.SNAP, "cuda")
    state = {}
    for name, handle in e.source(verify_hashes=True).items():
        tensor = handle.get_tensor(name)
        if name == e.sp.EMBED:
            state[name] = tensor
        elif name.startswith("model.layers.") and int(name.split(".")[2]) >= RESIDENT:
            state[name] = tensor.pin_memory()
        else:
            state[name] = tensor.cuda()
    model.load_state_dict(state, strict=True, assign=True)
    embedding = model.model.embed_tokens
    embedding.register_forward_pre_hook(lambda m, args: (args[0].cpu(),))
    embedding.register_forward_hook(lambda m, args, output: output.cuda())
    for layer in model.model.layers[RESIDENT:]:
        stream(layer)
    return model.eval()


def repeats(ids):
    for k in range(1, len(ids)//3+1):
        for j in range(len(ids)-3*k+1):
            if ids[j:j+k] == ids[j+k:j+2*k] == ids[j+2*k:j+3*k]:
                yield [j, k]


def generate(model, arm, tok, mode, spec, sampler, r1):
    batch = [torch.tensor([p], device="cuda") for p in spec["prompt_ids"]]
    torch.cuda.synchronize()
    start = time.monotonic()
    outputs = []
    for i, ids in enumerate(batch, 1):
        out = e.greedy(model, ids, spec["max_new_tokens"], tok.eos_token_id)
        outputs.append(out)
        print(arm, mode, i, len(out[0]), out[0][-1], round(out[1]+out[2], 2), "s")
    torch.cuda.synchronize()
    end = time.monotonic()
    sampler.through(end)
    samples = tuple(sampler.samples)
    lo = max(i for i, x in enumerate(samples) if x.t <= start)
    hi = next(i for i, x in enumerate(samples) if x.t >= end)
    trace = [x._replace(t=x.t-start) for x in samples[lo:hi+1]]
    n = sum(len(x[0]) for x in outputs)
    stats = e.energy(trace, 0, end-start, n, sampler.source)
    stats.update(window=f"{mode} including prefill and EOS", seconds=end-start, generated_tokens=n,
                 decode_tok_s=(n-len(batch))/sum(x[2] for x in outputs), trace_columns=e.Sample._fields,
                 trace_time_origin="generation start, seconds", trace=trace)
    examples = {}
    for i, (tokens, pre, dec) in enumerate(outputs, 1):
        key = f"P{i}"
        raw = tok.decode(tokens, skip_special_tokens=False, clean_up_tokenization_spaces=False)
        eos = tokens[-1] == tok.eos_token_id
        final = raw if mode == "direct" else raw.partition("</think>")[2]
        triplets = list(repeats(tokens))
        x = dict(prompt=prompts[i-1], token_ids=tokens, completion=raw, generated_tokens=len(tokens),
                 final_answer=final.removesuffix(tok.eos_token).strip(), eos_hit=eos,
                 stop="eos" if eos else "length", triple_repeat=bool(triplets),
                 triple_repeat_start_width=triplets, prefill_seconds=pre, decode_seconds=dec)
        if mode == "thinking":
            prior = r1["arms"][arm]["examples"][key]["token_ids"]
            x["r1_prefix_matches"] = tokens[:len(prior)] == prior
        examples[key] = x
        print(key, repr(x["final_answer"]), triplets)
    return dict(examples=examples, nvml_telemetry=stats, nan_logits=0, inf_logits=0)


def measure(arm, uuid, tok, modes, r1):
    torch.cuda.reset_peak_memory_stats()
    with e.Sampler(uuid) as sampler:
        model = reference() if arm == e.REFERENCE else e.sp.load_packed(folder, "cuda")
        warmup = torch.tensor([modes["direct"]["prompt_ids"][0]], device="cuda")
        e.greedy(model, warmup, 2, None)
        result = {mode: generate(model, arm, tok, mode, spec, sampler, r1) for mode, spec in modes.items()}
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
    for name in ["tokenizer.json", "tokenizer_config.json", "nanbeige_spheremap.py"]:
        src = here if name.endswith(".py") else e.SNAP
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
    for arm in [e.REFERENCE, tier]:
        print("Starting", arm)
        result = measure(arm, uuid, tok, modes, r1)
        result["post_cleanup_allocated_bytes"] = e.cleanup()
        data["arms"][arm] = result
        e.write_json(work/"run.json", data)


if __name__ == "__main__":
    run()
