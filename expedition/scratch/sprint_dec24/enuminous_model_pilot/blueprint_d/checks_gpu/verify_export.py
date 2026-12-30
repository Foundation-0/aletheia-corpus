"""Read-only post-decision checks. No search or held-out evaluation."""
import argparse
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import pilot_d_stage1 as p


def cold_check(torch, frozen):
    from transformers import AutoModelForCausalLM, AutoTokenizer

    path = p.ROOT / p.CFG["export"]
    request = p.read_json(p.ROOT / "cold_request.json")
    reference = p.ROOT / "cold_reference.f32"
    p.verify_file(reference, request["reference_sha256"])
    files = {f.name: {"bytes": f.stat().st_size, "sha256": p.file_hash(f)}
             for f in sorted(path.iterdir()) if f.is_file()}
    p.require({n: x["sha256"] for n, x in files.items()} == frozen["export_hashes"]
              == request["checkpoints"], "export manifest mismatch")
    model = AutoModelForCausalLM.from_pretrained(
        path, trust_remote_code=False, local_files_only=True, use_safetensors=True,
        dtype=torch.bfloat16, device_map={"": "cuda:0"}, attn_implementation="sdpa"
    ).eval().requires_grad_(False)
    p.require(model.config.num_hidden_layers == len(model.model.layers) == 22
              and type(model).__name__ == "Qwen2ForCausalLM" and model.dtype == torch.bfloat16,
              "unexpected export architecture or dtype")
    prompt_ids = torch.tensor(request["prompts"][:1], device="cuda:0")
    logits = model(input_ids=prompt_ids, use_cache=False).logits[0].float().cpu().numpy()
    ref = np.fromfile(reference, dtype="<f4").reshape(128, 151936)
    diff = float(np.max(np.abs(logits - ref)))
    bitwise = logits.tobytes() == ref.tobytes()
    tokenizer = AutoTokenizer.from_pretrained(path, local_files_only=True, trust_remote_code=False)
    prompt = "Explain in two sentences why the sky looks blue during the day."
    chat = tokenizer.apply_chat_template([dict(role="user", content=prompt)],
                                         tokenize=False, add_generation_prompt=True)
    batch = tokenizer(chat, add_special_tokens=False, return_tensors="pt").to("cuda:0")
    out = model.generate(**batch, max_new_tokens=20, min_new_tokens=20, do_sample=False, num_beams=1,
                         use_cache=True, repetition_penalty=1.0, temperature=None, top_p=None, top_k=None)
    ids = out[0, batch.input_ids.shape[1]:].tolist()
    sample = tokenizer.decode(ids, skip_special_tokens=True)
    result = dict(architecture=type(model).__name__, depth=model.config.num_hidden_layers,
                  bitwise_equal=bitwise, max_abs_logit_diff=diff, logits=int(logits.size),
                  files=files, prompt=prompt, token_ids=ids, output=sample, distinct_ids=len(set(ids)))
    p.emit(p.ROOT / "independent_cold.json", result)
    print(f"Vanilla {type(model).__name__}, depth {model.config.num_hidden_layers}, "
          f"max_abs_logit_diff={diff}, bitwise_equal={bitwise}")
    print(f"Greedy prompt | {prompt}\n{len(ids)} new tokens | {sample}")
    p.require(diff <= p.GATES["cold_reload_max_abs"] and len(ids) == 20, "reload or length failure")


def calibration_check(torch, frozen):
    p.verify_base(full=True)
    tokens, _ = p.verify_inputs()
    engine = p.gpu_engine(torch, p.load_vanilla(torch, p.BASE))
    ids, teacher, _ = p.capture_teacher(engine, tokens["cal"], calibration=True)
    values = {}
    for name in (p.TEACHER, *p.ARMS):
        state = p.state(()) if name == p.TEACHER else p.state(*frozen["models"][name])
        rows = p.score_rows(engine, ids, teacher, state)
        kl, nll = map(float, rows.mean(axis=0))
        loss = float(rows.mean())
        values[name] = dict(KL=kl, NLL=nll, L_cal=loss,
                            matches_frozen=None if name == p.TEACHER else loss == frozen["calibration_losses"][name])
    p.emit(p.ROOT / "calibration_components.json", values)
    print(sum(v["matches_frozen"] is True for v in values.values()), "of", len(p.ARMS),
          "final-arm calibration objectives exactly reproduced")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("check", choices=("cold", "calibration"))
    args = parser.parse_args()
    p.check_packages()
    p.verify_file(p.ROOT / "decision.json", p.read_json(p.ROOT / "completion.json")["decision_sha256"])
    p.verify_file(p.ROOT / "decision.json", p.file_hash(p.ROOT / "offline_replay.json"))
    decision = p.read_json(p.ROOT / "decision.json")
    p.require(decision["preregistration"] == p.freeze_hashes(), "preregistration drift")
    p.verify_file(p.ROOT / "freeze.json", decision["freeze_sha256"])
    frozen = p.read_json(p.ROOT / "freeze.json")
    torch, device = p.configure_gpu()
    p.require(device == frozen["device"], "GPU changed")
    with torch.inference_mode():
        (cold_check if args.check == "cold" else calibration_check)(torch, frozen)


if __name__ == "__main__":
    main()
