"""Guarded read-only GPU diagnostics for Blueprint D v1.0 why-peel audit.

Modes: parity (Task 3), grid (Task 4), gen (Task 5). D_cal ONLY for all scoring.
Never writes to blueprint_d/ or the frozen export; results go to $TMPDIR.
"""
import argparse
import gc
import gzip
import importlib.util
import json
import math
import os
from pathlib import Path

import numpy as np
import torch

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d")
EXPORT = Path("[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l")
CFG = json.loads((ROOT / "stage1_d.json").read_bytes())
FREEZE = json.loads((EXPORT / "freeze.json").read_bytes())
GRID = CFG["search"]["gain_grid"]
ONE = GRID.index(1.0)
BASE = Path(CFG["base"]["snapshot"])
EXPORTED = EXPORT / "model_rsi_det_22l"

spec = importlib.util.spec_from_file_location("pilot_d_stage1", ROOT / "pilot_d_stage1.py")
pilot = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pilot)

witness = json.loads(gzip.decompress((ROOT / "partitions_d.json.gz").read_bytes()))
CAL_IDS = np.asarray(witness["selected"]["cal"]["tokens"], dtype="<i4")
assert CAL_IDS.shape == (32, 128)
DET_MASK = list(FREEZE["models"]["rsi_det_22l"][0])
DET_GAINS = list(FREEZE["models"]["rsi_det_22l"][1])
MASK_DET = list(FREEZE["models"]["rsi_mask_det_22l"][0])
L2_MASK = [12, 13, 14, 15, 16, 17]
SHORT_MASK = [12, 14, 15, 16, 17, 26]
DIAG24_MASK = [12, 13, 14, 15]
assert DET_MASK == [11, 12, 13, 14, 15, 16]


def load_engine(directory):
    from transformers import AutoModelForCausalLM
    model = AutoModelForCausalLM.from_pretrained(
        str(directory), local_files_only=True, trust_remote_code=False, use_safetensors=True,
        dtype=torch.bfloat16, device_map={"": "cuda:0"}, attn_implementation="sdpa",
    ).eval().requires_grad_(False)
    return model, pilot.gpu_engine(torch, model)


def set_model(engine, mask, gain_map=None):
    """Set mask and arbitrary float gains (alpha=branch 0, beta=branch 1) by folding."""
    gain_map = gain_map or {}
    mask = tuple(sorted(mask))
    layers = pilot.kept(mask)
    model = engine.model
    if engine.mask != mask:
        model.model.layers = torch.nn.ModuleList(engine.layers[i] for i in layers)
        for pos, i in enumerate(layers):
            engine.layers[i].layer_idx = pos
        model.config.num_hidden_layers = len(layers)
        model.config.layer_types = [engine.types[i] for i in layers]
        engine.mask = mask
        engine.active_gains = {}
    for layer, branch in ((l, b) for l in layers for b in (0, 1)):
        value = float(gain_map.get((layer, branch), 1.0))
        if engine.active_gains.get((layer, branch), 1.0) != value:
            original = engine.weights[layer][branch]
            proj = engine.projections[layer][branch]
            proj.weight = torch.nn.Parameter(
                original if value == 1.0 else original * value, requires_grad=False)
            engine.active_gains[(layer, branch)] = value


def score_current(engine, ids, teacher):
    """Exact pilot scoring of currently activated weights on D_cal (KL/NLL/L_cal)."""
    positions = CFG["objective"]["positions_per_row"]
    out = torch.empty((len(ids) * positions, 2), device="cuda:0", dtype=torch.float32)
    for start in range(0, len(ids), CFG["objective"]["batch"]):
        batch = ids[start:start + CFG["objective"]["batch"]]
        labels = batch[:, 1:].reshape(-1)
        for offset, logits in pilot.projected_tiles(engine.model, batch, positions):
            size = len(logits)
            begin = start * positions + offset
            ref = teacher[begin:begin + size].to("cuda:0")
            out[begin:begin + size].copy_(pilot.tile_metrics(torch, ref, logits, labels[offset:offset + size]))
    rows = out.reshape(len(ids), positions, 2).mean(dim=1, dtype=torch.float64).cpu().numpy()
    kl = float(rows[:, 0].mean())
    nll = float(rows[:, 1].mean())
    return dict(L_cal=0.5 * kl + 0.5 * nll, KL=kl, NLL=nll)


def capture_cal(engine):
    print("MEM_AFTER_CAPTURE", torch.cuda.memory_allocated(), flush=True)
    ids, teacher, _ = pilot.capture_teacher(engine, CAL_IDS, calibration=True)
    print("MEM_AFTER_CAPTURE_CC", torch.cuda.memory_allocated(), flush=True)
    return ids, teacher


def bf16_ulp(v):
    a = abs(float(v))
    t = torch.tensor(a, dtype=torch.bfloat16)
    i = int(t.view(torch.int16).item())
    nxt = torch.tensor(i + 1, dtype=torch.int16).view(torch.bfloat16).float().item()
    return float(nxt - float(t))


def detach_report(name):
    gc.collect()
    torch.cuda.empty_cache()
    allocated = torch.cuda.memory_allocated()
    if allocated:
        seen, total = [], 0
        for obj in gc.get_objects():
            if torch.is_tensor(obj) and obj.device.type == "cuda":
                b = obj.numel() * obj.element_size()
                total += b
                if len(seen) < 12:
                    seen.append((tuple(obj.shape), str(obj.dtype), b))
        print("CUDA_LEAK_DEBUG", name, "allocated", allocated, "gc_tracked_tensor_bytes", total, "samples", seen, flush=True)
    print("EXIT_CUDA_MEMORY_ALLOCATED", name, allocated, flush=True)
    assert allocated == 0


# ---------------- Task 3: folding parity ----------------
def mode_parity():
    model, engine = load_engine(BASE)
    ids, teacher = capture_cal(engine)
    det = pilot.state(DET_MASK, DET_GAINS)
    folded_L = pilot.score_rows(engine, ids, teacher, det).mean()
    frozen_L = FREEZE["calibration_losses"]["rsi_det_22l"]
    single_prompt_max = pilot.runtime_fold_parity(engine, ids, det)

    # Stream runtime-scaled BF16 vs folded BF16 over ALL 32 calibration windows
    ab = {}
    for i, layer in enumerate(pilot.kept(DET_MASK)):
        ab[layer] = (GRID[DET_GAINS[2 * i]], GRID[DET_GAINS[2 * i + 1]])
    folded_gain_map = {(l, b): ab[l][b] for l in ab for b in (0, 1)}
    diff_sum = 0.0
    max_diff = 0.0
    nonzero = 0
    max_loc = None
    metrics = np.empty((len(ids) * CFG["objective"]["positions_per_row"], 2), dtype=np.float64)
    rt_metrics = np.empty_like(metrics)
    for start in range(0, len(ids), CFG["objective"]["batch"]):
        batch = ids[start:start + CFG["objective"]["batch"]]
        labels = batch[:, 1:].reshape(-1)
        positions = CFG["objective"]["positions_per_row"]
        # runtime-scaled: identity folded weights + output-scaling hooks
        set_model(engine, DET_MASK, {})
        hooks = []
        try:
            for (layer, branch), value in sorted(((l, b), ab[l][b]) for l in ab for b in (0, 1)):
                if value != 1.0:
                    hooks.append(engine.projections[layer][branch].register_forward_hook(
                        pilot.partial(pilot.scaled_output, value)))
            runtime_tiles = [(offset, logits) for offset, logits in pilot.projected_tiles(engine.model, batch, positions)]
        finally:
            for h in hooks:
                h.remove()
        # folded: exact exported weights, no hooks; step both tile generators in lockstep
        set_model(engine, DET_MASK, folded_gain_map)
        rt_iter = iter(runtime_tiles)
        for offset, fd in pilot.projected_tiles(engine.model, batch, positions):
            _, rt = next(rt_iter)
            d = (fd.float() - rt.float()).abs()
            diff_sum += float(d.sum())
            nonzero += int((d > 0).sum())
            local_max = float(d.max())
            if local_max > max_diff:
                max_diff = local_max
                flat = int(d.argmax())
                r, c = divmod(flat, d.shape[1])
                global_row = start * positions + offset + r
                max_loc = dict(logit_row=global_row, token_position=global_row // 151936,
                               vocab_index=c,
                               runtime_logit=float(rt[r, c]), folded_logit=float(fd[r, c]),
                               teacher_logit=float(teacher[global_row, c]),
                               target_token_id=int(labels[offset + r]),
                               runtime_argmax=int(rt[r].argmax()), folded_argmax=int(fd[r].argmax()),
                               teacher_argmax=int(teacher[global_row].argmax()))
                max_loc["bf16_ulp_at_runtime"] = bf16_ulp(max_loc["runtime_logit"])
                max_loc["bf16_ulp_at_folded"] = bf16_ulp(max_loc["folded_logit"])
            begin = start * positions + offset
            ref = teacher[begin:begin + len(rt)].to("cuda:0")
            metrics[begin:begin + len(rt)] = pilot.tile_metrics(torch, ref, fd, labels[offset:offset + len(rt)]).cpu().numpy()
            rt_metrics[begin:begin + len(rt)] = pilot.tile_metrics(torch, ref, rt, labels[offset:offset + len(rt)]).cpu().numpy()
        del runtime_tiles, rt_iter
    total_logits = len(ids) * CFG["objective"]["positions_per_row"] * CFG["model"]["vocab"]
    rows = metrics.reshape(len(ids), CFG["objective"]["positions_per_row"], 2).mean(axis=1)
    rt_rows = rt_metrics.reshape(len(ids), CFG["objective"]["positions_per_row"], 2).mean(axis=1)
    fd_kl, fd_nll = float(rows[:, 0].mean()), float(rows[:, 1].mean())
    rt_kl, rt_nll = float(rt_rows[:, 0].mean()), float(rt_rows[:, 1].mean())
    runtime_metrics = pilot.score_rows(engine, ids, teacher, pilot.state(DET_MASK, DET_GAINS))
    rt_kl_check, rt_nll_check = float(runtime_metrics[:, 0].mean()), float(runtime_metrics[:, 1].mean())
    assert abs(rt_kl_check - fd_kl) < 1e-9
    result = dict(
        folded_L_cal_via_pilot_score_rows=float(folded_L), frozen_L_cal=frozen_L,
        folded_minus_frozen=float(folded_L - frozen_L),
        runtime_fold_parity_first_prompt=single_prompt_max,
        all_cal_max_abs_logit_diff=max_diff, all_cal_mean_abs_logit_diff=diff_sum / total_logits,
        total_logits=total_logits, nonzero_logits=nonzero,
        max_diff_location=max_loc,
        runtime_KL=rt_kl, runtime_NLL=rt_nll, runtime_L_cal=0.5 * rt_kl + 0.5 * rt_nll,
        folded_KL=fd_kl, folded_NLL=fd_nll, folded_L_cal=0.5 * fd_kl + 0.5 * fd_nll,
        L_cal_diff_folded_minus_runtime=(0.5 * (fd_kl + fd_nll)) - (0.5 * (rt_kl + rt_nll)),
        KL_diff_folded_minus_runtime=fd_kl - rt_kl,
        NLL_diff_folded_minus_runtime=fd_nll - rt_nll,
    )
    print("PARITY_RESULT", json.dumps(result, indent=1), flush=True)
    Path(os.environ["TMPDIR"], "why_peel_parity.json").write_text(json.dumps(result, indent=1))
    print("MEM_BEFORE_DEL", torch.cuda.memory_allocated(), flush=True)
    del model, engine, ids, teacher, metrics, rt_metrics, runtime_metrics, hooks, det, ab, folded_gain_map
    del rt, fd, d, ref, batch, labels, offset
    print("MEM_AFTER_DEL", torch.cuda.memory_allocated(), flush=True)
    torch.cuda.empty_cache()
    print("MEM_AFTER_EMPTY", torch.cuda.memory_allocated(), flush=True)
    detach_report("parity")


# ---------------- Task 4: 2-parameter global grid + second pass ----------------
def mode_grid():
    model, engine = load_engine(BASE)
    ids, teacher = capture_cal(engine)
    kept = pilot.kept(MASK_DET)

    def eval_ab(alpha, beta):
        set_model(engine, MASK_DET, {(l, b): (alpha if b == 0 else beta) for l in kept for b in (0, 1)})
        return score_current(engine, ids, teacher)

    alphas = [0.9, 1.0, 1.05, 1.1, 1.15, 1.2]
    betas = [0.8, 0.85, 0.9, 0.95, 1.0, 1.05, 1.1]
    grid = []
    for a in alphas:
        for b in betas:
            m = eval_ab(a, b)
            grid.append(dict(alpha=a, beta=b, L_cal=m["L_cal"], KL=m["KL"], NLL=m["NLL"]))
    best = min(grid, key=lambda x: x["L_cal"])
    baseline = eval_ab(1.0, 1.0)
    # exact frozen rsi_det_22l via float-folded score_current (avoids pilot.activate cache reuse)
    det_ab = {}
    for i, layer in enumerate(kept):
        det_ab[layer] = (GRID[DET_GAINS[2 * i]], GRID[DET_GAINS[2 * i + 1]])
    set_model(engine, DET_MASK, {(l, b): det_ab[l][b] for l in kept for b in (0, 1)})
    det_score = score_current(engine, ids, teacher)
    frozen_det = FREEZE["calibration_losses"]["rsi_det_22l"]
    assert abs(det_score["L_cal"] - frozen_det) < 1e-12, "det recomputation mismatch"

    # Second +/-0.1 pass on D_cal ONLY, starting from det gains (co-adaptation headroom check)
    ab_det = {}
    for i, layer in enumerate(kept):
        ab_det[layer] = [GRID[DET_GAINS[2 * i]], GRID[DET_GAINS[2 * i + 1]]]
    cur = {k: list(v) for k, v in ab_det.items()}
    set_model(engine, DET_MASK, {(l, b): cur[l][b] for l in kept for b in (0, 1)})
    cur_score = score_current(engine, ids, teacher)
    second_pass = []
    for coord in range(44):
        layer = kept[coord // 2]
        branch = coord % 2
        anchor = cur[layer][branch]
        for step in (-0.1, 0.1):
            trial = round(anchor + step, 10)
            if trial < 0.8 - 1e-9 or trial > 1.2 + 1e-9:
                continue
            cur[layer][branch] = trial
            set_model(engine, DET_MASK, {(l, b): cur[l][b] for l in kept for b in (0, 1)})
            m = score_current(engine, ids, teacher)
            accepted = m["L_cal"] < cur_score["L_cal"]
            second_pass.append(dict(coord=coord, layer=layer, branch=branch, from_val=anchor, to_val=trial,
                                    L_cal=m["L_cal"], accepted=accepted))
            if accepted:
                cur_score = m
            else:
                cur[layer][branch] = anchor
    gain_over_greedy = baseline["L_cal"] - det_score["L_cal"]
    gain_2param = baseline["L_cal"] - best["L_cal"]
    result = dict(
        grid=grid, best_2param=best, baseline_identity=baseline,
        det_frozen_L_cal=frozen_det, det_recomputed=det_score,
        gain_over_greedy=float(gain_over_greedy), gain_2param=float(gain_2param),
        fraction_of_det_gain_captured_by_2param=float(gain_2param / gain_over_greedy),
        residual_per_layer_gain=float(det_score["L_cal"] - best["L_cal"]),
        second_pass_proposals=len(second_pass),
        second_pass_accepted=sum(1 for p in second_pass if p["accepted"]),
        second_pass_final_L_cal=cur_score["L_cal"],
        second_pass_improvement_over_det=float(det_score["L_cal"] - cur_score["L_cal"]),
        second_pass_accepted_edits=[p for p in second_pass if p["accepted"]],
        second_pass_beyond_pm01=[p for p in second_pass if p["to_val"] in (0.8, 1.2)],
    )
    print("GRID_RESULT", json.dumps(result, indent=1), flush=True)
    Path(os.environ["TMPDIR"], "why_peel_grid.json").write_text(json.dumps(result, indent=1))
    del model, engine, ids, teacher
    torch.cuda.empty_cache()
    detach_report("grid")


# ---------------- Task 5: real-world greedy generation ----------------
PROMPTS = [
    ("arithmetic",
     "A shop sells notebooks for $3 each. Maya buys 7 notebooks and pays with a $25 bill. How much change does she get? Answer with the amount in dollars."),
    ("python",
     "Write a Python function called `count_vowels` that returns the number of vowels (a, e, i, o, u, case-insensitive) in a given string. Return only the function definition."),
    ("factual",
     "Explain in two sentences why the sky looks blue during the day."),
    ("logic",
     "All librarians are punctual. Sam is not punctual. What can be concluded about Sam? Answer in one sentence."),
    ("summary",
     "Summarize in one sentence: The city council approved a new bike lane on Main Street after residents submitted 400 signatures, and construction begins in April."),
    ("formatting",
     "List exactly three items, numbered 1 to 3, each on its own line: the names of three primary colors."),
]


def generate_all(model, tokenizer, tag):
    out = {}
    for key, prompt in PROMPTS:
        inputs = tokenizer(prompt, return_tensors="pt").to("cuda:0")
        with torch.inference_mode():
            seq = model.generate(**inputs, do_sample=False, max_new_tokens=96,
                                 pad_token_id=tokenizer.eos_token_id, use_cache=False)
        new = seq[0, inputs["input_ids"].shape[1]:]
        text = tokenizer.decode(new, skip_special_tokens=True)
        out[key] = dict(prompt=prompt, new_tokens=int(new.numel()), completion=text)
        print(f"GEN {tag} {key}: {text!r}", flush=True)
    return out


def mode_gen():
    from transformers import AutoModelForCausalLM, AutoTokenizer
    tokenizer = AutoTokenizer.from_pretrained(str(BASE), local_files_only=True, trust_remote_code=False)
    model, engine = load_engine(BASE)
    transcripts = {}
    transcripts["teacher_28l"] = generate_all(model, tokenizer, "teacher_28l")
    # D_cal L_cal for 24L diagnostic (DIAGNOSTIC_ONLY) and 22L baselines using teacher logits
    ids, teacher = capture_cal(engine)
    cal_diag = {}
    for tag, mask in (("l2_norm_22l", L2_MASK), ("shortgpt_22l", SHORT_MASK),
                      ("diag24_drop_12_13_14_15", DIAG24_MASK), ("rsi_det_22l", DET_MASK)):
        candidate = pilot.state(DET_MASK, DET_GAINS) if tag == "rsi_det_22l" else pilot.state(mask)
        rows = pilot.score_rows(engine, ids, teacher, candidate)
        cal_diag[tag] = dict(L_cal=float(rows.mean()), KL=float(rows[:, 0].mean()), NLL=float(rows[:, 1].mean()))
    print("CAL_DIAG", json.dumps(cal_diag, indent=1), flush=True)
    # in-memory 22L arms on base engine
    for tag, mask in (("shortgpt_22l", SHORT_MASK), ("l2_norm_22l", L2_MASK),
                      ("diag24_drop_12_13_14_15", DIAG24_MASK)):
        set_model(engine, mask, {})
        transcripts[tag] = generate_all(model, tokenizer, tag)
    del engine, model
    torch.cuda.empty_cache()
    # fresh load of frozen export with trust_remote_code=False
    exported, exported_engine = load_engine(EXPORTED)
    assert exported.config.num_hidden_layers == 22
    transcripts["model_rsi_det_22l"] = generate_all(exported, tokenizer, "model_rsi_det_22l")
    del exported, exported_engine, ids, teacher, tokenizer
    torch.cuda.empty_cache()
    result = dict(transcripts=transcripts, cal_diag=cal_diag,
                  settings=dict(do_sample=False, max_new_tokens=96, chat_template=False, dtype="bfloat16"))
    Path(os.environ["TMPDIR"], "why_peel_gen.json").write_text(json.dumps(result, indent=1))
    detach_report("gen")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", required=True, choices=["parity", "grid", "gen"])
    args = parser.parse_args()
    torch.set_num_threads(4)
    torch.cuda.set_per_process_memory_fraction(0.85, 0)
    with torch.inference_mode():
        {"parity": mode_parity, "grid": mode_grid, "gen": mode_gen}[args.mode]()
