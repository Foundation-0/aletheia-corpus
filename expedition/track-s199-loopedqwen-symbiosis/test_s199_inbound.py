#!/usr/bin/env python3
"""Pure-CPU verification suite for Track S199 inbound EXP-Q95 sililoop prototype.

Strictly CPU-only (CUDA_VISIBLE_DEVICES="", tiny mock tensors, < 100 MiB RAM).
Zero bare asserts, zero unseeded RNG, LF-only, bit-identical across 3x -I parity:
  python3 -I -B test_s199_inbound.py
  python3 -I -O -B test_s199_inbound.py
  python3 -I -B -W error test_s199_inbound.py
"""
from __future__ import annotations

import ast
import json
import os
import re
import sys
from pathlib import Path

os.environ.setdefault("CUDA_VISIBLE_DEVICES", "")
sys.dont_write_bytecode = True

import torch
import torch.nn.functional as F
from torch import nn

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from sililoop_inbound_proto import (  # noqa: E402
    RICCATI_RHO_MAX,
    PassRemCrossPassMixer,
    PassRemWorkspaceEntry,
    PreFoldedHotSwapLinear,
    apply_dgs_riccati_bound,
    one_sided_stop_token_kl_guard,
    orthonormalize_dgs_f64,
    require_cond,
    run_inbound_loop_proto,
)


def _test_workspace_entry_and_riccati() -> dict[str, object]:
    torch.manual_seed(19901)
    dim = 64
    n_layers = 3
    g = torch.Generator().manual_seed(19902)
    anchor = torch.randn(2, 5, dim, generator=g)

    layer_weights = [torch.randn(dim, dim, generator=g) * 0.12 for _ in range(n_layers)]
    core_fns = [
        lambda x, w=w: x + 0.1 * torch.tanh(x @ w)
        for w in layer_weights
    ]

    we = PassRemWorkspaceEntry(hidden_size=dim, entry_rank=16, max_extra_passes=7, t_max_trained=4)
    mixers = [PassRemCrossPassMixer(hidden_size=dim, mixer_rank=16, max_extra_passes=7, t_max_trained=4) for _ in range(n_layers)]
    q_keep = orthonormalize_dgs_f64(torch.randn(4, dim, generator=g))

    # 1. Step-0 zero-init preserves T=1 == T=3 bit-exactly
    out_t1, st_t1 = run_inbound_loop_proto(anchor, core_fns, we, mixers, num_passes=1, q_keep=q_keep)
    out_t3_init, st_t3_init = run_inbound_loop_proto(anchor, core_fns, we, mixers, num_passes=3, q_keep=q_keep)
    require_cond(st_t1.passes_run == 1 and st_t3_init.passes_run == 3, "Pass counts mismatch")
    require_cond(float(torch.max(torch.abs(out_t1 - out_t3_init)).item()) == 0.0,
                 "Zero-init WorkspaceEntry did not preserve T=1 == T=3 bit-exactness")

    # 2. Activate (p_idx, rem_idx) & continuous tau gates; verify commit (rem_idx=0) != scratchpad (rem_idx>0)
    with torch.no_grad():
        we.g_state_base.fill_(0.25)
        we.g_state_rem[0].fill_(0.40)   # commit pass signature (rem_idx=0)
        we.g_state_rem[1].fill_(-0.20)  # scratchpad pass signature (rem_idx=1)
        we.g_state_tau.fill_(0.15)
        mixers[0].gamma.fill_(0.10)
        mixers[0].gamma_rem[0].fill_(0.20)

    s_prev = torch.randn(2, 5, dim, generator=g)
    x_scratch = we(anchor, s_prev, p_idx=0, rem_idx=1, total_passes=3)
    x_commit = we(anchor, s_prev, p_idx=0, rem_idx=0, total_passes=3)
    diff_commit_vs_scratch = float(torch.max(torch.abs(x_commit - x_scratch)).item())
    require_cond(diff_commit_vs_scratch > 1e-3, "Commit rem_idx=0 did not differentiate from scratchpad rem_idx=1")

    # 3. Verify tau convention on T=2 (commit aligned -> 1.0) and T > t_max_trained=4 (extrapolates > 1.0)
    tau_t2 = we.compute_tau(p_idx=0, total_passes=2)
    tau_t4_end = we.compute_tau(p_idx=2, total_passes=4)
    tau_t5_ext = we.compute_tau(p_idx=3, total_passes=5)
    require_cond(abs(tau_t2 - 1.0) < 1e-9, f"Expected tau=1.0 for T=2 commit pass, got {tau_t2}")
    require_cond(abs(tau_t4_end - 1.0) < 1e-9, f"Expected tau=1.0 at T_train=4 end, got {tau_t4_end}")
    require_cond(tau_t5_ext > 1.0 and abs(tau_t5_ext - 1.5) < 1e-9,
                 f"Expected tau=1.5 > 1.0 extrapolation at T=5, got {tau_t5_ext}")

    # 4. Extrapolation to T=5 > t_max_trained=4 clamps slots cleanly and satisfies Double-GS QR + Riccati
    out_t5, st_t5 = run_inbound_loop_proto(anchor, core_fns, we, mixers, num_passes=5, q_keep=q_keep, rho_guard=0.58)
    require_cond(bool(torch.isfinite(out_t5).all().item()), "T=5 output non-finite")
    require_cond(st_t5.max_rho_hat < RICCATI_RHO_MAX, f"Riccati rho_hat={st_t5.max_rho_hat} >= {RICCATI_RHO_MAX}")
    require_cond(st_t5.max_subspace_leak <= 1e-7, f"Keep-subspace leak {st_t5.max_subspace_leak} > 1e-7")

    # 5. Zero-norm prev_delta must contract non-zero step to 0.0 (never bypass)
    h_prev_z = torch.zeros(1, 2, 8)
    h_cand_z = torch.full((1, 2, 8), 3.0)
    h_out_z, st_z = apply_dgs_riccati_bound(h_prev_z, h_cand_z, torch.zeros_like(h_prev_z), rho_guard=0.58)
    require_cond(
        torch.equal(h_out_z, h_prev_z) and st_z["rho_hat"] == 0.0 and st_z["damped"] is True,
        f"Zero-norm prev_delta bypassed Riccati damping: {st_z}, max={float(h_out_z.abs().max().item())}",
    )
    return {
        "zero_init_t1_t3_diff": 0.0,
        "commit_vs_scratch_diff": round(diff_commit_vs_scratch, 5),
        "tau_t2": tau_t2,
        "tau_t5_ext": tau_t5_ext,
        "t5_max_rho_hat": round(st_t5.max_rho_hat, 6),
        "t5_max_leak": st_t5.max_subspace_leak,
        "zero_prev_delta_damped": True,
    }


def _test_prefolded_hot_swap_linear() -> dict[str, object]:
    g = torch.Generator().manual_seed(19903)
    base = nn.Linear(16, 32, bias=False)
    with torch.no_grad():
        base.weight.copy_(torch.randn(32, 16, generator=g) * 0.1)

    # R3-M2 parity: PreFoldedHotSwapLinear.__init__ rejects silent width-1 broadcast & out-of-bounds slices
    for bad_init in (
        [(0, 32, torch.ones(16, 4), torch.ones(4, 1))],
        [(0, 16, torch.ones(15, 4), torch.ones(4, 16))],
        [(0, 48, torch.ones(16, 4), torch.ones(4, 48))],
    ):
        init_failed = False
        try:
            PreFoldedHotSwapLinear(base, bad_init)
        except ValueError:
            init_failed = True
        require_cond(init_failed, f"R3-M2 failed: PreFoldedHotSwapLinear.__init__ accepted {bad_init!r}")

    a0 = torch.randn(16, 4, generator=g) * 0.2
    b0 = torch.randn(4, 16, generator=g) * 0.2
    a1 = torch.randn(16, 4, generator=g) * 0.2
    b1 = torch.randn(4, 16, generator=g) * 0.2
    mod = PreFoldedHotSwapLinear(base, [(0, 16, a0, b0), (16, 32, a1, b1)])
    ptr_a0 = mod.a_t_0.data_ptr()
    ptr_b1 = mod.b_t_1.data_ptr()

    x = torch.randn(2, 16, generator=g)
    y_dense = mod(x)

    # Hot-swap to sparse subset (only slot [0, 16)) -> slot [16, 32) zeroed & data_ptr preserved!
    a0_new = torch.randn(16, 4, generator=g) * 0.3
    b0_new = torch.randn(4, 16, generator=g) * 0.3
    mod.update_slices_([(0, 16, a0_new, b0_new)])
    require_cond(mod.a_t_0.data_ptr() == ptr_a0 and mod.b_t_1.data_ptr() == ptr_b1, "data_ptr changed on hot-swap")
    require_cond(float(torch.max(torch.abs(mod.b_t_1)).item()) == 0.0, "Stale slice [16, 32) was not zeroed")

    y_sparse = mod(x)
    y_base = base(x)
    require_cond(float(torch.max(torch.abs(y_sparse[:, 16:] - y_base[:, 16:])).item()) < 1e-6,
                 "Zeroed second slice still affected output")
    require_cond(float(torch.max(torch.abs(y_dense[:, 16:] - y_base[:, 16:])).item()) > 1e-3,
                 "Non-vacuous check failed on dense slice")

    # Failed hot-swap (bad range or bad shape) must be strictly atomic: live weights & outputs stay bit-exact!
    a0_live = mod.a_t_0.clone()
    b0_live = mod.b_t_0.clone()
    for bad_slices in (
        [(0, 16, a0_new, b0_new), (64, 80, a0_new, b0_new)],
        [(0, 16, torch.zeros(16, 2), torch.zeros(2, 16))],
    ):
        failed = False
        try:
            mod.update_slices_(bad_slices)
        except ValueError:
            failed = True
        require_cond(failed, "Expected ValueError on invalid update_slices_")
    require_cond(torch.equal(mod.a_t_0, a0_live) and torch.equal(mod.b_t_0, b0_live),
                 "Non-atomic update_slices_ mutated live buffers on failure!")
    require_cond(float(torch.max(torch.abs(mod(x) - y_sparse)).item()) == 0.0,
                 "Non-atomic update_slices_ altered forward output on failure!")
    return {"data_ptr_preserved": True, "stale_slice_zeroed": True, "atomic_fail_preserved": True}


def _test_stop_token_kl_guard() -> dict[str, object]:
    g = torch.Generator().manual_seed(19904)
    stop_id = 7
    vocab = 32
    ref_logits = torch.randn(2, 6, vocab, generator=g)
    ref_lp = F.log_softmax(ref_logits, dim=-1)

    # 1. Exact identity -> KL == 0 and stop_penalty == 0
    s_same = ref_logits.clone().detach().requires_grad_(True)
    loss_same, info_same = one_sided_stop_token_kl_guard(s_same, ref_logits, stop_token_id=stop_id, top_k=vocab, lam_stop=0.50)
    require_cond(abs(info_same["kl_loss"]) < 1e-5 and info_same["stop_penalty"] == 0.0,
                 f"Expected zero loss on identical logits, got {info_same}")

    # 2. One-sided property: lowering logit(</think>) below ref yields 0.0 stop_penalty
    s_below = ref_logits.clone()
    s_below[..., stop_id] -= 2.0
    s_below.requires_grad_(True)
    _, info_below = one_sided_stop_token_kl_guard(s_below, ref_logits, stop_token_id=stop_id, top_k=16, lam_stop=0.50)
    require_cond(info_below["stop_penalty"] == 0.0 and info_below["active_frac"] == 0.0,
                 f"Stop guard fired when student stop logprob <= ref: {info_below}")

    # 3. Premature </think> inflation triggers positive penalty and downward gradient on logit(</think>)
    s_above = ref_logits.clone()
    s_above[..., stop_id] += 2.5
    s_above.requires_grad_(True)
    loss_above, info_above = one_sided_stop_token_kl_guard(s_above, ref_logits, stop_token_id=stop_id, top_k=16, lam_stop=0.50)
    loss_above.backward()
    grad_stop = s_above.grad[..., stop_id]
    require_cond(info_above["stop_penalty"] > 0.0 and info_above["active_frac"] == 1.0,
                 f"Stop guard did not fire on inflated </think>: {info_above}")
    # Positive gradient dL/d(logit_stop) > 0 means gradient descent lowers logit(</think>)
    require_cond(bool((grad_stop > 0.0).all().item()), "Expected positive dL/d(logit_stop) to push </think> down")
    require_cond(bool(torch.isfinite(ref_lp).all().item()), "Non-finite ref logprob")

    # 4. Exact grouped (top_k + tail) KL parity when q_tail > p_tail (no artificial kl_tail >= 0 bias)
    s_tail_heavy = ref_logits.clone()
    r_lp_full = F.log_softmax(ref_logits, dim=-1)
    _, top_idx = torch.topk(r_lp_full, k=8, dim=-1)
    s_tail_heavy.scatter_add_(-1, top_idx, torch.full_like(top_idx, -3.0, dtype=s_tail_heavy.dtype))
    _, info_tail = one_sided_stop_token_kl_guard(s_tail_heavy, ref_logits, stop_token_id=stop_id, top_k=8, lam_stop=0.0)
    p_top = torch.gather(torch.exp(r_lp_full), -1, top_idx)
    q_lp_full = F.log_softmax(s_tail_heavy, dim=-1)
    q_top = torch.gather(torch.exp(q_lp_full), -1, top_idx)
    p_tail = (1.0 - p_top.sum(dim=-1)).clamp_min(1e-7)
    q_tail = (1.0 - q_top.sum(dim=-1)).clamp_min(1e-7)
    exact_grouped_kl = float(
        (
            torch.sum(p_top * (torch.log(p_top) - torch.log(q_top)), dim=-1)
            + p_tail * (torch.log(p_tail) - torch.log(q_tail))
        ).mean().item()
    )
    require_cond(abs(info_tail["kl_loss"] - exact_grouped_kl) < 1e-5,
                 f"Tail KL bias detected: got {info_tail['kl_loss']}, exact={exact_grouped_kl}")
    return {
        "same_kl": round(info_same["kl_loss"], 7),
        "below_stop_penalty": info_below["stop_penalty"],
        "above_stop_penalty": round(info_above["stop_penalty"], 4),
        "exact_grouped_kl": round(exact_grouped_kl, 6),
        "lam_stop": 0.50,
    }


def _test_hygiene() -> dict[str, int]:
    slash = chr(47)
    rx_home = re.compile(slash + "ho" + "me" + slash + r"[A-Za-z0-9._-]+")
    checked = 0
    for name in ("sililoop_inbound_proto.py", "test_s199_inbound.py"):
        p = ROOT / name
        raw = p.read_bytes()
        require_cond(b"\r" not in raw, f"CRLF in {name}")
        txt = raw.decode("utf-8", "strict")
        require_cond(rx_home.search(txt) is None, f"Home path leak in {name}")
        tree = ast.parse(txt, filename=name)
        for node in ast.walk(tree):
            require_cond(not isinstance(node, ast.Assert), f"Bare assert in {name}:{getattr(node, 'lineno', 0)}")
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                if isinstance(node.func.value, ast.Name) and node.func.value.id == "random":
                    require_cond(node.func.attr == "Random", f"Unseeded random.{node.func.attr} in {name}")
        checked += 1
    return {"files_checked": checked, "bare_asserts": 0, "home_leaks": 0}


def test_s199_inbound_suite() -> None:
    _test_workspace_entry_and_riccati()
    _test_prefolded_hot_swap_linear()
    _test_stop_token_kl_guard()
    _test_hygiene()


def main() -> None:
    report = {
        "workspace_and_riccati": _test_workspace_entry_and_riccati(),
        "prefolded_hot_swap": _test_prefolded_hot_swap_linear(),
        "stop_token_kl_guard": _test_stop_token_kl_guard(),
        "hygiene": _test_hygiene(),
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
