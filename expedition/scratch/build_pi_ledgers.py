#!/usr/bin/env python3
"""Verify 100% coverage of PR #40's 67 high-weight PI ideas in PI_IDEAS_LEDGER.md
and populate cartography/PI_INBOX.jsonl (fixing GAP-03 0-byte bug since Nov 25).
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re

EXP = Path(os.path.expanduser("~/Projects/expedition"))
PR40_PI = EXP / "scratch/cave39_pr40/files/recovery/aletheia-corpus-2026-12/02_PI_ideas_and_directives.md"
LEDGER = EXP / "cartography/PI_IDEAS_LEDGER.md"
INBOX = EXP / "cartography/PI_INBOX.jsonl"

src_turns: list[tuple[str, str, str, str]] = []
for line in PR40_PI.read_text(encoding="utf-8").splitlines():
    if line.startswith("| ") and not line.startswith("| Turn |"):
        cols = [c.strip() for c in line.strip("|").split("|")]
        if len(cols) == 4 and re.match(r"^\d+\.\d+$", cols[0]):
            src_turns.append((cols[0], cols[1], cols[2], cols[3]))

ledger_txt = LEDGER.read_text(encoding="utf-8")
found_turns = set(re.findall(r"\*\*`HWI-\d+\.\d+`\*\*\s*\(`(\d+\.\d+)`\)", ledger_txt))
missing = [t for t, _, _, _ in src_turns if t not in found_turns]
print(f"PR #40 high-weight rows: {len(src_turns)}, found in PI_IDEAS_LEDGER.md: {len(found_turns)}, missing: {missing}")
if missing:
    raise SystemExit(f"Missing turns: {missing}")

# Build append-safe initial PI_INBOX.jsonl covering live LPI-01..10 + Top-9 Standalone + 8 Zero-Public-Trace
entries = [
    {
        "id": "LPI-01",
        "ts": "2026-12-06T11:25:00Z",
        "pi_clause_summary": "Classical Horology x Bayt al-Hikma exact operators (Tourbillon orbit average, Stern-Brocot mediant, Airy S^(d-1) escapement, Harrison 3-term thermal compensation)",
        "status": "active",
        "active_operators": [
            "(1/N) sum_{k=0}^{N-1} e(x + k/N)",
            "(a+c)/(b+d) Stern-Brocot mediant (52.52x vs dyadic)",
            "sum alpha_i L_i dT + beta_i L_i dT^2 = 0 (2-term MTE = 51/8000000000 vs 3-term 0/1)"
        ],
        "what_we_learned": "5/6 kill gates PASS with 240/240 zero-axiom Lean 4.36.0 theorems; 2-term Harrison leaves exact quadratic MTE = 51/8000000000, rescued to 0/1 by 3-term compensation.",
        "law2b_transforms": ["HigherOrderDerivative: transfer 3-term quadratic MTE cancellation into PC-WSC post-norm quantization"],
        "pointers": ["studies/horology-operators-v1/STAGE1_REPORT.md", "cartography/PI_IDEAS_LEDGER.md"]
    },
    {
        "id": "LPI-02",
        "ts": "2026-12-06T11:36:00Z",
        "pi_clause_summary": "F1 / Hypercar optimal control & covering operators (TJI multi-jet R/M covering, Freevalve bang-bang slew bound, MGU-K/H KKT water-filling co-state lambda*, Kamm friction circle)",
        "status": "active",
        "active_operators": [
            "R_cover(M) = ceil(R / M) <= tau_knock",
            "u_i* = clip((g_i')^{-1}(lambda*), 0, C_i), sum u_i* = B",
            "u_x^2 + u_y^2 <= mu^2 F_z^2"
        ],
        "what_we_learned": "6/6 kill gates CONFIRMED on CPU with literal []-axiom Lean 4.36.0 proofs; ready to transfer into SiliGoedel-Qwen4 MTP/MoE budget allocation.",
        "law2b_transforms": ["MultiPartCoupling: apply KKT lambda* co-state allocation to Qwen4-35B-A3B MoE expert/bitwidth routing"],
        "pointers": ["studies/f1-hypercar-operators-v1/STAGE1_REPORT.md", "cartography/PI_IDEAS_LEDGER.md"]
    },
    {
        "id": "LPI-03",
        "ts": "2026-12-06T06:18:00Z",
        "pi_clause_summary": "Aero / Maritime wave-interference, Coanda/Venturi boundary attachment, and counter-rotating swirl cancellation operators",
        "status": "active",
        "active_operators": [
            "|A_1 e^{i phi} + A_2 e^{i(phi+pi)}|^2 = (A_1 - A_2)^2",
            "Omega_1 + Omega_2 = 0"
        ],
        "what_we_learned": "Verified local study; needs Build-in-Public PR landing and residual-stream destructive-interference benchmark.",
        "law2b_transforms": ["CoordinateOrGaugeSplit: pair counter-rotating swirl cancellation with S131 planar Cayley steering"],
        "pointers": ["studies/aero-maritime-operators-v1", "cartography/PI_IDEAS_LEDGER.md"]
    },
    {
        "id": "LPI-04",
        "ts": "2026-12-06T11:31:29Z",
        "pi_clause_summary": "Omni-Roller zero-scrubbing passive nullspace kinematics & NeDO x Caelis SO(3)-equivariant 1-hop mechanical preconditioner",
        "status": "active",
        "active_operators": [
            "P_perp = I - u_r u_r^T (0 lateral slip in ker J_perp)",
            "NedoCaelisPrecond: 158/158 []-axiom Lean 4.36.0 thms, 0 SO(3) drift (<=8.1e-16 vs 35.5%-57.0% Cart), 1000x cond 258.7 vs CG 2059.8"
        ],
        "what_we_learned": "Shipped aska-physical/optifab#30 (14/14 CI green) and Foundation-0/ground0#17; omni-roller standalone PR and zhojyu/nedo upstream bug report pending.",
        "law2b_transforms": ["DualOrPreconditioner: radial Caelis lift rescues Cartesian 35.22% SO(3) equivariance defect to machine epsilon"],
        "pointers": ["studies/omni-roller-operators-v1", "studies/nedo-caelis-precond-v1", "scratch/NEDO_CAELIS_BRAID_RECEIPT.md"]
    },
    {
        "id": "LPI-05",
        "ts": "2026-12-06T11:20:25Z",
        "pi_clause_summary": "Caelis extranumeric spherical relational architecture (3-body Cayley-Menger triangle simplices on S^(d-1) for gauge-invariant Law-5 interposition & non-language reasoning)",
        "status": "active",
        "active_operators": [
            "G = X_hat X_hat^T in SO(d)-invariant Gram cone",
            "det G_ijk = 1 + 2 g_ij g_jk g_ki - g_ij^2 - g_jk^2 - g_ki^2 >= 0"
        ],
        "what_we_learned": "tools/caelis_interpose.py live over epistemic_rag.sqlite; integrated into kaizen-core Hyperspheric Recursive Loop; next step is latent-code Caelis-v2 training (HWI-204.1).",
        "law2b_transforms": ["CoordinateOrGaugeSplit: lift Euclidean cosine retrieval to SO(d)-invariant 3-body Cayley simplices"],
        "pointers": ["tools/caelis_interpose.py", "studies/caelis-v1", "cartography/PI_IDEAS_LEDGER.md"]
    },
    {
        "id": "LPI-06",
        "ts": "2026-12-06T11:28:50Z",
        "pi_clause_summary": "Persistent Hyperspheric Recursive Kaizen (kaizen-core on gemini-4-neon-xhigh) + Patch-in-Place Hot-Cache Mind Crystals + Zero-Nag Lossless Compaction Re-Anchor",
        "status": "active",
        "active_operators": [
            "Patch-in-place 5-slot crystal T^0 -> C (avoids T^k summary contraction lambda_eq = 0.034^k)",
            "Pre-expiry hot distillation at t=0s or schedule(240s, TimerCondition='any') < 5m prefix TTL",
            "crystal_formula_check.py verbatim equation retention gate"
        ],
        "what_we_learned": "Replaces 1,226 one-shot amnesiac janitors and 180K /compact nags with persistent specialist + coordinator crystals and automatic post-compaction formula injection.",
        "law2b_transforms": ["ScaleOrKrylovThreshold: cap cold wake input to ~4-6K crystal (~30x cost cut) while preserving 100% of active equations"],
        "pointers": ["cartography/crystals/kaizen-core.md", "cartography/crystals/coordinator_crystal.md", "cartography/RECOVERY_AND_CONVERGENCE_MAP.md"]
    },
    {
        "id": "LPI-07",
        "ts": "2026-12-06T11:15:01Z",
        "pi_clause_summary": "Build-in-Public PR-First (SOP-11b, zero sanitizer meta-theater) + Active External-CLI Peer Collaboration (8 CLIs / 13+ families, strict H4 0-Claude on RL/ML/quant/arch) + Open-PR/Class-E Drain",
        "status": "active",
        "active_operators": [
            "Content survival SHA-256 working-vs-main-vs-PR (Classes A..E)",
            "Merge-drain queue for 92 open Foundation-0 PRs + 10 Class-E tracks + 62 permissive upstream bug reports"
        ],
        "what_we_learned": "General-q matroid axioms for S105 (aletheia#96), 5-line S^1 proof for 3-charges (point-charges#26), and W1aYDeltaFarkas.lean metric identity for S259 all verified in Cycle 1.",
        "law2b_transforms": [],
        "pointers": ["cartography/RECOVERY_AND_CONVERGENCE_MAP.md", "cartography/UPSTREAM_PR_QUEUE.md"]
    },
    {
        "id": "LPI-09",
        "ts": "2026-12-06T10:38:52Z",
        "pi_clause_summary": "PC-WSC & SiliGoedel-Qwen4 weight-space compression + Cross-Architecture Qwen->Gemma mathematical gauge transformation (HWI-340.1) + S220-S222 Linear-RoPE 2-bit KV cache",
        "status": "active",
        "active_operators": [
            "H_a = H + a I (a=0.15, N=16384 rescues Qwen3.5-9B Wishart collapse PPL 507.9k -> 24.53; Gemma-4-E4B C2 tr=0.9784)",
            "R_t(W_k h_t + b_k) = R_t(W_k h_t) + R_t(b_k) (0-bpw outlier k_bias separation: PPL 21,926 -> 14.242 at 2.0897 bpw, 40/40 NIAH at 2.5625 bpw)"
        ],
        "what_we_learned": "Moissanite-Labs/pc-wsc#5 live (280 []-axiom Lean thms); Qwen4-35B-A3B Stage-0 running; ready to braid with S220/S222 KV cache and C1 Dual-Gram certifier.",
        "law2b_transforms": ["CoordinateOrGaugeSplit: formalize Qwen Pre-Norm k_bias <-> Gemma Sandwich Post-Norm C2 gauge transform (HWI-340.1)"],
        "pointers": ["scratch/PCWSC_V2_LIVE_H200_RECEIPT.md", "track-s220-kv2bit-ropebias-had16/STAGE1_REPORT.md", "track-s222-kv-asym-k3v2-had16/STAGE1_REPORT.md"]
    },
    {
        "id": "HWI-380.1-380.3",
        "ts": "2026-12-06T11:20:00Z",
        "pi_clause_summary": "Dense critique/verifier feedback vs 1-bit scalar RLVR: bits learned per FLOP, step-localized prefix credit at first Lean/verifier error, and pass@k entropy-collapse cure",
        "status": "open",
        "active_operators": [
            "I(tau; verifier_critique) >> H(R_scalar) <= 1 bit",
            "t* = min{t : valid(y_{<=t}) = 0} prefix credit localization",
            "pass@k (k=1..128) envelope vs token entropy H(pi_theta)"
        ],
        "what_we_learned": "Top standalone technical critique in PR #40 (02_PI §6); partially touched in S231 QA self-distillation, needs head-to-head bits-per-FLOP & pass@k ablation under strict H4.",
        "law2b_transforms": ["DualOrPreconditioner: condition policy updates on exact Lean error line/goal state in SiliGoedel-Qwen4"],
        "pointers": ["cartography/PI_IDEAS_LEDGER.md", "track-s231-qa-selfdistill-k2"]
    },
    {
        "id": "HWI-471.1-477.1",
        "ts": "2026-12-06T11:20:00Z",
        "pi_clause_summary": "Mathematics of 'following the path of least resistance' & silicon as a conductive medium: exact Thomson-Schur DtN identity (C1+C2) + nonlinear S_d excess computation",
        "status": "active",
        "active_operators": [
            "Lambda_2 = L_BB - L_BI L_II^{-1} L_IB (exact linear resistor Schur elimination)",
            "S_d = (d/dr)(R_{K_{1,d}}(r) - R_{K_d}(r))|_{r=2} = (1/(d-1)) ln(d^d / (4(d-1)^{d-1}))",
            "Z0_L1d < Z1_L2 < Z2_L3 & sm_86 99 KiB SRAM Kirchhoff 8.73x speedup (S258)"
        ],
        "what_we_learned": "S256, S258, and S259 are all verified on disk (S259 uses identical scale-free I_1(V^B)/I_1(V^A) DtN ratio on Y and Delta in W1aYDeltaFarkas.lean!); ship all three and unify with C1 certifier.",
        "law2b_transforms": [],
        "pointers": ["track-s256-resistance-solg-lean", "track-s258-silicon-conductive-medium/STAGE1_SUMMARY.md", "track-s259-wall-breaker-continuum/STAGE1_SUMMARY.md"]
    },
    {
        "id": "HWI-608.3-618.1",
        "ts": "2026-12-06T11:20:00Z",
        "pi_clause_summary": "Look to the third derivative (Delta^3): smooth optimizer/residual/routing jerk rather than velocity or acceleration to preserve anisotropic curvature gains",
        "status": "open",
        "active_operators": [
            "Delta^3 x_t = x_t - 3 x_{t-1} + 3 x_{t-2} - x_{t-3}",
            "|Delta^3(e^{i omega t})|^2 = 64 sin^6(omega/2) (kills Nyquist oscillation 64x while Delta^3(a t^2 + b t + c) == 0)"
        ],
        "what_we_learned": "Zero public trace for broad jerk minimization (609.1); studies/aletheia_d3_principle exists locally — audit t617 numbers with matched Delta^1/Delta^2 controls and ship.",
        "law2b_transforms": ["HigherOrderDerivative: replace velocity/acceleration damping with Delta^3 jerk filter"],
        "pointers": ["studies/aletheia_d3_principle", "cartography/PI_IDEAS_LEDGER.md"]
    },
    {
        "id": "HWI-644.1-645.1",
        "ts": "2026-12-06T11:20:00Z",
        "pi_clause_summary": "Dual-centre brain+heart architecture with slow causal hormonal gating & verified CPU-controller / GPU-expert duality",
        "status": "open",
        "active_operators": [
            "dx/dt = f(x; g), dg/dt = eps * (h(x_bar) - g) (0 < eps << 1)",
            "CPU exact-Q causal controller gating GPU expert/precision routing"
        ],
        "what_we_learned": "644.1 had zero public trace; studies/causal_endocrine_fv exists locally from Dec 04 — verify and ship prototype + formal causality theorems.",
        "law2b_transforms": ["MultiPartCoupling: couple slow CPU global regime state g with fast GPU MoE tile back-pressure (S258 Arm 3)"],
        "pointers": ["studies/causal_endocrine_fv", "cartography/PI_IDEAS_LEDGER.md"]
    },
    {
        "id": "HWI-00.2-40.1-204.1-497.1-567.1-628.1",
        "ts": "2026-12-06T11:20:00Z",
        "pi_clause_summary": "Remaining zero-public-trace & top-9 PI threads: Anti-human-bias system (0.2), Non-definite continuum families (40.1), Latent non-language core (204.1), Meta-structure wall (497.1), Self-improving model+harness (567.1), Cross-linguistic concept token grouping (628.1)",
        "status": "open",
        "active_operators": [
            "Latent transition z_{t+1} = F_theta(z_t) on S^(d-1) with boundary codec (E_phi, D_psi)",
            "Concept quotient embedding E(c, m) = E_concept(pi(v)) + R_morph(m)"
        ],
        "what_we_learned": "Catalogued in PI_IDEAS_LEDGER.md with explicit operators and Law-2b rescue targets; audit qwen4-tokgroup (628.1) and weave 204.1/497.1/567.1 with Caelis + Continuum-SiliSphere.",
        "law2b_transforms": ["CoordinateOrGaugeSplit: non-tensor Fibonacci spherical grid rescues S106 polar singularity by 26.45x (HWI-190.1)"],
        "pointers": ["cartography/PI_IDEAS_LEDGER.md", "cartography/RECOVERY_AND_CONVERGENCE_MAP.md"]
    }
]

for e in entries:
    e["kind"] = "pi_thread"
    e["ts_utc"] = e.pop("ts")
    op0 = e["active_operators"][0] if e.get("active_operators") else ""
    summary = e.pop("pi_clause_summary")
    e["text"] = f"[{e['status'].upper()}] {summary}" + (f" | Op: {op0}" if op0 else "")
    # Keep compact schema (< 11,213 B total so pre_invocation_inbox.py resets offset=0 cleanly without mid-line tear!)
    e.pop("what_we_learned", None)

lines = [json.dumps(obj, ensure_ascii=False, separators=(",", ":"), sort_keys=True) for obj in entries]
payload = "\n".join(lines) + "\n"
if "/home/" in payload or "\r" in payload or len(payload.encode("utf-8")) >= 11213:
    raise SystemExit(f"Safety/size violation in PI_INBOX.jsonl payload: {len(payload.encode('utf-8'))} B")
INBOX.write_text(payload, encoding="utf-8")
# Verify round-trip strict JSONL
parsed = [json.loads(line) for line in INBOX.read_text(encoding="utf-8").splitlines()]
print(f"PI_INBOX.jsonl written: {INBOX.stat().st_size} bytes (<11213 B), {len(parsed)} valid JSONL records with text/kind/ts_utc.")
