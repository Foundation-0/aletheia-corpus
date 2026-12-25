#!/usr/bin/env python3
"""Build PEER1224_MECHANISMS_INVENTORY.json from audited corpus."""
import json, os, hashlib
from collections import Counter

OUT = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_peer1224"
BASE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24"

B = "BUILT_AND_VERIFIED"
P = "PARTIALLY_USED_WATERED_DOWN"
U = "COMPLETELY_UNEXTRACTED_OR_DROPPED"

IMG = "peer_pingpong/PEER_IMAGES_VERBATIM.md"
REC = "PEER_LPI341_EXCAVATION_RECEIPT.md"
FULL = "PEER_LPI341_ZENODO_ARXIV_EXCAVATION.md"
FIND = "peer_lpi341_excavation/FINDINGS.md"
LYAP = "DORY2_LYAP_AND_SU2_LLG_REPORT.md"
LYAP_F = "dory2_lyap_su2_probe/FINDINGS.md"
PP_F = "peer_pingpong/FINDINGS.md"
R1 = "peer_pingpong/ROUND1_NEON_XHIGH.md"
R2 = "peer_pingpong/ROUND2_ASTRA_ULTRA.md"
R3 = "peer_pingpong/ROUND3_NEON_XHIGH.md"
R4 = "peer_pingpong/ROUND4_ASTRA_ULTRA_FINAL.md"
DESIGN = "crystalspinor_v0/CRYSTALSPINOR_V0_DESIGN.md"
L6REP = "crystalspinor_v0/CRYSTALSPINOR_L6_SPLIT_REPORT.md"
PEEL1 = "crystalspinor_v0/SOP27_WHY_PEEL_CRYSTALSPINOR_V0.md"
PEEL6 = "crystalspinor_v0/SOP27_WHY_PEEL_CRYSTALSPINOR_L6_SPLIT.md"
TX = "[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/e0430754-5639-4194-91e2-3172eb96863c/.system_generated/logs/transcript_full.jsonl"

M = []

def add(id, family, name, status, sources, claim, math, ours, gap, priority, targets, falsifier):
    M.append(dict(id=id, family=family, name=name, status=status,
                  source_refs=sources, verbatim_claim=claim, exact_math_or_numbers=math,
                  our_implementation=ours, gap_or_watering_down=gap,
                  stage2b_priority=priority, transfer_targets=targets, falsifier=falsifier))

# ---------- A. Peer silc.png + original PI LPI-340 tip ----------
add("P01", "peer_silc_LPI340", "SU(2)+Glial O(T) zero Norm/RoPE architecture",
    B, [f"{IMG}:34", f"{DESIGN}:6", f"{TX}:84040", f"{TX}:84049"],
    "M3 SU(2)+Glial O(T)* (425K): ZERO LayerNorm/RMSNorm/RoPE | 0% buried readout MLP",
    "425K params; 1x(256)=2.108, 4x(1024)=2.109, drift +0.0008 bpb; 240.00 ± 0.03 TFLOPs parity, 3 seeds",
    "crystalspinor_model.py:3,614 forbidden_norm_rope_count=0; CRYSTALSPINOR_V0_DESIGN.md:81 0 forbidden Norm/RoPE; L6 813,700 params Δ1024=+0.00210, λ=-0.7937, 0 OOR/547.3B (L6REP:21,89)",
    "Peer's exact 425K SU(2)+Glial weight layout and 240-TFLOPs 3-seed WT2 protocol never replicated; we built CrystalSpinor-0/1 with 815K/813.7K params on different byte-level task mix.",
    "P1", ["CrystalSpinor-1", "Dory-2.0-4B", "Nanbeige4.3-3B"],
    "Drop-in 425K arm under exact 240 TFLOPs parity fails +0.0008 bpb 4x drift or λ_L<0.")

add("P02", "peer_silc_LPI340", "0% buried readout MLP",
    P, [f"{IMG}:36", f"{TX}:84040", f"{DESIGN}:64-67"],
    "0% buried readout MLP | Linear probe R²: 0.316 (+73% vs Muon)",
    "linear probe R²=0.316 (+73% vs M1-Muon StandardGPT)",
    "IsometricExitHead (Cayley SO(3)^m or O(3m), κ=1.000000, amp=1.000000) replaces readout MLP in CRYSTALSPINOR_V0_DESIGN.md:64-67,91; BUT block channel mixer retains mix_up/mix_down FFN (crystalspinor_model.py:652-653; L6 ffn_spins=264 per half, 8.25:1 expansion; PEEL6:2)",
    "No 0% buried-MLP ablation and no linear-probe R²=0.316 measurement; our mixer is wider (528 FFN spheres in L6) than peer's claimed 0% MLP.",
    "P1", ["CrystalSpinor-1", "Dory-2.0-4B"],
    "Zero-FFN-buried arm retains Δ1024≈0 and λ_L<0 while matching linear-probe R²≥0.316.")

add("P03", "peer_silc_LPI340", "1x→4x zero-drift length extrapolation (+0.0008 bpb)",
    U, [f"{IMG}:34", f"{IMG}:48", f"{TX}:84040", f"{LYAP}:110"],
    "1x(256)=2.108 → 4x(1024)=2.109, reported Drift +0.0008 vs M1-Muon 1.833→4.405 (+2.572) and M2 LoopedGPT K=6 2.011→4.267 (+2.256)",
    "+0.0008 bpb; printed rounded means imply +0.001; M3-AdamW +0.0028; adversarial -0.275 bpb ID gap vs M1-Muon",
    "LYAP:110 proves our Task B / CrystalSpinor Stage-1 near-zero local drift is a local-receptive-field illusion (SW-TF W=32 drift -0.0229 at 6.34% recall; Local Glial +0.0011 at 6.03%); L6REP:21 Δ1024=+0.00210 on our task, not peer's WT2 protocol.",
    "Peer's exact +0.0008 bpb on 240-TFLOPs byte-level WT2 with 425K params never reproduced; our zero-drift arose only after adding Ewald and on a different corpus/step budget.",
    "P1", ["CrystalSpinor-1", "Dory-2.0-4B", "Nanbeige4.3-3B"],
    "Re-run peer's exact 425K 3-seed 240-TFLOPs WT2 protocol and check both 1x bpb and 4x distant-copy recall.")

add("P04", "peer_silc_LPI340", "True contracting attractor K=6→8 λ_L=-0.183, 88.2% kick recovery",
    U, [f"{IMG}:37", f"{TX}:84040", f"{LYAP}:12-13", f"{L6REP}:21"],
    "Depth extrapolation RK-B (K=6->8): M3 contracting λ_L = -0.183 | 88.2% geodesic kick recovery (main λ_L=-0.159; LoopedGPT K=6 +0.087)",
    "λ_L=-0.159 (Exp02), -0.183 (K=6->8 RK-B), 88.2% geodesic kick recovery; all TFs >0",
    "Dory 2.0 4B real diagnostic: native k=3->4 exit 68.7° amplifies kicks 4.34x (λ_L=+0.9011/+0.9625, recovery -506/-589%, 19.15% top-1 flips); clamped k0=4->8 λ_L=-0.0533/+19.2% recovery (LYAP:12,65). CrystalSpinor L6 λ=-0.7937 (L6REP:21); toy Task A SU(2)-LLG λ(6->8)=-0.048, +9.1% recovery (LYAP:87).",
    "No peer-equivalent K=6->8 geodesic kick recovery ≥88.2% with λ_L≈-0.183; our k=1..8 loop probe showed Dory is a finite-horizon trajectory, not a fixed-point attractor.",
    "P0", ["Dory-2.0-4B", "CrystalSpinor-1", "Nanbeige4.3-3B"],
    "Anchored autonomous F(h*)=h* at K=6->8 with λ_L<0 and kick recovery >80% at matched bpb.")

add("P05", "peer_silc_LPI340", "Fixed-point loss + BoundedLLG+SympLLG (true fp_loss)",
    P, [f"{IMG}:37", f"{IMG}:111", f"{LYAP}:14-18", "DORY2_STAGE1B_REPORT.md:15-18", f"{LYAP_F}:2"],
    "fixed-point loss + bounded LLG solves the K-extrapolation blowup; SU(2)-BoundedLLG + SympLLG",
    "peer fp_loss not defined; 4.png reports fp_loss .0115 (assoc WY) vs .0224 (pairwise LLG) — 2x tighter convergence",
    "DORY2_STAGE1B_REPORT.md:16 shipped 0-FLOP L_fixpt_align=0.02*||h_hat(1)-sg(h_hat(4))||² + 25%-step k=5 clamp 0.05*(||h_hat(5)-sg(h_hat(4))||²+KL), CPU 84/84 grads, H200 WT2 6.3214→6.1191; Task A Looped-TF+L_fixpt (w=.15,ρ=.75) OOD 44.32% vs 42.18% (LYAP:84).",
    "Our term is a readout-manifold alignment/KL proxy, NOT the peer's undefined true fixed-point residual over contraction loops; explicit Cayley-LLG hit CFL flip λ_L=+0.158 at dt=0.7,H=3.0 (LYAP:90) and was replaced by pole-free PCS-WY.",
    "P0", ["Dory-2.0-4B", "CrystalSpinor-1", "Weft"],
    "Define exact fp_loss denominator and show contraction on autonomous F with quantified L<1 on invariant region, not merely aligned k=1/k=4.")

add("P06", "peer_silc_LPI340", "18x lower activation outliers (S_act=2.62)",
    B, [f"{IMG}:34", f"{IMG}:49", f"{TX}:84040", f"{L6REP}:89", f"{LYAP}:106"],
    "S_act=2.62 (18.3x lower than M1-Muon 47.98); 18x lower outliers",
    "47.98/2.62 = 18.31x; peak/RMS crest √d bound 1≤√d||x||∞/||x||₂≤√d",
    "Compact (S²)^m crest ceiling S_act≤√3=1.732049 (DESIGN:27,83), 3.98x below Task A TF 6.90, 9.13x below Task B TF 15.81, 130x–418x below Dory global 222–724 (LYAP:106); L6 0 OOR in 547,260,659,364 stores (L6REP:89).",
    "Our ceiling √3 is tighter than peer's 2.62 but on different models; peer's S_act aggregation denominator never specified (FULL:131).",
    "P2", ["SiliQuant", "Weft", "HoloSphere", "CrystalSpinor-1"],
    "Report peak/RMS, robust tail quantiles and p99.9 saturation per head/loop under a declared S_act denominator.")

add("P07", "peer_silc_LPI340", "+73% linear readout R² (0.316)",
    U, [f"{IMG}:36", f"{TX}:84040"],
    "Linear probe R²: 0.316 (+73% vs Muon)",
    "R²=0.316; +73% relative to M1-Muon StandardGPT",
    "No linear-probe R² measurement anywhere in crystalspinor_v0/, wave2_prep/, dory2_lyap_su2_probe/ or receipts.",
    "Completely unmeasured: neither probe features, target variable, nor train/test split was ever specified in peer evidence or our artifacts.",
    "P2", ["CrystalSpinor-1", "HoloSphere"],
    "Run declared linear-probe R² on identical hidden states/targets vs Muon-matched baseline.")

add("P08", "peer_silc_LPI340", "Lossless per-tensor W8A8 (+0.004 / +0.0053 Δbpb)",
    B, [f"{IMG}:34", f"{IMG}:114", f"{TX}:84040", f"{L6REP}:113"],
    "lossless per-tensor W8A8 (+0.004); ΔW8A8@4x = +0.0053 for M3 SU(2)+Glial",
    "+0.004 bpb reported in PI tip; +0.0053 in silc.png table; +0.0044 for M3-AdamW; 4.png +0.0004 bpb",
    "L6REP:113 w8a8 δ256=+0.000056, δ1024=+0.000103 bpb, δR1=-0.391 pp, δT3=-0.260 pp, 0 OOR in 48,039,458,304 stores (L6REP:124); DORY2_STAGE1B_REPORT equal-byte W8 PASS; quant#215/#216 shipped.",
    "Peer's +0.004/+0.0053 under 240 TFLOPs WT2 parity never reproduced; ours is +0.00010 bpb on our L6 task, so 'lossless' is confirmed only on our protocol.",
    "P2", ["SiliQuant", "Nanbeige4.3-3B", "Dory-2.0-4B"],
    "W8A8 upper 95% paired excess ≤+0.005 bpb at 4x with matched tokenizer, bytes, batching and scales.")

add("P09", "peer_silc_LPI340", "Q1.15 hierarchical EVAL mod 5 (+28.25 pp OOD, 52.2% depth-10)",
    P, [f"{IMG}:39-45", f"{TX}:84040", f"{LYAP}:81-88", f"{L6REP}:108-115"],
    "Exp 01c: Looped-TF-400KB 43.50% OOD/29.8% D10; SU(2)-Overdamped-FixPt 71.00%/47.2%; SU(2)-BoundedLLG + SympLLG 100.00% ID, 71.75% (Q15) OOD (+28.25 pp), 52.2% Depth-10 (+22.4 pp); 101.5K params / 198.3 KB Q1.15",
    "Q1.15 hierarchical EVAL mod 5, OOD 7-10 ops, Depth-10; 0% loss in Q1.15",
    "Our toy Task A (sequential Mod-5, train 1-6 -> OOD 7-10, 93.9K params): SU(2)-BoundedLLG+SympLLG strict [-1,1) Q1.15 drop = 0.000±0.000 pp, S_act=1.732, but OOD 31.13% / Depth-10 26.94% vs Looped-TF 42.18%/26.17%; L6 q115_nearest +0.00522 bpb, 0.781 pp worst acc drop (L6REP:110).",
    "Strict Q1.15 immunity reproduced (0.000 pp drop on toy Task A), but our OOD/Depth-10 and hierarchical-extrapolation scores are far below peer's 71.75%/52.2%; no 101.5K/198.3 KB parity.",
    "P0", ["CrystalSpinor-1", "SiliQuant", "Weft"],
    "Hit ≥70% OOD 7-10 and ≥50% Depth-10 at 100% ID under strict [-1,1) Q1.15 with matched circuit-depth sanity.")

add("P10", "peer_silc_LPI340", "SU(2)-Overdamped-FixPt intermediate ablation",
    U, [f"{IMG}:43"],
    "SU(2)-Overdamped-FixPt 101.5K / 198.3 KB Q1.15: Val ID 99.96%, OOD 71.00%, Depth-10 47.2%",
    "99.96% ID / 71.00% OOD / 47.2% Depth-10",
    "No dedicated overdamped-fixpoint-only arm isolated from BoundedLLG+SympLLG in our corpus.",
    "Never ablated as a separate arm; our A4 γ=0 arm failed contraction matching (0/9 pairs, over-damped -2.5..-2.87; PEEL1:2).",
    "P2", ["CrystalSpinor-1"],
    "Isolate overdamped fixed-point arm at matched λ_L and compare OOD/D10 to full SympLLG.")

add("P11", "peer_silc_LPI340", "True glial slow-field modulation & glial tension / uncertainty sensor",
    P, [f"{IMG}:37", f"{IMG}:112-113", f"{FULL}:92", f"{LYAP}:97"],
    "SU(2)+Glial slow field; glial tension 8.07 (saturated) → 1.77 (clean unsaturated, 4.6x better conditioning); glial uncertainty sensor r=-0.064/AUROC=.489 (dead) → +.202/.589 (revived)",
    "tension 1.77 vs 8.07; sensor r=+0.202, AUROC=0.589",
    "Task B 'Pure Local Decay SU(2)+Glial' (68,164 params) is a local exponential decay proxy with drift +0.0011 and 6.03% distant recall (LYAP:97). No tension variable, no uncertainty sensor, no glial gating equation implemented.",
    "Peer never supplied a glial equation; our 'glial' arm is only local decay and lacks the tension/sensor mechanism that fixed saturation in 4.png.",
    "P0", ["CrystalSpinor-1", "Dory-2.0-4B", "HoloSphere"],
    "Define glial slow-field state S_slow(t), tension T(t) and uncertainty readout; show T does not saturate and AUROC>0.55 replicated.")

add("P12", "peer_silc_LPI340", "Causal O(1) Ewald vs sliding-window LoopedGPT",
    B, [f"{TX}:84040", f"{TX}:84049", f"{TX}:84182", f"{LYAP}:20,98,107,120", f"{DESIGN}:55-60", "CRYSTALSPINOR_KERNELS_PR_RECEIPT.md:1-16"],
    "Next: causal O(1) Ewald vs sliding-window LoopedGPT",
    "M_t = M_{t-1}(I - β_t φ_t φ_t^T) + β_t v_t φ_t^T, ||φ||₂=1, β∈(0,1); eigenvalue 1 on φ^⊥; O(1) state",
    "Task B (L=128→512 4x OOD, 68.1K params matched <0.13%): SW-TF W=32 6.34% recall, Local Glial 6.03%, +Causal O(1) Ewald 100.00±0.00% at 1x AND 4x (d~475), decoy 4.17%, S_act=1.732, drift +0.0078 (LYAP:94-98). CrystalSpinor-0 CPU WY-vs-seq 5.55e-16, 4x recall 1.000000 vs decoy -0.3557 (DESIGN:88,94); kernels#45 Triton fused pcs_wy/ewald_delta; weft#549 L6 Ewald bank.",
    "Peer's exact reciprocal Fourier/phasor accumulator definition is absent; our Ewald is an orthogonal delta-rule + unit-lower-triangular Compact-WY instantiation, and Task B has only 8 bindings from 16 keys (d_k=32), so N_active>d_k wall untested (R2:195).",
    "P0", ["CrystalSpinor-1", "Dory-2.0-4B", "Nanbeige4.3-3B", "Weft"],
    "Multi-needle 8K NIAH with N_active>d_k and explicit collision/interference SNR vs NoPE KV cache.")

add("P13", "peer_silc_LPI340", "Othello 8x8 (D_4 + Edax oracle + SVD → C++20/NEON)",
    U, [f"{TX}:84040", f"{TX}:84049", f"{TX}:84204"],
    "Next: causal O(1) Ewald vs sliding-window LoopedGPT + Othello 8x8 (D_4 + Edax oracle + SVD → C++20/NEON)",
    "D_4-equivariant 8×8 Othello, Edax depth-3 minimax oracle, SVD projection, C++20/NEON deployment",
    "No Edax binary, no Othello 8x8 game engine, no SVD→C++20/NEON pipeline in any of our artifacts. Only D_4 9-pt Laplacian primitive exists (StrangD4PCSBlock2D, DESIGN:69-70) and math0#328 5-block isotypic Lean study.",
    "Completely dropped: everything after 'Othello 8x8' in the peer's stated next step (Edax oracle, SVD map, C++20/NEON inference) remains zero lines of code.",
    "P1", ["OptiFab", "HoloSphere", "CrystalSpinor-1"],
    "Train 6x6 → zero-shot 8x8 vs Edax oracle and ship NEON/C++20 SVD-equivariant inference with parity ≤1e-6.")

# ---------- B. Images 1..4 ----------
add("I01", "peer_images_1_4", "Complex (ω,γ) spinor loop; vanilla Transformer as broken real-space limit",
    P, [f"{IMG}:58-61", f"{REC}:112", f"{R1}:18-19"],
    "Watching the vanilla Transformer decoder fall out as the broken limit of the complex (ω,γ) spinor loop ... scar tissue from forcing complex (ω,γ) spinor dynamics onto a flat real vector space",
    "complex β=1-r e^{iφ} ∈ closed disk D(1,1); φ-decoupling 1.11e-16; explicit limit family of transition/write/readout/normalization/activation maps not given",
    r"PCS-WY uses H=I-(1-r e^{iφ}) u u* with Hopf projection π:C²\{0}→S², exact φ-decoupling (DESIGN:38-48); math0#338 SpinorWY 270 theorems / 6,140 oracle checks (OPUS56_SPINOR_WY_HOPF_LLG_RECEIPT.md:3). No limiting derivation to vanilla decoder.",
    "We built the complex spinor operator but never produced the requested explicit convergence path/domain/norm proving a Transformer decoder arises as its broken limit.",
    "P1", ["CrystalSpinor-1", "Foundation-0/math0"],
    "Construct limit family (transition/write/readout/norm/activation, scaling path, error norm) or formally refute equivalence.")

add("I02", "peer_images_1_4", "Resonant spinor field / timed pulses / Escapement-Pulsed-NMR law",
    P, [f"{IMG}:74-76", f"{FULL}:133-149", f"{R1}:160-178", f"{PP_F}:10"],
    "Why Timed Pulses Require a Resonant Spinor Field (The Escapement / Pulsed-NMR Law)",
    "ż=(-γ+iω)z+Σ a_j e^{iφ_j}δ(t-t_j); C(t)=|Σ w_j e^{i(φ_j-ωt_j)}|/Σ w_j; rank-2 observability iff sin(ωΔ)≠0; U_j=exp[-iθ(cosφ σ_x+sinφ σ_y)/2]; coth(γ h/2) escapement",
    "CPU oracle 10/10: aligned coherence 1.0000 vs staggered 0.0200; off-grid det 0.9043 vs aliased 1.18e-16; matched conjugate pair phase 0.0 (REC:216-219); pingpong T7 matched strip (7n+3)/(n+5)→7 on even arrivals only (PP_F:10); kernels#44 LOP3 shadow quadrature (LOP3_MU4_RTX3080_PR_RECEIPT.md:3)",
    "No trained pulsed/timed-spiking spinor LM or event-driven escapement layer; timing mathematics and LOP3 shadow quadrature are CPU/synthetic witnesses only. kernels#44 p50 throughput ratio 1.000–1.032 failed >1.2× gate.",
    "P1", ["SiliKernels/SiliSense", "Weft", "CrystalSpinor-1", "OptiFab"],
    "End-to-end phase/clock-aware model beats matched timestamp-only baseline by ≥5 pp on held-out jitter/order tasks.")

add("I03", "peer_images_1_4", "Ket-bra distributivity prefix state Σ_j |v_j><k_j|q_i>",
    P, [f"{IMG}:87", f"{REC}:119", f"{FULL}:91", f"{FIND}:15"],
    "Σ_j |v_j><k_j|q_i> = (Σ_j |v_j><k_j|)|q_i>",
    "M_i=M_{i-1}+v_i k_i^H, y_i=M_i q_i (inclusive) or M_{i-1} (strict); O(d_v d_k)/token; O(T d_v d_k) prefix training memory",
    "Exact ket-bra residual 3.55e-15 in CPU oracle (REC:221); our causal Ewald replaces pure additive ket-bra with contractive orthogonal delta-rule M_t=M_{t-1}(I-βφφ^T)+βvφ^T to avoid O(√T/d) crosstalk (R1:127).",
    "Algebra verified exactly, but the peer's raw additive ket-bra state was watered down into a contractive overwrite; no softmax pair-dependent kernel follows this identity.",
    "P2", ["CrystalSpinor-1", "Dory-2.0-4B"],
    "Compare pure additive ket-bra vs orthogonal-delta Ewald at equal d_v×d_k state on multi-needle recall.")

add("I04", "peer_images_1_4", "Associative Householder-WY vs pairwise LLG head-to-head (3.13M vs 3.59M)",
    P, [f"{IMG}:96-114", f"{REC}:92-94", f"{FULL}:92"],
    "Apples-to-Apples Head-to-Head (20,000 steps / 81.92M fresh TinyStories tokens, RTX 4060)",
    "3.59M→3.13M (-12.8% total, -28.3% core), 24.76M→18.79M FLOPs/tok (-24.1%), T=128 114→135 ms (1.70→2.13GB), T=512 243→194 ms (+25% faster, -40% VRAM), val .823/.790→.816/.783 bpb (-.0331 drift), test 8.17 PPL/.773 bpb, K=6/8/12/16 PPL 9.40/9.59/11.73/17.02 (8.47 better @K16 vs 25.49), fp_loss .0224→.0115, glial tension 8.07→1.77, sensor r=.202/AUROC=.589, outliers 1.732x, W8A8 +.0004 bpb",
    "Exact real/complex compact-WY oracle residuals 0 and 2.78e-16, affine scan 0, order sensitivity 1/8 (REC:216-221); math0#338 CompactWY/Factor/Flow 270 theorems; kernels#45 fused Triton pcs_wy_scan_triton/ewald_delta_triton; CrystalSpinor L6 W8A8 +0.00010 bpb. No 3.13M TinyStories 20k-step paired empirical run.",
    "Attribute-to-lowering confounded by -12.8% parameter count change; our implementation verifies WY algebra and ships fused kernels but never ran the peer's paired TinyStories arms or measured -24.1% FLOPs / +25% speed / -40% VRAM.",
    "P0", ["Dory-2.0-4B", "CrystalSpinor-1", "SiliKernels"],
    "Matched-weight pairwise-vs-associative arms at T=128..2048, K=6..16, same tokenizer/bytes/seed, with ≥10% latency/memory gain.")

add("I05", "peer_images_1_4", "fp_loss=.0115 & glial tension 1.77 / sensor revival",
    U, [f"{IMG}:111-114", f"{REC}:138", f"{FULL}:131"],
    "Fixed-Point Residual (fp_loss) 0.0224 → 0.0115 (2x tighter); Glial Tension (mean) 8.07 (saturated) → 1.77 (clean unsaturated, 4.6x better conditioned)",
    "fp_loss=0.0115, tension=1.77, sensor r=+0.202/AUROC=0.589, outliers 1.732x",
    "No exact statistic definitions exist in peer images (FULL:5, REC:138); we measured Lyapunov λ and kick recovery instead of residual fp_loss or glial tension.",
    "Definitions, units, denominators and seed dispersion absent; never instrumented.",
    "P0", ["Dory-2.0-4B", "CrystalSpinor-1"],
    "Publish explicit residual/tension formulas, sweep K=1/4 and 6/8/12/16, require ≤+.005 bpb paired bounds (KG-341-D).")

# ---------- C. more/1.jpeg (Othello D4-S2-LLG) ----------
add("M01", "more1_othello", "D4-S2-LLG 1,282-param Othello (6x6 train → zero-shot 8x8)",
    P, [f"{IMG}:125-134", f"{TX}:84202", f"{LYAP}:119-120", f"{DESIGN}:69-70"],
    "D4-S2-LLG (C=16,K=8) 1,282 params: 62.2±0.9% 6x6, 45.0±1.0% zero-shot 8x8, 98.3% vs Random, 77.5% vs Oracle(d1), kick recovery 44.9%, λ_L=-0.298, D4 Equiv Err 1.4e-6",
    "12,000 6x6 positions, depth-3 Zig minimax oracle, 3 seeds 42/43/44, RTX 4060; ConvResNet 108,418 params 61.0%/37.0%/51.7%/equiv 6.34",
    "StrangD4PCSBlock2D + analytical_d4_laplacian_9pt Δ₉=(1/6)[[1,4,1],[4,-20,4],[1,4,1]] with D4 rot90/flip equivariance 6.11e-16 (DESIGN:70,96); math0#328 5-block D4 isotypic Schur (OPUS56_D4_SCHUREIG_LEAN_RECEIPT); math0#337 Stiefel; R1 Peel 3-4 reproduced theoretical explanation.",
    "No 6x6 training, no Othello board representation, no zero-shot 8x8 evaluation, no Zig minimax oracle, no 90-game arena. Only the 9-pt isotropic stencil primitive was built and CPU-verified.",
    "P1", ["CrystalSpinor-1", "OptiFab", "Foundation-0/math0"],
    "Train 1,282-param-equivalent D4-S2-LLG on 12k 6x6 positions and match 45.0% zero-shot 8x8 / 80.0% 1-ply arena.")

add("M02", "more1_othello", "Symplectic precession γ≠0 > γ=0 by +14.2 pp on zero-shot 8x8",
    P, [f"{IMG}:133", f"{IMG}:147", f"{R1}:94-107", f"{PEEL1}:2"],
    "γ=0 ablation: 61.8% 6x6 / 45.9% 8x8, λ_L=-0.341, recovery 49.4%, Oracle(d1) 63.3%; γ≠0 wins +14.2 pp (77.5% vs 63.3%) in full 8x8 games",
    "Only 16 params differ (1,282→1,266); D4 equiv err 1.4e-6 vs 8.3e-7; ballistic dispersion R~K vs diffusive R~√K",
    "PCS-WY exact φ-decoupling 1.11e-16 (DESIGN:90) proves contraction/precession separation; our Stage-1 A4 γ=0 arm failed λ_L matching (0/9 pairs, -2.5..-2.87 over-damped; PEEL1:2) so γ≠0 vs γ=0 was never validly tested.",
    "We have the theoretical Kähler/symplectic explanation and exact φ-decoupled operator, but no controlled γ-matched Othello or LM ablation proving the +14.2 pp transport gain.",
    "P0", ["CrystalSpinor-1", "Dory-2.0-4B"],
    "γ=0 arm with Gilbert α scaled to match λ_L=-0.298 must still lose ≥10 pp on long-range flip/parity positions (R1 Peel 3 discriminator).")

add("M03", "more1_othello", "Analytical 9-point 2D Laplacian Layer-0 (771 params, W_ortho=W_diag=0)",
    B, [f"{IMG}:148", "crystalspinor_v0/CRYSTALSPINOR_V0_DESIGN.md:69-70", f"{R1}:109-120", f"{R2}:181"],
    "Removing all learned spatial neighbor matrices (W_ortho=W_diag=0) and propagating purely via the zero-parameter 9-point 2D Laplacian × 1 scalar g₀ still scored 79.2% vs 6x6 Oracle(d1) and 76.7% vs zero-shot 8x8 Oracle(d1)",
    "Δ₉=(1/6)[[1,4,1],[4,-20,4],[1,4,1]], Fourier symbol c_{k_x²}=-1, c_{k_x⁴}=1/12, c_{k_x²k_y²}=1/6=2c_{k_x⁴}; 771 params vs 108K ConvResNet (140x smaller)",
    "analytical_d4_laplacian_9pt + StrangD4PCSBlock2D implemented in crystalspinor_model.py:838-881; exact D4 equivariance 6.11e-16 (DESIGN:96); verify_round1_identities.py Thm 6 exact Q; math0#328 Lean D4 5-block study; R2:181 flags zero-padded corner flux correction (-11/6).",
    "Operator built and verified (same 4:1 isotropic stencil), but the zero-learned-neighbor 771-param Othello Layer-0 benchmark was never trained; R2 showed padded-board constant gives -11/6 at corner requiring graph-degree correction.",
    "P1", ["CrystalSpinor-1", "OptiFab", "Foundation-0/math0"],
    "Zero-parameter Δ₉ × scalar g₀ layer reproduces 79.2%/76.7% Oracle(d1) with graph-degree flux correction on padded boards.")

add("M04", "more1_othello", "Depth extrapolation past K_train (K=8→12 63.5%, K=16 bounded 60.2%, 145× step decay)",
    U, [f"{IMG}:145", f"{TX}:84202"],
    "6×6 accuracy 42.9%(K=1)→52.0%(K=4)→61.9%(K=8)→63.5%(K=12)→60.2%(K=16); ||s^(K)-s^(K-1)||² decays 145× (0.2206→0.0015)",
    "K_train=8, 1.5× K_train at K=12; 145× step-delta decay",
    "Our depth-sweep evidence is on Dory k=1..8 (blows up at k=5..8; LYAP:13) and CrystalSpinor T3 OOD K=8/12 on Mod-5 (L6REP:39), not Othello step-delta decay.",
    "No Othello K=12/16 extrapolation or 145× fixed-point step-delta curve measured.",
    "P1", ["CrystalSpinor-1", "Dory-2.0-4B"],
    "Train K=8, eval K=1/4/8/12/16 with step-delta decay ≥100× and no PPL/accuracy collapse.")

add("M05", "more1_othello", "Head-to-head 90-game arena 85× smaller physics model beats ConvResNet",
    U, [f"{IMG}:136-141"],
    "90 paired-opening games/setting (30×3 seeds, both colors): 6×6 58.3%(0-ply)/57.8%(1-ply); 8×8 zero-shot 57.8%(0-ply)/80.0%(72–0–18,1-ply value)",
    "1,282 vs 108,418 params (85× smaller), 3 seeds 42/43/44",
    "No Othello arena, no `pb-ai phase1-bench`, no BENCHMARKS.md/DEVLOG.md reproduction.",
    "Completely untested; no game engine or opponent harness exists in our corpus.",
    "P2", ["OptiFab", "CrystalSpinor-1"],
    "Reproduce 90 paired-opening games at matched compute and both colors.")

# ---------- D. more/2.png (Five Cortical Columns + Platonic Hub) ----------
add("M06", "more2_cortical_columns", "pure-Rust `crates/cerebro-infer` non-autoregressive ViT/Transformer + `.q8.safetensors` mmap + ScratchArena",
    U, [f"{IMG}:159", f"{TX}:84202"],
    "Every sensory column runs as a fixed-graph, non-autoregressive pure-Rust ViT/Transformer inside crates/cerebro-infer (64B-aligned .q8.safetensors mmap, ScratchArena, RMSNorm / LayerNorm)",
    "64B-aligned .q8.safetensors, ScratchArena, RMSNorm/LayerNorm, fixed graph",
    "No Rust `cerebro-infer`, no .q8.safetensors mmap loader, no ScratchArena. Our inference stack is Python/PyTorch/Triton/CUDA and W4A16 Triton GEMV (wave2_prep/triton_w4a16_gemv.py), plus CUDA/Triton kernels PR#44/#45.",
    "Entire deployment substrate and serving architecture untouched.",
    "P2", ["HoloSphere", "SiliQuant", "OptiFab"],
    "Implement 64B-aligned q8 mmap + arena allocator and match latency/VRAM to peer's fixed-graph Rust path.")

add("M07", "more2_cortical_columns", "Stiefel docking Q_m into Platonic Hub (Q Qᵀ = I) & 5-column spec",
    P, [f"{IMG}:159-169", f"{TX}:84202", f"{R1}:50,66,83-91", f"{PP_F}:9", "OPUS56_TUSI_KASHI_SCHUR_STIEFEL_RECEIPT.md:3-30"],
    r"Five Specialized Cortical Columns (Lingua/Code 33M/109M Good-View JEPA; Visus ViT-B/32/DINOv2-B/14 + 1536d Unit-RMS [CLS;mean_patch] + 8-frame mean + patch tap; Auditus Audio-JEPA 128×T log-mel 16×16 patches; Soma MTS-JEPA dim=256/4H CPU-GPU temp/UMA PSI/IMU/servo current; Motus Causal-JEPA 8–16 slots + H-JEPA/V-JEPA 2.1, counterfactual slot delta |ŝ_{t+1}^B-ŝ_{t+1}^{B\A}|, goal decoder Q_visᵀ s_intent, LinkType::Causal D17, 32–64 motor trajectories/tick) dock via Stiefel Q_m (Q Qᵀ=I)",
    "O(k) orthogonal gauge; Col4 Soma d=256 < d_hub (384/768) dimension bug; Col2 Visus 1536 > d_hub co-isometry kernel blind spot; SEIG-1..5 nuisance-whitened 1002001/2001=500.75x SNR",
    "Math0#337 Stiefel study (131 Lean theorems, 9,345 exact oracle checks), math0#? Stiefel/Procrustes/Info (214 decls), Round 1–3 SG-Hub v2 rank-1 Schur-adapted dock (R3:22,101), math0#339 ContractingMemory 301 Lean theorems. No 5-column multimodal hub or Rust inference.",
    "We formalized the O(k) Stiefel math and caught the Col4/Col2 dimensional bug, but built zero of the five sensory columns, zero multimodal hub, and zero hardware-telemetry JEPA.",
    "P1", ["HoloSphere", "SiliQuant", "Weft", "Aletheia"],
    "Deploy SG-Hub v2 with rank-1 Schur-adapted dock and task-valid same-state positives across ≥2 real modalities.")

add("M08", "more2_cortical_columns", "Col 4 Soma → Thalamus surprise + L5 BTSP trial-1 hazard memories",
    U, [f"{IMG}:168", f"{R3}:22,54", f"{PP_F}:9"],
    "Interoceptive anomaly detection; spikes Thalamus surprise & L5 BTSP trial-1 hazard memories before hardware faults",
    "MTS-JEPA dim=256, 4H, head_dim=64; CPU/GPU temp, UMA PSI, IMU, servo current; SEIG 1002001/2001 SNR",
    "Our Passive Hardware MCP (claim_evidence/gpu_v1/async_telemetry_daemon.py) and SG-Hub v2 derivation address telemetry+Schur surprise, but no BTSP trial-1 latch, no MTS-JEPA encoder.",
    "Hardware telemetry surrogate exists; BTSP hazard-memory latch and Soma column never built.",
    "P2", ["SiliSense", "Weft", "Aletheia"],
    "Implement L5 BTSP hazard latch with repeater feedback and ≥5 pp fault detection @1% FPR over count-only null.")

# ---------- E. Zenodo 18109461 ----------
add("Z01", "zenodo_18109461", "Invertible carrier demodulation ψ(x,t)=Ψ(x,t)e^{-iω₀t}",
    P, [f"{REC}:24-31", f"{FULL}:29", f"{FIND}:6", f"{R1}:74", f"{R3}:23"],
    "Remove the carrier with ψ=Ψ exp(-iω₀t), retain the envelope derivative ... gives iχ∂ₜΨ=[-χ²Δ/(2m)+χg₁φ/2]Ψ",
    "(138) ψ=Ψ e^{-iω₀t}; (155) -(ħ²/2m)∇²Ψ+VΨ=iħ∂ₜΨ; (156) -(χ²/2m)∇²Ψ+(1/2)g₁χφΨ=iχ∂ₜΨ; (51) ω²=c²k²+ω₀²; (134) D_μ=∂_μ-i(g₁/2)A_μ",
    "Used as conceptual anchor in Round 1 Peel 1 and Round 3 carrier-demodulated matched strip (R3:23); clock-aware quadrature sidecar proposed in KG-341-C; no clocked-recurrence carrier coordinate transform implemented as a training mechanism.",
    "Analytic identity acknowledged and cited, but the transfer to timestamped recurrent state / conjugate kicks was never prototyped beyond synthetic pulse oracle.",
    "P1", ["CrystalSpinor-1", "Weft", "Foundation-0/math0"],
    "Apply exact carrier change to clocked recurrent state with conjugate kicks and beat matched real two-channel baseline by ≥5 pp.")

add("Z02", "zenodo_18109461", "Boost four-vector proportionality E=χω, p=χk and χ universality",
    U, [f"{REC}:21,29", f"{FULL}:26", f"{FIND}:5"],
    "ω=γ_L ω₀, k_∥=γ_L ω₀v/c², E=χω, p=χk; χ=E₀/ω₀ (universality left open)",
    "(27)-(31), (40)-(42) P_μ=∂_μS=χ∂_μθ, J^μ=(qχ/m)j^μ",
    "Audit only: flagged χ not fixed by boost, no ontology-discriminating prediction, no code/data in Zenodo record.",
    "Physics ontology not transferable; no implementation attempted (and correctly so under Law 4).",
    "P3", [],
    "None — audit-documented non-transfer (N0 scope limit).")

add("Z03", "zenodo_18109461", "London screening ΔB=B/λ_L² and gauge-covariant current",
    U, [f"{REC}:26", f"{FULL}:30", f"{FIND}:6"],
    "Gauge-covariant current J_s=(n_s q/m)(χ∇θ-qA); constant density + curl-free phase → ΔB=B/λ_L², B(z)=B₀e^{-z/λ_L}",
    "(183) ∇²B=½μ₀κg₁²ρ_t B; (187) λ_L²=m/(μ₀n_s q²); (192)-(193); note λ_L notation collision with Lyapunov λ_L (R1:32)",
    "Audit-only; notation-collision ledger created (R1:32). No superconducting/London-mode layer built.",
    "No transfer beyond notation hygiene; Zenodo λ_L ≠ Lyapunov λ_L.",
    "P3", [],
    "None unless a genuine London/screening operator is introduced (currently no task).")

add("Z04", "zenodo_18109461", "Compton angle law & draft internal inconsistencies",
    U, [f"{REC}:30", f"{FULL}:31", f"{FIND}:7"],
    "Δλ=λ_C(1-cosθ), ω₀=2πc/λ_C; printed (234) drops 2π vs (233); (235) denominator ≥1 at positive frequencies; inferred 123.7±3.9 EHz vs CODATA 123.559 EHz",
    "Table 1 Cs-137 (160.07,69.28±0.5,90°±5°), (160.07,55.73±0.4,120°±5°), Tl-208 (632.06,55.13,180°); recomputed 123.7290±3.9685 EHz",
    "Documented as audit discrepancy in REC:30, FIND:7; no physics replication attempted.",
    "Draft has no stable charged soliton, spin sector, nonlinear PDE or code; counted as completed excavation, not a build target.",
    "P3", [],
    "None — closed audit with explicit evidentiary limit.")

# ---------- F. arXiv 2610.39302v1 ----------
add("A01", "arxiv_2610_39302", "Platonic Representation Theorem: f_m★∘g_m=Q_m h★, Q_m∈O(k)",
    P, [f"{REC}:44-45,73", f"{FULL}:46", f"{FIND}:8", f"{R1}:50,88"],
    "If all world-pair laws coincide and the common population optimum is one orthogonal orbit, each optimum satisfies f_m★∘g_m=Q_m h★, Q_m∈O(k); relative alignment Q_m Q_m'ᵀ",
    "Eq (1) L_m(f)=E_{π_m}ℓ(f(g_m(z)),f(g_m(z')))+Ω(f); Eq (2) f_m★∘g_m=Q_m h★; O(k) includes reflections",
    "math0#337 Stiefel/Procrustes/Orthogonal study (131 Lean theorems, 9,345 oracle checks), math0#8 Stiefel/Procrustes/Info (214 decls) and Round 1/3 SG-Hub v2 derived from the O(k)-gauge theorem; no separately trained LeJEPA encoders aligned by Q_m.",
    "The O(k) geometry is formalized and used in derivation, but the theorem's training-side conditions (shared positive law, spectral gap, injective renderings, unique orbit) were never instantiated in an ML run.",
    "P1", ["HoloSphere", "Weft", "Aletheia"],
    "Train ≥2 modality encoders with shared-state positives and verify held-out Procrustes error near (3) under spectral gap δ.")

add("A02", "arxiv_2610_39302", "Whitened spectral embedding Prop 1: K=D^{-1/2}ΠD^{-1/2}, min 2Σ(1-μ_j)",
    U, [f"{REC}:47,74", f"{FULL}:47", f"{FIND}:9"],
    "With squared loss, E_p h=0, E_p hhᵀ=I, set D=diag(p), K=D⁻¹ᐟ²ΠD⁻¹ᐟ², T_π=D⁻¹Π; optimal value 2Σ_{j=1}^k(1-μ_j), basis v_j(z)/√p(z); gap μ_k>μ_{k+1} gives unique subspace",
    "L=2k-2Σ_j⟨h_j,T_π h_j⟩_p; Φ_π(z)=(v_1(z),...,v_k(z))/√p(z)",
    "Cited in REC/FIND and math0 Stiefel work; no spectral-embedding estimator or eigengap diagnostic implemented in any training pipeline.",
    "Pure excavation/theory; zero code.",
    "P2", ["Aletheia", "HoloSphere"],
    "Estimate centered/whitened top-k spaces, eigengap δ and off-block norm on matched state traces.")

add("A03", "arxiv_2610_39302", "Theorem 2 / Eq (3) Procrustes perturbation bound",
    U, [f"{REC}:48,75", f"{FULL}:48"],
    "Best Procrustes RMS error ≤ (2√2/δ) min(√k‖K₁-K₂‖₂, ‖K₁-K₂‖_F) with common p and reference gap δ",
    "(3) min_{Q∈O(k)}(E_p‖Φ₁(z)-QΦ₂(z)‖²)^{1/2} ≤ (2√2/δ) min(√k‖K_{π1}-K_{π2}‖₂, ‖K_{π1}-K_{π2}‖_F)",
    "Cited in REC/FULL only; no bound evaluated on real encoder pairs.",
    "Never numerically tested; requires common marginal and reference gap δ>0.",
    "P2", ["Aletheia", "HoloSphere"],
    "Check held-out Procrustes RMS ≤(3) across nuisance/shuffled-pair controls.")

add("A04", "arxiv_2610_39302", "Theorem 3 / Eq (4) nuisance lower bound 2k−2‖Σ₁₂‖_*",
    U, [f"{REC}:50,76", f"{FULL}:50", f"{FIND}:10"],
    "Independent nuisances: Σ₁₂=E[m₁(z)m₂(z)ᵀ], exact squared error 2k−2‖Σ₁₂‖_* ≥ 2k(1−min_m ρ_m), ρ_m=tr(C_m^{1/2})/k, C_m=Cov(m_m(z))⪯I",
    "Eq (4); ρ(f)=tr C_f^{1/2}/k; Flickr measured ρ=.804 good / .655 bad / .608 NTP at k=32",
    "Cited in REC; Round 1/2 SG-Hub derived SEIG-2 correlated-nuisance collapse 1002001/2001=500.75x (R1:56, R3:22), but no ρ_m or nuclear-norm alignment error computed on actual encoders.",
    "Diagnostic never instrumented; dropping task-relevant phase as nuisance can erase label.",
    "P1", ["HoloSphere", "SiliQuant", "Weft"],
    "Measure ρ_m and 2k−2‖Σ₁₂‖_* on real multi-modal states with phase/order labels preserved.")

add("A05", "arxiv_2610_39302", "Proposition 3 / good-view vs bad-view nuisance cutoff β₁>α_k",
    U, [f"{REC}:51,77", f"{FULL}:51"],
    "Good views induce T_π⊗P_const (nuisance eigenvalue 0), require μ_k>max(μ_{k+1},0); factorized corruptions (A*A)⊗(B*B) retain nuisance iff β₁>α_k; r nuisance directions → alignment error ≥2r",
    "Prop 3; eigenvalues α_iβ_j; ρ=1−r/k; lower bound 2r",
    "Only theoretical discussion in R1/R2; no good-view/bad-view training arms run in our corpus.",
    "Core view-construction lever of arXiv 2610.39302v1 completely unharvested.",
    "P0", ["HoloSphere", "Weft", "Aletheia", "Nanbeige4.3-3B"],
    "Train same-scene good views vs same-observation corruptions on matched state traces; require ≥5 pp task gain with exact verified tokens.")

add("A06", "arxiv_2610_39302", "Theorem 4 / Eq (5) observation-to-world distance τ bound",
    U, [f"{REC}:52,78", f"{FULL}:52"],
    "PT_WP pushed-forward kernel; η=λ_max((I-P)T_W(I-P)), E=(I-P)T_WP, δ=μ_k−max(μ_{k+1},η)>0, τ=(2√2/δ)min(√k‖E‖₂,√2‖E‖_HS); tr(C_f)≥k−τ²; modality distance differs by ≤τ₁+τ₂",
    "Eq (5); τ=(2√2/δ)min(√k‖E‖₂,√2‖E‖_HS)",
    "Cited in REC; no implementation.",
    "Never computed on real data.",
    "P2", ["Aletheia", "HoloSphere"],
    "Compute η, E and τ on declared world/observation splits with known task truth.")

add("A07", "arxiv_2610_39302", "Proposition 4 / Eq (6) NTP as bad-view JEPA, GL(k) gauge",
    U, [f"{REC}:53,79", f"{FULL}:53"],
    "Token NLL = −⟨h(c),w_y⟩+logΣ_v exp⟨h(c),w_v⟩; scores log p(y|c)+b(c); bilinear (h,w)→(Gh,G^{-T}w) GL(k) gauge puts ordinary NTP outside hard-whitened spectral theorem",
    "Eq (6); O(k) hard-whitened JEPA vs GL(k) NTP gauge",
    "Cited in REC/FULL/R1:88; no training objective comparison between NTP and good-view JEPA run.",
    "Interpretive theorem only; zero experimental transfer.",
    "P2", ["Nanbeige4.3-3B", "Dory-2.0-4B"],
    "Compare aligned representation quality of NTP vs good-view JEPA under matched encoder/corpus.")

add("A08", "arxiv_2610_39302", "Eq (7) alignment scaling law & 42× sample efficiency",
    U, [f"{REC}:54,80,91", f"{FULL}:54,66"],
    "R@1=a+d log M+b log(1+q^α M^β N^γ/c); fit (a,d,b,c,α,β,γ)≈(.17079,.02894,.03066,.24397,1.06845,.31681,.19305); q∝M^-0.30; 21.6M good-view WIT .109 vs 900M NTP .111 (41.67×; 14× fewer text tokens)",
    "85 preregistered runs RMSE .0093 vs seed-to-seed .0096; at 320M samples fit overpredicts two positive-q cells by .037/.041",
    "Excavation-only; no scaling-law fit or good-view data recipe applied to our corpora.",
    "Never used to allocate sample budgets or predict alignment in our experiments.",
    "P2", ["Aletheia", "HoloSphere"],
    "Preregister ≥20 runs varying q,M,N and test Eq (7) RMSE ≤ seed noise.")

add("A09", "arxiv_2610_39302", "LeJEPA training recipe: 2-global-view mean invariance + SIGReg λ=.02 + trimmed/masked views + gradient clipping",
    U, [f"{REC}:55,86", f"{FULL}:55,61", f"{REC}:86"],
    "LeJEPA penalizes distances to global-view mean and applies SIGReg toward isotropic normality (λ=.02, 1024 slices); trimmed spans global 50–100%, local 15–50%, 15% [MASK], 2 global 224² + 6 local 96² crops; AdamW 5e−4, wd .05, batch 256, 200 epochs, grad clipping; Gaussian noise σ≈√(c⁻²−1)",
    "projector 384→512→2048→2048→512 + batch norm; trimming is the dominant knob (whole captions .185 vs .246); without clipping 3/36 runs collapse",
    "No LeJEPA, SIGReg, trimmed-view generator or stable-pretraining integration anywhere in our generated artifacts.",
    "One of the highest-value completely unharvested training recipes; spans all our representation-learning pillars.",
    "P0", ["HoloSphere", "Weft", "SiliQuant", "Aletheia"],
    "Ablate trimmed good-view + SIGReg λ∈{.005,.02,.1} + clipping on our state traces; require ≥5 pp alignment/task gain.")

add("A10", "arxiv_2610_39302", "Rectangular semi-orthogonal Procrustes by SVD + Sinkhorn refinement + 10-token soft-prompt caption decoder",
    U, [f"{REC}:55,61,94", f"{FULL}:55,61"],
    "Fit rectangular semi-orthogonal Procrustes map by SVD, optionally refine via Sinkhorn transport and reassignment, then text-only decoder (Qwen2.5-1.5B + 10-token soft prompt from 2-layer map + consensus MBR decoding); CIDEr .519 Flickr/.838 COCO, pair-free FOSCTTM .018 / IN100 64.4%",
    "SVD map, Sinkhorn/entropic OT, Gaussian perturbation σ≈√(c⁻²−1) for cosine c=.47 with σ=1.9; 32 samples consensus decoding",
    "No SVD cross-modal bridge, no Sinkhorn transport, no soft-prompt decoder, no captioning benchmark in our corpus (we use SVD only in math/D4 context, not learned encoders).",
    "Entire downstream showcase and pair-free alignment pipeline dropped.",
    "P1", ["HoloSphere", "Aletheia"],
    "Fit SVD+Sinkhorn bridge on ≥30k pairs and verify held-out CIDEr/retrieval with zero joint training.")

add("A11", "arxiv_2610_39302", "Wasserstein Procrustes / Schnaus pair-free alignment & counterexamples (arXiv 2611.12137)",
    U, [f"{REC}:82,93,96", f"{FULL}:57"],
    "Pair-free COCO: FOSCTTM .018, C10/C100/IN100 86.0/67.2/64.4%; follow-up 2611.12137 gives Gaussian-regularized counterexamples to uniqueness including hard whitening and supervised utility of retained nuisance",
    "Schnaus C=30 clusters, S=30 restarts, b=10,000 points, R=100 MPOpt rounds; PCA-free rank stats",
    "Excavation record only; cached raw prh_repo code read statically (FULL:82), never executed or ported.",
    "No pair-free alignment baseline and no counterexample-based guard in our training code.",
    "P2", ["Aletheia", "HoloSphere"],
    "Include 2611.12137 counterexamples as hard negatives when asserting O(k) uniqueness.")

# ---------- G. GDP / WY / phase / pulse algebra ----------
add("G01", "gdp_wy_algebra", "Real Dory GDP ordered low-rank affine scan & compact-WY lowering",
    P, [f"{REC}:96-109,121-134", f"{FULL}:96-121", f"{FIND}:16", f"{FIND}:20"],
    "S₀=αS_prev; Sⱼ=Sⱼ₋₁+βⱼ kⱼ(vⱼ−Sⱼ₋₁ᵀkⱼ)ᵀ=HⱼSⱼ₋₁+Bⱼ; Hⱼ=I−βⱼkⱼkⱼᵀ; A=αH₃H₂H₁; (A₂,B₂)∘(A₁,B₁)=(A₂A₁,A₂B₁+B₂); pack I−VTV^H",
    "d_k×d_v state, n_h=3, β_j=σ(b_j), α=exp[-exp(A_log)softplus(a+dt_bias)]; ‖A‖₂≤α<1, det A=α^64∏(1-β_j‖k_j‖²)>0; V'=[V,u], T'=[[T,-βT(V^Hu)],[0,β]]",
    "CPU oracle exact real WY residual '0', affine '0', order sensitivity '1/8', det '3/35' 10/10×3 modes (REC:216-221); math0#338 CompactWY/Factor 270 theorems; kernels#45 fused Triton WY scan; Dory Stage-1B kept FLA virtual-3T chunk_gated_delta_rule (DORY2_STAGE1B_REPORT.md:42) with -0.0493 Lyapunov (DORY_STAGE1B_PR_SHIP_RECEIPT.md:11).",
    "Algebra exact, but KG-341-A's ≥10% latency/peak-memory gain over current fused FLA path with exact rollback was never demonstrated; Dory Stage1B did not replace GDP lowering.",
    "P0", ["Dory-2.0-4B", "SiliKernels", "Weft"],
    "Sequential vs FLA virtual-3T vs bounded-rank compact WY at d_k=64,d_v=32,n_h=3, scaled L∞≤1e-11 FP64/1e-5 FP32, rollback exact, ≥10% gain.")

add("G02", "gdp_wy_algebra", "Complex phase lift β=1−e^{iφ}, SU(2) condition & faithful realification",
    P, [f"{REC}:111-125,136", f"{FULL}:123", f"{FIND}:17"],
    "H=I−βuu^H, ‖u‖=1; H^HH=I+(|β|²−2Reβ)uu^H; non-expansion |1−β|≤1; unitary equality; 2D complex product in SU(2) iff unitary + det 1; realification R(A) commutes with J=R(iI)",
    "β=2 involutory reflection det −1; β=1−e^{iφ} rank-one phase det e^{iφ}; discarding Im destroys quadrature",
    "PCS-WY implements H=I-(1-r e^{iφ})uu* with exact φ-decoupling 1.11e-16 and zero-CFL contraction at x=3.0 (DESIGN:42-48,89-90); math0#338 Hopf/PolarMap/Factor; kernel PR#45; R2 cap-Lipschitz q_c=r/D_r(c) (PP_F:8).",
    "Complex disk β and SU(2) algebra are built and verified, but peer's exact SU(2) embedding/factor order/β and an equal-width two-real-channel baseline parity test remain missing (KG-341-B).",
    "P1", ["CrystalSpinor-1", "HoloSphere", "Foundation-0/math0"],
    "Run matched complex vs faithful two-real-channel arm at T=128..2048 with order/conjugation/determinant audit.")

add("G03", "gdp_wy_algebra", "Fixed-point residual & numerical error recursion bounds",
    P, [f"{REC}:129,131,138", f"{FULL}:129-131", f"{FIND}:18"],
    "For contraction F with uniform L<1: ‖x−x*‖≤‖F(x)−x‖/(1−L); non-autonomous d_{i+1}≤L_i d_i+‖x_i*−x_{i+1}*‖; e_{i+1}≤L_i e_i+ε_i; peak/RMS √d‖x‖∞/‖x‖₂∈[1,√d]",
    "round-to-nearest error ≤s/2; unitary preserves ℓ₂ but can concentrate energy; √3 universal only for d=3 real",
    "R2 §2.2 depth-uniform Q1.15 bound <20/32768 and W8A8 <19/200 under explicit cap/arithmetic (R2:129); CrystalSpinor S_act≤√3 crest; R3 R_stick(q)=floor(1/(2(1-q))) (PP_F:7); math0#339 ContractingMemory 301 theorems.",
    "We established rigorous residual/rounding bounds, but did not tie them to the peer's undefined fp_loss statistic or a measured contraction L on a real trained LM.",
    "P1", ["Foundation-0/math0", "SiliQuant", "CrystalSpinor-1"],
    "Measure L_i and ε_i on a real trained loop and certify uniform residual→fixed-point distance on an invariant region.")

add("G04", "gdp_wy_algebra", "Timed impulses coherence C(t), observability rank sin(ωΔ)≠0, SU(2) kicks & EIM-1/horology phasors",
    P, [f"{REC}:140-157", f"{FULL}:133-157", f"{FIND}:18-19", f"{R1}:160-178"],
    "ż=(−γ+iω)z+Σa_j e^{iφ_j}δ(t−t_j), w_j=a_j e^{−γ(t−t_j)}, C=|Σw_j e^{i(φ_j−ωt_j)}|/Σw_j; rank 2 iff sin(ωΔ)≠0; G=−γI−iωσ_z/2, U_j=exp[−iθ(cosφ σ_x+sinφ σ_y)/2]; EIM-1 τ=8ℓ+d (1,038/20,640 slots); Airy (a+ib)(a−ib)=a²+b²",
    "aligned C=1.0000 vs staggered 0.0200; off-grid det 0.9043 vs aliased 1.18e-16; Breguet N⁻¹Σe^{2πikj/N}=1_{N|k}; 90.04% zero relu² anchor",
    "oracle_lpi341.py 10/10×3; EIM1_PORTAL_EXCAVATION.md; math0#? Householder-WY/escapement Lean (OPUS56_HOUSEHOLDER_WY_ESCAPEMENT_RECEIPT.md); kernels#44 LOP3 quadrature; R4 Track E 4-bin quadrature (PP_F:15).",
    "Exact synthetic algebra witnesses, but KG-341-C's ≥5 pp phase-sensitive gain over timestamp-only baseline on real held-out jitter/order tasks never run; LOP3 throughput gate >1.2× failed (LOP3_MU4_RTX3080_PR_RECEIPT.md:3).",
    "P1", ["SiliKernels/SiliSense", "Weft", "OptiFab", "Aletheia"],
    "Beat timestamp-only baseline by ≥5 pp with positive paired interval on phase-sensitive held-out event traces.")

add("G05", "gdp_wy_algebra", "KG-341-A..F Stage-1 kill gates (6-fold falsification protocol)",
    P, [f"{REC}:186-195", f"{FULL}:181-188", f"{FIND}:22"],
    "KG-341-A real lowering, B complex identification, C phase, D stability/INT8, E views/utility, F Stage-1B 1.60 ms proposal / ≥3.3 emitted tokens/cycle",
    "FP64 ≤1e-11 / FP32 ≤1e-5 scaled L∞; ≥10% runtime or memory; C≥.90 & ≤.1 rad; ≤+.005 bpb W8A8 & 4x−1x paired 95% bound; ≥5 pp phase-sensitive gain",
    "KG-341-D partially exercised via L6 W8A8 +0.00010 bpb / q115 +0.00522 bpb and Dory Lyapunov diagnostic; KG-341-A/B/C/E/F not closed on peer-matched arms.",
    "Gates served as audit scaffolding; none of A/B/C/E/F has a complete pass packet.",
    "P0", ["Dory-2.0-4B", "CrystalSpinor-1", "SiliQuant", "Weft"],
    "Close at least KG-341-A and KG-341-D with fixed weights, common bytes and paired 95% bounds.")

# ---------- H. Our derived cross-pillar mechanisms (from peer leads) ----------
add("Q01", "derived_cross_pillar", "PCS-WY projective contractive spinor semigroup (H=I-(1-re^{iφ})uu*)",
    B, [f"{R1}:18-19", f"{DESIGN}:38-53", "CRYSTALSPINOR_KERNELS_PR_RECEIPT.md:1-16", "OPUS56_SPINOR_WY_HOPF_LLG_RECEIPT.md:3"],
    "Flagship Round-1 synthesis uniting GDP, DeltaProduct, unitary spinors, causal Ewald and escapement in β∈D(1,1); ρ_PCS(z_+)=2r²/((1+r²)+(1-r²)z_+)<1",
    "zero-CFL at x=3.0 (3.6→0.087288, 41.2× in 1 step); φ-decouple 1.11e-16; L_b=I+diag(β)strict_lower(U*U), det L_b≡1; fp64 seq-vs-chunk 4.86e-15, fp32 3.76e-6",
    "crystalspinor_model.py:209-389; INVARIANTS_RECEIPT.json 40/40 exact Q/Q[i]; kernels#45 Triton pcs_wy_scan_triton 86 numerical + 6 replay + 444 pole checks; weft#549 L6; Dory 68.7° exit avoided by IsometricExitHead κ=1.0.",
    "Derived (not peer's exact mechanism); Round 2 REVISE verdict: needs frozen transport, bounded chunks, cap-certified substep, explicit affine carry (R2:19, PP_F:8).",
    "P1", ["CrystalSpinor-1", "Dory-2.0-4B", "Weft"],
    "Cap-certified chunk rescaling and explicit affine carry under W8A8/Q1.15 at T=2048.")

add("Q02", "derived_cross_pillar", "R_stick(q)=floor(1/(2(1-q))) rounding sticking-floor & feedback rounding",
    B, [f"{R3}:90-99", f"{PP_F}:7", f"{PEEL1}:2", f"{L6REP}:108-115", f"{TX}:84949"],
    "Truncation gives finite H with radial drift; round-to-nearest creates sticking-floor dead zone turning workspace LSBs into unintended memory; residual feedback cancels it",
    "R_stick(q)=floor(1/(2(1-q))) (1..8 ULPs for q=1/2..15/16); live 11.46B eligible writes: feedback 0.3390% stuck beats q115_nearest 0.3732% on Δ1024 (-0.00190 bpb) and recall (+0.195 pp); L6 nearest 0.38494%, trunc 0.29946%, feedback 0.35455%",
    "math0#339 RoundingFloor/PairHorizon 301 theorems, 70,497 exact checks; Stage-1C E4/E5; L6 precision sweep (L6REP:108-115); Nanbeige W4A16 58 nearest-even vs 0 trunc Q1.15 R_stick hits (NANBEIGE43_RTX3080_RECEIPT.md:6).",
    "Our derived discovery, not a peer mechanism; L6 q115_truncate still violated 0.01 bpb / 0.5 pp tolerances (+0.01352 bpb, 0.781 pp), so no lossless strict-Q1.15 end-to-end claim on L6.",
    "P1", ["SiliQuant", "Weft", "CrystalSpinor-1"],
    "Drive residual-feedback rounding inside the recurrent state store across ≥1800 steps with 0 OOR and ≤0.005 bpb excess.")

add("Q03", "derived_cross_pillar", "SG-Hub v2 / rank-1 Schur-adapted Stiefel dock & posterior Schur scatter",
    P, [f"{R1}:20,50", f"{R2}:222-254", f"{R3}:22,101", f"{PP_F}:9", "OPUS56_TUSI_KASHI_SCHUR_STIEFEL_RECEIPT.md:3-30"],
    "Fix more/2.png Col4 Soma 256<d_hub bug; recover 100% of 1002001/2001 SNR at rank 1 via b=C^{-1}μ∝(1001,-1000); S*−S_Q*=(b−b_Q)ᵀC(b−b_Q)",
    "1002001/2001=500.75x; n≥384 for 99% retention @95% conf; streaming ΔR=(nw/(n+w))||f-f̄||²; B₂≤I_nats≤B₂/m₀",
    "math0#337 Stiefel/Loewner/Gain 131 theorems + 9,345 exact oracle checks; math0#339 ContractingMemory 301 theorems; Round 1–4 exact-Q oracles (6/222,940/130,878/2,264,237 predicates).",
    "Derived theoretical repair validated on exact finite witnesses; never deployed as a live multimodal hub with task-valid positive pairs (KG-341-E).",
    "P1", ["HoloSphere", "Aletheia", "SiliQuant"],
    "Deploy posterior Schur-adapted dock and pass KG-341-E (≥5 pp phase-sensitive gain, exact verified tokens).")

add("Q04", "derived_cross_pillar", "Contraction-horizon + repeater-feedback + idle-cycle group-code protected memory",
    B, [f"{R2}:8-15", f"{R3}:15-22", "peer_pingpong/FINDINGS.md:4-7", "OPUS56_CONTRACTING_MEMORY_LEAN_RECEIPT.md:3-30"],
    "|C|_min^aut=|Q/E_H|, H=min{j:d_j=0}, d_0=L,d_{j+1}=floor(q d_j); non-autonomous repeater K^{H+1}≥max_{|u|=H}|T_u(Q)|; idle decycling N_K(H+1)",
    "A8 delay+parity 5 protected bits → 1 at Q1.15; repeater 1/1/2 bits at n=12/16/25 (digital 13/17/26b still wins raw bits); N_2(9)=60<512 ⇒ order-64 D_32 needs ≥3 symbols; R_stick(4/5)=2, (15/16)=8",
    "math0#339 11 modules / 301 Lean theorems / 70,497 exact checks / 100% axiom audit; 4 exact-Q R1-R4 oracles 3× -I bit-exact; peer_pingpong/ROUND{1..4}_ORACLE_OUT.json.",
    "Formal/exact-Q bedrock, NOT yet a deployed neural module; digital FIFO still beats packed repeater on raw total bits (PP_F:5).",
    "P2", ["Weft", "CrystalSpinor-1", "Foundation-0/math0"],
    "Integrate protected-memory repeater into CrystalSpinor L6 or Weft rollback with exact delay-parity replay.")

add("Q05", "derived_cross_pillar", "LOP3 4-bin shadow quadrature & fixed-order ReLU² determinism",
    B, ["LOP3_MU4_RTX3080_PR_RECEIPT.md:3-14", f"{PP_F}:10,15", "peer_pingpong/FINDINGS.md:10,15"],
    "LOP3 0x10/20/80/40 passes phase logic (P=4 ideal 65536/961), 1-LSB truncated/shift rotors collapse; fixed-order tree vs warp atomicAdd relu² winner determinism",
    "kernels#44: 0 mismatches on 3,126+7,776 planes; W8 0/100 vs 99/100 changed winners fixed/atomic; fixed 166.912 µs vs atomic 14.288 µs; p50 throughput ratios 1.000/1.032/1.017 (FAIL >1.2×), p95 overhead 0.000000%/0.000000%/0.925920% (PASS <1%)",
    "kernels#44 shipped; 134,608 CPU checks ×3 -I, SHA256SUMS 7/7; math0#? Gray LOP3 phase logic in R3/R4 oracles.",
    "Determinism and parity verified, but throughput gate FAILED (≤1.032× vs required >1.2×); shadow observer not integrated into FP16 acquisition/export.",
    "P2", ["SiliKernels/SiliSense", "Weft"],
    "Optimize shadow quadrature above 1.2× p50 without exceeding 1% p95 overhead.")

add("Q06", "derived_cross_pillar", "Fused Triton W4A16 GEMV/GEMM on Nanbeige4.3-3B DualLoop",
    B, ["NANBEIGE43_QUANT_PR_RECEIPT.md:3", "NANBEIGE43_TRITON_RTX3080_RECEIPT.md:3-14", "wave2_prep/NANBEIGE43_PREP_PLAN.md:3-6"],
    "Nanbeige4.3-3B 4,169,800,704 BF16 params, 22 shared physical layers run twice (44 logical KV slots, full Q/K RoPE base 1.2e8, GQA 48/8), W4A16 group-128 fused Triton GEMV",
    "6/6 gates PASS: decode 27.57 tok/s vs 1.92 (14.36×), prefill 1152.71 tok/s, peak NVML 5.333 GiB vs 5.552 GiB, 8K passkey 729184 exact, 0 B teardown; quant#216 7 files 6/6 SHA256SUMS; pass drift 6.593060; Q1.15 R_stick 58 nearest-even / 0 trunc",
    "wave2_prep/triton_w4a16_gemv.py, run_nanbeige43_rtx3080.py, quant#216; upstream DualLoop/DFlash2 drafter (872,445,184 params, taps [1,10,22,32,40]) inventoried but NOT integrated.",
    "Inference/quantization built and verified, but zero peer contraction/fixed-point/Ewald/SIGReg mechanism was applied to Nanbeige's DualLoop training; it still uses full RoPE + RMSNorm.",
    "P0", ["Nanbeige4.3-3B", "SiliQuant", "Dory-2.0-4B"],
    "Apply L_fixpt_align + Causal O(1) Ewald or good-view SIGReg to DualLoop second pass at ≤5.33 GiB.")

# de-duplicate any accidental empty strings
for x in M:
    for k,v in list(x.items()):
        if isinstance(v, str) and " if False else " in v:
            raise ValueError("bad f-string literal in " + x["id"] + " " + k)

counts = dict(Counter(x["status"] for x in M))
doc = {
    "schema": "PEER1224_MECHANISMS_INVENTORY/v1",
    "generated_by": "Stage 2A-Text retroactive corpus & transcript diff (CPU-only, ZERO GPU, ZERO Lean, READ-ONLY sources)",
    "date": "2026-12-25",
    "primary_sources": {
        "peer_images": "[REDACTED_SECRET:unix_home_path]/Documents/aletheia/share/12-24/ (7 images)",
        "verbatim_transcription": "peer_pingpong/PEER_IMAGES_VERBATIM.md:1-171",
        "excavation_receipts": ["PEER_LPI341_EXCAVATION_RECEIPT.md", "PEER_LPI341_ZENODO_ARXIV_EXCAVATION.md", "peer_lpi341_excavation/FINDINGS.md"],
        "zenodo_18109461": "peer_lpi341_excavation/raw/zenodo_pdf.txt (+ zenodo.json/datacite.json/zenodo_files)",
        "arxiv_2610_39302v1": ["peer_lpi341_excavation/raw/arxiv_full_text.txt", "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/ml_wave_dec20/txt_2610.39302.txt", "ingest/arxiv_2610.39302.json"],
        "pingpong": ["peer_pingpong/ROUND1_NEON_XHIGH.md", "ROUND2_ASTRA_ULTRA.md", "ROUND3_NEON_XHIGH.md", "ROUND4_ASTRA_ULTRA_FINAL.md", "FINDINGS.md"],
        "transcripts": [TX + " (transcript.jsonl + transcript_full.jsonl)", "retro_peer1224/transcript_keyword_hits.jsonl"],
        "implementation_receipts": ["DORY2_LYAP_AND_SU2_LLG_REPORT.md", "dory2_lyap_su2_probe/FINDINGS.md", "DORY2_STAGE1B_REPORT.md", "crystalspinor_v0/CRYSTALSPINOR_V0_DESIGN.md", "crystalspinor_v0/CRYSTALSPINOR_L6_SPLIT_REPORT.md", "wave2_prep/NANBEIGE43_RTX3080_RECEIPT.md", "CRYSTALSPINOR_KERNELS_PR_RECEIPT.md", "LOP3_MU4_RTX3080_PR_RECEIPT.md", "NANBEIGE43_QUANT_PR_RECEIPT.md", "CRYSTALSPINOR_WEFT_PR_RECEIPT.md", "DORY_STAGE1B_PR_SHIP_RECEIPT.md", "OPUS56_TUSI_KASHI_SCHUR_STIEFEL_RECEIPT.md", "OPUS56_SPINOR_WY_HOPF_LLG_RECEIPT.md", "OPUS56_CONTRACTING_MEMORY_LEAN_RECEIPT.md"]
    },
    "status_definitions": {
        B: "Implemented and tested in our own artifacts (exact-Q oracle, CPU/GPU benchmark, or shipped PR) with measured numbers.",
        P: "We used a simplified/different proxy or verified only the algebra/theory, omitting the peer's exact operator, protocol, or empirical gate.",
        U: "Mentioned in paper/Zenodo/images/pingpong/transcript but NEVER tested or prototyped in our artifacts."
    },
    "status_counts": counts,
    "total_mechanisms": len(M),
    "mechanisms": M
}
p = os.path.join(OUT, "PEER1224_MECHANISMS_INVENTORY.json")
with open(p, "w", encoding="utf-8") as f:
    json.dump(doc, f, ensure_ascii=False, indent=2)
print(json.dumps({"total": len(M), "counts": counts, "bytes": os.path.getsize(p)}, indent=2))
