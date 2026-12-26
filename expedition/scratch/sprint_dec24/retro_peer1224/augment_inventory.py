#!/usr/bin/env python3
"""Extend PEER1224_MECHANISMS_INVENTORY.json with explicit vision-coded M1..M32 gaps."""
import json, os
from collections import Counter

OUT = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_peer1224"
P = os.path.join(OUT, "PEER1224_MECHANISMS_INVENTORY.json")
doc = json.load(open(P, encoding="utf-8"))
M = doc["mechanisms"]
have = {x["id"] for x in M}
B = "BUILT_AND_VERIFIED"
Q = "PARTIALLY_USED_WATERED_DOWN"
U = "COMPLETELY_UNEXTRACTED_OR_DROPPED"
IMG = "peer_pingpong/PEER_IMAGES_VERBATIM.md"
VIS = "retro_peer1224/RAW_IMAGES_HIGHRES_FORENSIC_TRANSCRIPT.md"
TX = "[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/e0430754-5639-4194-91e2-3172eb96863c/.system_generated/logs/transcript_full.jsonl"

def add(mid, family, name, status, sources, claim, math, ours, gap, priority, targets, falsifier, vision_code):
    assert mid not in have
    M.append(dict(id=mid, family=family, name=name, status=status,
                  source_refs=sources, verbatim_claim=claim, exact_math_or_numbers=math,
                  our_implementation=ours, gap_or_watering_down=gap,
                  stage2b_priority=priority, transfer_targets=targets, falsifier=falsifier,
                  vision_code=vision_code))

add("V01", "peer_silc_LPI340", "Muon × SU(2) outlier-suppression interaction",
    U, [f"{IMG}:31-35,49", f"{VIS}:65-71", f"{TX}:84040"],
    "M1-Muon StandardGPT S_act=47.98, ΔW8A8@4x=+0.0304 vs M3 SU(2)+Glial S_act=2.62, ΔW8A8@4x=+0.0053; M3 Muon cuts 4x drift 3.5x vs M3-AdamW",
    "47.98/22.94=2.092x Muon outlier blowup on StandardGPT; 0.0304/0.0148=2.054x W8A8 loss; on M3 S_act unchanged 2.62 while drift +0.0028→+0.0008",
    "Muon never run on CrystalSpinor-0/1, Dory probe or Nanbeige; all arms use AdamW.",
    "Completely untested optimizer × manifold interaction; potential cure for seed-303 grokking and activation tails.",
    "P1", ["CrystalSpinor-1", "Dory-2.0-4B", "SiliQuant"],
    "Muon on (S²)^m/SU(2) must keep S_act ≤1.15x AdamW and reduce 4x drift ≥3x.", "M1")

add("V02", "peer_silc_LPI340", "4x NTK-aware RoPE extrapolation control",
    U, [f"{IMG}:29-35,48", f"{VIS}:72", "crystalspinor_v0/CRYSTALSPINOR_L6_SPLIT_REPORT.md:17"],
    "M1-Muon 4x NTK = 2.580 vs unscaled 4.405; M3 = 2.109 beats NTK-scaled RoPE by -0.471 bpb at 0.50x params",
    "NTK-RoPE 4x(1024) 2.580; M3 2.109; Δ=-0.471 bpb; 425K vs 845K params",
    "L3 RoPE control in CRYSTALSPINOR_L6_SPLIT_REPORT.md:17 is unscaled RoPE only (3.8416 bpb @1024); zero NTK-scaled baseline anywhere.",
    "Leaves the strongest reviewer objection open: peer's zero-RoPE win was never compared against properly NTK-scaled RoPE in our suite.",
    "P1", ["CrystalSpinor-1", "Dory-2.0-4B", "Nanbeige4.3-3B"],
    "Add matched-param 4x NTK-RoPE arm; zero-Norm/SU(2) must still beat it at equal FLOPs.", "M2")

add("V03", "peer_silc_LPI340", "Exact iso-FLOP training parity (240.00 ± 0.03 TFLOPs, 3 seeds)",
    U, [f"{IMG}:28", f"{VIS}:74", "crystalspinor_v0/CRYSTALSPINOR_L6_SPLIT_REPORT.md:9"],
    "Raw Byte-Level WikiText-2 (V=256 | 3 seeds | Exact 240.00 ± 0.03 TFLOPs)",
    "240.00 ± 0.03 TFLOPs; 3 seeds; 425K params; 1x(256)=2.108 / 4x(1024)=2.109 bpb",
    "CrystalSpinor L6 matched update steps (1,200 updates × 3 seeds, 29,491,200 tokens/arm), not iso-FLOP; L3/L4/L6 tok/s differ 300,440 / 183,667 / 143,625.",
    "Step-matched comparison under-trains slower K-looped arms relative to iso-FLOP peer protocol; no 240 TFLOP parity replication.",
    "P1", ["CrystalSpinor-1", "Dory-2.0-4B"],
    "Re-run all arms at identical measured TFLOPs and 3 seeds; verify reported bpb ordering survives.", "M4")

add("V04", "peer_silc_LPI340", "SympLLG + BoundedLLG + RK-B (K=6→8) exact Exp-01c gain",
    Q, [f"{IMG}:37,44", f"{VIS}:75", "DORY2_LYAP_AND_SU2_LLG_REPORT.md:21,87-88"],
    "SU(2)-BoundedLLG + SympLLG 100.00% ID / 71.75% (Q15) OOD / 52.2% Depth-10; RK-B K=6->8 λ_L=-0.183, 88.2% kick recovery; +5.0 pp Depth-10 over SU(2)-Overdamped-FixPt",
    "101.5K params / 198.3 KB Q1.15; 52.2% vs 47.2% Depth-10 (+5.0 pp) at equal params",
    "Task A SU(2)-BoundedLLG+SympLLG 93.86K: 69.98% ID / 31.13% OOD / 26.94% Depth-10, λ(6→8)=-0.048, +9.1% recovery, CFL flip to +0.158 at dt=0.7,H=3.0 (LYAP:21,87,90).",
    "Symplectic LLG integrator + bounded torque + RK-B extrapolation not implemented; our toy score is far below peer's; explicit CFL boundary exposed.",
    "P0", ["CrystalSpinor-1", "Foundation-0/math0", "Dory-2.0-4B"],
    "Implement symplectic bounded-torque LLG integrator with cap-certified CFL and hit ≥70% OOD / ≥50% Depth-10 in Q1.15.", "M5")

add("V05", "peer_silc_LPI340", "Weight-tied LoopedGPT (K=6) 416K control isolation",
    U, [f"{IMG}:33", f"{VIS}:76", "DORY2_LYAP_AND_SU2_LLG_REPORT.md:81-88"],
    "M2 LoopedGPT (K=6) 416K: 2.011→4.267, drift +2.256, λ_L=+0.087, S_act=24.94, ΔW8A8@4x=+0.0043",
    "416K vs M3 425K; weight-tying alone drops λ_L +0.616→+0.087 and W8A8 +0.0148→+0.0043 yet keeps +2.256 drift",
    "No weight-tied LoopedGPT K=4/6 control in CrystalSpinor-0/1; L3 RoPE is non-looped and L4/L6 are SU(2) arms.",
    "Cannot decompose how much of the peer gain is weight-tying vs SU(2)+Glial+Ewald.",
    "P1", ["CrystalSpinor-1"],
    "Run matched 425K weight-tied LoopedGPT K=6 and compare drift, λ_L, S_act and W8A8.", "M6")

add("V06", "peer_images_1_4", "Complex pole (ω,γ) vs real LLG (α,γ) parameter-semantics collision",
    Q, [f"{IMG}:58,61", f"{VIS}:94", "peer_pingpong/ROUND4_ASTRA_ULTRA_FINAL.md:31"],
    "without losing the complex values! Now we have omega and gamma ... forcing complex (ω,γ) spinor dynamics onto a flat real vector space",
    "complex pole s=-γ_damp+iω vs LLG γ_prec/α_Gilbert vs Zenodo Lorentz γ_L; notation ledger in ROUND4_ASTRA_ULTRA_FINAL.md:31",
    "CrystalSpinor uses real-Bloch (α,γ) LLG and dropped complex quadrature in Ewald bank; notation disambiguated in ROUND4 ledger, PCS-WY carries complex β.",
    "Exact complex (ω,γ) spinor recurrence with dual frequency/damping channels never instantiated in a trained LM.",
    "P0", ["CrystalSpinor-1", "Foundation-0/math0"],
    "Instantiate distinct complex ω (transport phase) and γ (damping) channels and beat real (α,γ) twin at matched params.", "M8")

add("V07", "peer_images_2", "SNN inversion principle: timed pulses require underdamped resonant field",
    Q, [f"{IMG}:74-76", f"{VIS}:115", "DORY2_LYAP_AND_SU2_LLG_REPORT.md:107,120"],
    "Why Timed Pulses Require a Resonant Spinor Field (The Escapement / Pulsed-NMR Law); SNN got it backwards with overdamped/leaky real integrators",
    "overdamped v̇=-γv+Σδ(t-t_j) collapses timing to firing rate; underdamped ω≠0 makes φ_j-ωt_j select constructive/destructive interference",
    "Dory 90.04% zero relu² sparsity anchor + synthetic coherence oracle (C=1.0000 aligned vs 0.0200 staggered) + EIM-1/LOP3 quadrature witnesses; no ML layer built.",
    "Zero event-timed pulsed activation or escapement-gated layer inside CrystalSpinor/Nanbeige/Dory; only synthetic algebra.",
    "P0", ["SiliKernels/SiliSense", "Dory-2.0-4B", "CrystalSpinor-1"],
    "Build escapement-gated sparse relu² pulse layer beating timestamp-only and count-only baselines by ≥5 pp.", "M9")

add("V08", "peer_images_3", "Complex Hermitian ket-bra Ewald state with carrier demodulation",
    Q, [f"{IMG}:87", f"{VIS}:129", "DORY2_LYAP_AND_SU2_LLG_REPORT.md:107,120"],
    "Σ_j |v_j⟩⟨k_j|q_i⟩ = (Σ_j |v_j⟩⟨k_j|)|q_i⟩ (complex Dirac bra-ket)",
    "M_t=Σ_{j≤t} e^{-γ(t-t_j)} |v_j⟩⟨k_j e^{-iωt_j}| ∈ ℂ^{d_v×d_k}; y_t=M_t|q_t e^{-iωt}⟩",
    "CPU oracle ket-bra residual 3.55e-15; our CrystalSpinor Ewald kernel `ewald_delta_triton` is strictly real ℝ^{d_v×d_k}, forcing A⊕B channel split in L6 (L6REP:59).",
    "Complex Hermitian lift and carrier-demodulated key/query phase transport never tested; real Ewald collided with SO(3)/SU(2) precession.",
    "P0", ["CrystalSpinor-1", "Dory-2.0-4B", "Weft"],
    "Complex Hermitian Ewald must beat matched real L6 on both T=256 bpb (<2.76) and T2/T3 (>95%, 3/3 seeds).", "M11")

add("V09", "peer_images_4", "Genuine negative 4× length drift (-0.0331 bpb) on TinyStories",
    U, [f"{IMG}:107,149-151", f"{VIS}:169"],
    "Val 1×/4× bpb 0.816/0.783 (NEW better, -0.0331 negative drift); Test 4× PPL 8.17 / 0.773 bpb",
    "-0.0331 bpb from T=128→512; test 4× bpb=0.773; pairwise llg 0.823/0.790",
    "No negative long-context drift benchmark in our corpus; L6 Δ1024=+0.00210 bpb, Task B Causal Ewald drift +0.0078 bpb (LYAP:98).",
    "Strictly improving long-context utilization never observed; only near-zero drift.",
    "P1", ["CrystalSpinor-1", "Dory-2.0-4B"],
    "Match -0.0331 bpb 4x negative drift on 81.92M-token TinyStories with equal bytes/tokenizer.", "M15")

add("V10", "peer_images_4", "K=6→8→12→16 test-time depth extrapolation wall (9.40→17.02 PPL)",
    U, [f"{IMG}:110,163", f"{VIS}:163", "DORY2_LYAP_AND_SU2_LLG_REPORT.md:33-39"],
    "K-Extrapolation (K=6→8→12→16 PPL): 9.40 → 9.59 → 11.73 → 17.02 (NEW −8.47 PPL better at K=16 vs 25.49)",
    "+81% PPL blowup K=6→16 even for associative Householder-WY; fp_loss=0.0115",
    "Our depth sweeps: Dory k=1..8 blows up (native +30.0% to 13.89; extrapolated_both 269,681 PPL) and CrystalSpinor T3 K=8/12 fixed K=4 training (L6REP:39).",
    "No K=6/8/12/16 paired depth wall benchmark; no fp_loss lever.",
    "P0", ["Dory-2.0-4B", "CrystalSpinor-1"],
    "Train K=6, sweep K=6/8/12/16, beat 17.02 PPL at K=16 with monotone or bounded drift.", "M16")

add("V11", "peer_images_4", "Exact √3 Bloch-sphere crest ceiling proof for 1.732× outlier metric",
    Q, [f"{IMG}:114,156", f"{VIS}:162", "DORY2_LYAP_AND_SU2_LLG_REPORT.md:106"],
    "Outliers 1.732× / W8A8 INT8 Δ bpb +0.0002 (pairwise) / +0.0004 (associative); both lossless",
    "1.732× = √3 exactly; for s∈S²⊂ℝ³, RMS(s)=1/√3 ⇒ max_i|s_i|/RMS(s) ≤ √3≈1.73205",
    "Our (S²)^m compact-sphere crest ceiling S_act≤√3=1.732049 is proved and measured (LYAP:106, L6REP:89), 0 OOR in 547,260,659,364 stores.",
    "Algebraic identity recovered (vision R3), but peer's S_act definition vs our S_act remains unaligned; 1.732 vs 2.62 discrepancy unresolved.",
    "P2", ["SiliQuant", "HoloSphere", "CrystalSpinor-1"],
    "Publish one common peak/RMS denominator and verify √3 ceiling on both S² and silc.png activation tensors.", "M17")

add("V12", "provenance_gap", "more/1.jpeg & more/2.png 100% absent from LPI-341 excavation + link DAG",
    U, [f"{VIS}:11,218,245", "PEER_LPI341_EXCAVATION_RECEIPT.md:107-117", "peer_pingpong/PEER_IMAGES_VERBATIM.md:118-171"],
    "PEER_LPI341_EXCAVATION_RECEIPT.md and peer_lpi341_excavation/ completely missed more/1.jpeg and more/2.png; peer_silc_lpi341/LINK_DAG.json 0 coverage",
    "52-file 5-bucket audit: 32 distinct mechanisms (M1-M32) + 6 pixel/arithmetic recoveries = 38 unextracted items",
    "Vision forensic pass (RAW_IMAGES_HIGHRES_FORENSIC_TRANSCRIPT.md) now transcribes all 7 images; LPI-341 receipts still omit more/ entirely.",
    "SOP-26 summary-of-summary compression loss documented; retroactive fix pending in LPI-341 corpus.",
    "P0", ["Aletheia", "Weft"],
    "Regenerate LPI-341 DAG with all 7 image nodes and enforce lossless_coverage_gate.py on downstream receipts.", "M18")

add("V13", "more1_othello", "1-ply value/energy evaluator amplification (57.8% → 80.0%, 72–0–18)",
    U, [f"{IMG}:138-141", f"{VIS}:220"],
    "8×8 Zero-Shot: 57.8% (0-ply policy) / 80.0% (72–0–18, 1-ply value!); 6×6 58.3%/57.8%; 90 paired-opening games/setting",
    "+22.2 pp from 0-ply policy to 1-ply value evaluator; 1,282 vs 108,418 params (85× smaller)",
    "No 1-step lookahead energy/value reranker in weft, Dory speculative rejection or CrystalSpinor.",
    "Completely unharvested inference-time amplification of a contracting energy model as a verifier.",
    "P1", ["Weft", "Dory-2.0-4B", "CrystalSpinor-1"],
    "Add 1-ply value reranker to Weft speculative draft selection; require ≥5 pp gain within 1.60 ms proposal budget.", "M20")

add("V14", "more1_othello", "Exact D4-S2-LLG parameter reverse-engineering (16=C, 511=2C²-1)",
    U, [f"{VIS}:14,208-214", "peer_pingpong/PEER_IMAGES_VERBATIM.md:131-134"],
    "1,282 - 1,266 = 16 = C (one learnable γ_c per spinor channel); 1,282 - 771 = 511 = 2·16² - 1 (W_ortho + W_diag 512 params → 1 scalar g₀)",
    "C=16, K=8, 3 seeds 42/43/44, depth-3 Zig minimax oracle; ConvResNet 108,418 params (84.57×)",
    "Vision forensic recovery only; no parameter-count audit or minimal-layout replication in our artifacts.",
    "Exact minimal architecture of the 85×/140× smaller physics model never reconstructed in code.",
    "P1", ["CrystalSpinor-1", "OptiFab"],
    "Reconstruct 1,282/1,266/771-param D4-S2-LLG arms and verify exact parameter deltas.", "M22")

add("V15", "provenance_gap", "Sub-peer provenance leads: pb-ai phase1-bench, @AUser0P, Hints_01.md, BENCHMARKS.md, DEVLOG.md",
    U, [f"{IMG}:125,138,147", f"{VIS}:18,223", f"{TX}:84202"],
    "pb-ai phase1-bench --seeds '42,43,44'; BENCHMARKS.md / DEVLOG.md / Hints_01.md; mirrors @AUser0P's note with a twist",
    "12,000 6×6 Othello positions, depth-3 Zig minimax oracle, RTX 4060; 3 seeds 42/43/44",
    "Never followed up, fetched or linked into the provenance graph; no pb-ai CLI or sub-peer repo identified.",
    "Unmined sub-peer chain that explicitly predicted the γ=0 static-vs-geometry twist.",
    "P2", ["Aletheia", "Cartography"],
    "Locate and index pb-ai/@AUser0P/Hints_01.md provenance; verify γ=0 prediction against our probe.", "M23")

add("V16", "more2_cortical_columns", "Stiefel transpose zero-training goal decoder Q_visᵀ s_intent",
    U, [f"{IMG}:169", f"{VIS}:247,316-322", "peer_pingpong/ROUND2_ASTRA_ULTRA.md:210-310"],
    "Goal decoder Q_visᵀ s_intent (turns text intention into visual goal!)",
    "Q_vis∈ℝ^{d_hub×1536} Stiefel (Q Qᵀ=I); Q_visᵀ is minimum-norm right inverse projecting out orthogonal nuisance complement",
    "SG-Hub v2 / math0#337 derived rank-1 Schur dock and tall-vs-wide distinction, but no live Qᵀ goal decoder built or tested.",
    "Zero-training cross-modal inverse decoding never implemented; wide-vs-tall nuisance-leak bound unproven.",
    "P1", ["HoloSphere", "Weft", "Aletheia"],
    "Prove Schur-weighted right-inverse error bound for Q_mᵀ and verify cross-modal goal reconstruction on ≥2 real modalities.", "M25")

add("V17", "more2_cortical_columns", "Counterfactual slot delta |ŝ_{t+1}^B - ŝ_{t+1}^{B\\A}| minting LinkType::Causal (D17) simplices",
    U, [f"{IMG}:169", f"{VIS}:13,248", "peer_pingpong/PEER_IMAGES_VERBATIM.md:169"],
    "Counterfactual slot delta |ŝ_{t+1}^B - ŝ_{t+1}^{B\\A}|; Mints physical LinkType::Causal simplices (D17)",
    "8–16 object slots; ablation of slot A and next-step divergence on slot B; high-res pixel correction: single vertical bars (not double norm)",
    "No Causal-JEPA, no object-slot rollout, no counterfactual-slot causal-edge discovery in weft/CliniSchur/OrbitSchur.",
    "Entire causal-discovery operator untouched; verbatim single-bar transcription corrected by vision pass.",
    "P1", ["Weft", "Aletheia", "HoloSphere"],
    "Implement 8–16 slot ablative delta causal-edge minting and validate on known-intervention trajectories.", "M26")

add("V18", "more2_cortical_columns", "Good-View JEPA trimmed multi-observation pairs for code (diff ↔ trace, recaption ↔ note)",
    U, [f"{IMG}:165", f"{VIS}:251,280", "PEER_LPI341_EXCAVATION_RECEIPT.md:86"],
    "109M Good-View JEPA (768d, 12L, 12H, head_dim=64); trained with trimmed multi-observation pairs (diff <-> trace, recaption <-> note)",
    "33M 384d identity anchor I_384 or Q_{384↔768}; 109M 768d 12L/12H head_dim=64",
    "arXiv 2610.39302v1 good-view theorem excavated (A01-A11), but zero code-diff/execution-trace or recaption/note pair dataset or training run.",
    "Direct instantiation of the highest-value PRH mechanism on engineering/code data completely unharvested.",
    "P0", ["Weft", "Aletheia", "HoloSphere", "Nanbeige4.3-3B"],
    "Train matched 109M/33M code good-view JEPA and check held-out Procrustes + ≥5 pp task gain over NTP control.", "M28")

add("V19", "more2_cortical_columns", "Unit-RMS [CLS; mean_patch] 1536d pooling + 8-frame video mean + vlJepaPredictor",
    U, [f"{IMG}:166", f"{VIS}:252,286"],
    "Unit-RMS [CLS ; mean_patch] (1536d) + 8-frame video mean + [N, 768] patch tap; Stiefel Q_vis + vlJepaPredictor regional probe",
    "ViT-B/32 or DINOv2-B/14 768d head_dim=64; 1536d = [768 CLS ; 768 mean_patch]; 8-frame video mean",
    "No zero-VLM visual indexing pipeline, no vlJepaPredictor regional probe, no 8-frame retrieval recipe.",
    "Concrete cross-modal pooling/probe recipe dropped with more/2.png.",
    "P2", ["HoloSphere", "Aletheia"],
    "Implement Unit-RMS 1536d pooling and verify zero-VLM video-from-photo-rotation retrieval vs DINOv2 baseline.", "M29")

add("V20", "more2_cortical_columns", "Audio-JEPA 128×T log-mel 16×16 patch machine hearing for hardware diagnostics",
    U, [f"{IMG}:167", f"{VIS}:253,287"],
    "Audio-JEPA ViT-S/B over 128×T log-mel spectrogram (16×16 patches, head_dim=64); detects fan whine, relay clicks, voice/environment shifts; reuses exact cerebro-infer ViT patch-gather kernels",
    "128×T log-mel, 16×16 patches, head_dim=64, Unit-RMS 768d/1536d, Stiefel Q_aud",
    "Passive Hardware MCP + SiliSense telemetry exists, but no audio encoder or log-mel patchification.",
    "Entire acoustic anomaly channel absent; kernel-reuse economy unexplored.",
    "P2", ["SiliSense", "SiliQuant"],
    "Add Audio-JEPA channel to SiliSense and beat thermal/PSI-only fault detection by ≥5 pp @1% FPR.", "M30")

add("V21", "more2_cortical_columns", "Motus 32–64 action-conditioned parallel GPU rollouts per tick (H-JEPA / V-JEPA 2.1)",
    U, [f"{IMG}:169", f"{VIS}:254,292"],
    "Causal-JEPA (8–16 object slots) + H-JEPA / V-JEPA 2.1 action-conditioned rollout predictor; simulates 32–64 motor trajectories per tick on GPU",
    "8–16 slots; 32–64 parallel rollouts/tick; Jetson Thor Tier 3",
    "No action-conditioned world-model rollout stack or motus planner in our corpus.",
    "Batched latent planning against Q_visᵀ goal decoder never prototyped.",
    "P2", ["Weft", "OptiFab"],
    "Prototype 32-trajectory batched slot rollout scoring against Q_visᵀ s_intent on a deterministic simulator.", "M31")

add("V22", "more2_cortical_columns", "Centering + Stiefel affine docking tuple (mu_src, mu_tgt, Q_m) & rectangular hub bridge",
    Q, [f"{IMG}:159-166", f"{VIS}:254", "OPUS56_TUSI_KASHI_SCHUR_STIEFEL_RECEIPT.md:3-30"],
    "docks into shared Platonic Hub via lightweight Stiefel matrix (mu_src, mu_tgt, Q_m); identity anchor I_384 or Q_{384↔768}",
    "h=Q_m(x_m-μ_src)+μ_tgt; Q_m Q_mᵀ=I for wide maps, QᵀQ=I for tall; Col4 256 < d_hub dimension bug",
    "SG-Hub v2 rank-1 Schur-adapted dock derived and Lean-formalized (Q03), catching Col4/Col2 dimensional bug; zero live affine docking deployment.",
    "Math formalized and bug caught, but centering tuple and rectangular bridge never run on real encoders.",
    "P1", ["HoloSphere", "Aletheia", "SiliQuant"],
    "Deploy SG-Hub v2 (μ_src, μ_tgt, Q_m) with task-valid same-state positives across ≥2 modalities.", "M32")

doc["status_counts"] = dict(Counter(x["status"] for x in M))
doc["total_mechanisms"] = len(M)
doc["augmented_by"] = "Stage 2A-Text vision crosswalk (RAW_IMAGES_HIGHRES_FORENSIC_TRANSCRIPT.md M1..M32 explicit coverage)"
doc["vision_crosswalk"] = {
    "M1": "V01", "M2": "V02", "M3": "P02+P07", "M4": "V03", "M5": "V04", "M6": "V05",
    "M7": "I01", "M8": "V06", "M9": "V07", "M10": "I02", "M11": "V08", "M12": "P05+I05",
    "M13": "P11+I05", "M14": "P11+I05", "M15": "V09", "M16": "V10", "M17": "V11",
    "M18": "V12", "M19": "M02", "M20": "V13", "M21": "M03", "M22": "V14", "M23": "V15",
    "M24": "M06", "M25": "V16", "M26": "V17", "M27": "M08", "M28": "V18", "M29": "V19",
    "M30": "V20", "M31": "V21", "M32": "V22"
}
with open(P, "w", encoding="utf-8") as f:
    json.dump(doc, f, ensure_ascii=False, indent=2)
print(json.dumps({"total": len(M), "counts": doc["status_counts"], "bytes": os.path.getsize(P)}, indent=2))
