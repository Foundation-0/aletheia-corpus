# FINDINGS: ML Re-Entry Braid Synthesis (2026-12-18, H4-clean, zero Claude)

## Law-5 Exact-Operator Audit (A=Model Specializer, B=Inkling Base/Post pair, C=SilInkling stack, D=pure math)

**GENUINE_EXACT_OPERATOR (11):**
- A↔C: Auditor/receipt-check ≡ Aletheia audit-check; autorater calibration ≡ mutate; conjunctive pass ≡ fail-closed; group-disjoint split ≡ contamination control; APO ≡ zeroth-order search
- B↔C: byte-aligned ΔW=W_post−W_base (1,244 tensors, identical offsets) ≡ transverse-interp; ΔW ≡ P537 tr(L_ws ΔW G_b ΔW^T); loop controllers ≡ SilInkling-3.0 edit target; native NVFP4 ≡ SiliQuant QAT; router USWS ≡ Schur block coupling; base-is-distilled ≡ diff confound
- C↔D: PC-WSC (H+aI)⁻¹=(1/a)(I+(1/a)H)⁻¹=λ(I+λS)⁻¹ ≡ Faddeev-LeVerrier O(Nd²) resolvent

**PROPOSED_BRAID (13):** PC-WSC cut-rank certifies LoRA survival; P537 predicts MS stall taxonomy; transverse geodesic generalizes binary retention; loop-controller-only specialization (0.25% params); atlas-lean#41883 Hadamard tails on native-NVFP4 weights; CKA loop-pass decay; FL resolvent for inter-pass gates; quotient-LP/Delsarte certifies SGQ4 orthogonality; Schur inertia decomposes P537; Krein-PT classifies H_a definiteness; deterministic receipts replace LLM autoraters; weight-space retention via byte-aligned pair; quotient-LP/Farkas for claim certification

**SURFACE_REJECTED (6):** MS "packing"≠covering geometry; MS "preconditions"≠whitening; MS spectral≠FL/Schur/Krein/tropical; expert pruning≠Newton polygon; RoPE bias factoring≠tropical valuation; MS↔math zero occurrence

## SOP-27 Future-Back Unlock
**ΔW-First White-Box Specialization Primitive:** byte-aligned (W_base,W_post) + FL/Schur spectral decomposition + Hadamard tail bounds + deterministic receipts → specialize only control-plane tensors guided by ΔW map (not blind 18-config sweep); quantize ΔW-aware (not static FormA); interpret base-anchored (not unanchored); audit deterministically (not same-family LLM judges).

## Stage-2 Experiments (ranked by EV/cost)

| # | Experiment | Tier | Cost | Kill gate |
|---|-----------|------|------|-----------|
| 1 | 1,244-tensor mmap ΔW diff + P537/PC-WSC decomposition | T1 $0 CPU | 2–4h | ΔW uniform across tensor classes (Wilcoxon p>0.01) → kill control-plane concentration |
| 2 | atlas-lean#41883 Hadamard Gaussian tails on native-NVFP4 vs post-hoc | T1 $0 CPU | 1–2h | KS p>0.05 → QAT doesn't reshape distributions |
| 3 | Deterministic-receipt vs LLM-autorater auditor prototype | T1 $0 CPU+8GiB | 2–4h | Deterministic ≥90% detection, ≤5% false veto → LLM auditor unnecessary |
| 4 | Loop-controller-only specialization on Base (56 MiB, 0.25% params) | T2 cloud $20–50 | PI sign-off | >5pp gap vs full LoRA on 2048-token reasoning → kill |

**Next action:** Exp 1 — download Base 18.18 GiB shard, mmap diff all 1,244 tensors. $0, CPU-only. Everything else depends on or runs parallel to it.
