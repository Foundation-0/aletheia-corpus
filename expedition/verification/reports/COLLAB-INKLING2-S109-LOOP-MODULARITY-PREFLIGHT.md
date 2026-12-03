# COLLAB-INKLING2-S109-LOOP-MODULARITY-PREFLIGHT — `PREREG-S109` Modularity, `CS-21`, & Loop Red-Team

- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/notes/sphere_pi_forces_2026_11_25/PREREG_S109_MINIMAL_MEDIUM_CORE_AND_TRANSLATOR.md`
- **Date (UTC):** `2026-11-25`
- **External Provenance:** `thinkingmachines/inkling-2-mini` via CommandCode CLI `1.93.3` (`--permission-mode plan`, read-only, zero model/harness identity in prompt)
- **Readiness Verdict:** **`REVISE_BEFORE_GPU`**

---

## Executive Summary

The architecture is directionally coherent, but `PREREG-S109` locks `H9a`–`H9c` without (1) any freeze / two-stage / stop-gradient protocol preventing end-to-end co-adaptation between the `4M` external converter and `11M` Core, (2) any fixed canonical chart $Q_0 \in O(d)$ preventing $O(d)$ basis drift / private latent dialects in the $S^{d-1}$ continuous residual, or (3) falsifiable anti-smuggling tests (`CS-21`). Do not proceed to RTX 3080 (`EXP-Q10a..c`) until these blocking gaps are closed.

---

## 1. Prioritized Findings (`PREREG_S109_MINIMAL_MEDIUM_CORE_AND_TRANSLATOR.md`)

| Severity | Finding | Lines |
|---|---|---|
| **BLOCKING** | **No freeze / two-stage / stop-gradient protocol for Arm D (`11M` Core + `4M` bridge):** joint training yields nonzero $\partial\mathcal{L}/\partial\theta_{\text{core}}$ and $\partial\mathcal{L}/\partial\theta_{\text{bridge}}$, allowing residual bypass shortcuts and private latent dialects that collapse the modular Core into an inseparable monolithic LM. | `L6-8, L47, L63-68` |
| **BLOCKING** | **No canonical-chart / $O(d)$ rotation control for $S^{d-1}$ continuous residual:** without a fixed canonical chart $Q_0 \in O(d)$, "swappable external converters without retraining Core weights" and round-trip swap invariance are undefined. | `L31, L47` |
| **BLOCKING** | **Missing falsifiable `CS-21` anti-smuggling controls:** bans "large external LLM" (`L13`) without requiring (a) randomized-Core converter ablation (proving the `4M` converter alone cannot solve Regime II), (b) frozen-Core cross-seed swap test (`seeds 42/137/2026`), or (c) zero-shot new-converter swap with zero Core updates. | `L13, L38, L63-68` |
| **HIGH** | **`H9a` metric mismatch & overstatement:** `gzip`/`zlib` bitstreams retain deterministic codec structure (headers, Huffman tables, back-references) rather than uniform i.i.d. bits, making "exponentially harder" unverifiable; comparing English next-token prediction vs compressed next-bit prediction lacks a shared raw-byte gauge. | `L29, L54-55` |
| **HIGH** | **Audit-decoder faithfulness circularity:** `>= 90%` faithfulness against "ground-truth symbolic derivation" (`L67`) is undefined for continuous $S^{d-1}$ intermediate states (`L31`) and risks grading post-hoc rationalization. | `L31, L67-68` |
| **HIGH** | **`H9b` Regime I exact-match & parser under-specified:** deterministic parser specification (`scry`/Horn clauses) and canonical `SYM-2P` normal-form equivalence for exact-match are missing. | `L46, L59-61` |
| **MEDIUM** | $G_3(\rho) = 1+\rho+\rho^2$ (`L21`) bounds single-pass noise, not cumulative $O(d)$ drift across $R$ passes; Regime I deterministic parser vs Regime II learned translator asymmetry (`L46`); audit-decoder `lm_head` parameters must be charged inside `P_total` (`L47, L67`). | `L21, L46, L47, L67` |

---

## 2. Steelmanned Modular Interface & `<5 Min` CPU Pre-Flight Kill Gates

- **Canonical Chart & Two-Stage Freeze:**
  $$x = (s_{\text{sym}},\; h_{\text{res}}), \quad h_{\text{res}} = Q_0^\top h^{(R)} \in S^{d-1} \text{ (fixed } Q_0 \in O(d)\text{)}$$
  $$\mathcal{L}_{\text{stage-1}}(\theta_{\text{bridge}};\, \theta_{\text{core}} \text{ frozen}), \qquad \mathcal{L}_{\text{stage-2}}(\theta_{\text{core}};\, \theta_{\text{bridge}} \text{ frozen + stop-grad})$$
- **5 Pre-Flight CPU Kill Gates:** (1) exact `P_core` + `P_ext` + audit-decoder `lm_head` param audit (`P_ext,in + P_ext,out <= 4M`, `P_total <= 15M ± 0.5%`); (2) randomized-Core converter-only ablation on 100 Regime II problems (fail if converter alone > 50% of Arm D); (3) frozen-Core cross-seed swap (`42/137/2026`); (4) zero-shot new-converter swap without Core updates; (5) held-out canonical round-trip invariance `||dec(enc(t)) - t||_2 <= eps` + symbolic `SYM-2P` reference audit.

**Readiness Verdict: `REVISE_BEFORE_GPU`.**
