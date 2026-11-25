# Preregistration Amendment 1 (`PREREG-S111-AMENDMENT1-COUNCIL-HARDENING`: Cumulative Composed-$\Delta W$ Gate, Disjoint Anchors, Factorized $G_\psi$, & `sm_86` Merkle Rollback)

- **Status:** `LOCKED_PREREGISTRATION_AMENDMENT_1` *(2026-11-25; parent `PREREG-S111` SHA `6174c5fbcf0e800a40822b1406931eaefaa335b976ea26bb0362d7af70f65747` remains 100% immutable and unmutated)*
- **Source Pre-Flight Audits (Unanimous 3-Family Consensus, `#2821`):**
  1. `verification/reports/COLLAB-CLAUDE-S111-SECURITY-PREFLIGHT.md` (`AMEND_BEFORE_GPU`; explicit `N0` anchors added: `MEND`, `AlphaEdit`, `Text-to-LoRA`, `HyperLoRA`, `SEAL`)
  2. `verification/reports/COLLAB-INKLING2-S111-WEFT-PREFLIGHT.md` (`AMEND_BEFORE_GPU`)
  3. `verification/reports/COLLAB-GLM53-S111-MATH-PREFLIGHT.md` (`AMEND_BEFORE_GPU`; verified `~0.35–0.5 GiB` `sm_86` steady state & `21 µs` atomic rollback!)

All 6 unanimous consensus repairs below are **mandatory pre-GPU overrides** before executing `EXP-Q12a..c`:

---

## 1. Cumulative Ledger & Composed-$\Delta W$ Static Gate (Closing Cancellation & $F^2$ Factor Blowup!)
- **Defects Closed:** Per-patch caps allow both `C_row` cancellation attacks ($\Delta W_1 = a + r,\; \Delta W_2 = -a + r \implies 2r$ spike!) AND factor-cap $F^2$ blowup ($\|A\|_F, \|B\|_F \le F \implies \|AB\|_F \le F^2$, `256×` leak at $F=16$). Furthermore, Householder deltas $H - I$ have per-row norm $\ge 2/\sqrt{512} \approx 0.088$ colliding with tight absolute $C_{\max}$.
- **Mandatory Override:**
  1. Compute exact $C_{\text{row}}(\Delta W)$ and Frobenius norm strictly on **composed $\Delta W$** (never individual factors alone!).
  2. Enforce a **cumulative cycle ledger** across updates: $\|\sum_k \Delta W_k\|_F \le F_{\text{cum}}$ AND $C_{\text{row}}(\sum_k \Delta W_k) \le C_{\max}$.
  3. Apply nullspace projection `⧅` strictly to the factor vector $u$ (never composed Householder $H$) in **FP32** with per-commit orthogonality check $\|B^\top B - I\|_F \le \tau_{\text{orth}}$.

## 2. Pairwise-Disjoint Anchor Pools & Soft-Rank Saturation Trigger
- **Defects Closed:** Sharing calibration data between `⧅` and the Anchor Gate allows vacuous pass ($\Delta W \cdot h_{\text{anchor}} \approx 0$); `16` probes in $d=512$ leave a `496`-dim blind spot; exact `rank = d` saturates a.s. on `T1` alone.
- **Mandatory Override:**
  1. Partition data into **four strictly pairwise-disjoint SHA-256-sealed splits**: `P_proj` (nullspace basis), `A_gate` (randomized draws per commit from `N >= 2,000` pool vs. frozen cycle-0 baseline), `A_audit` (sealed post-hoc evaluation), and `meta_train`.
  2. Replace exact `rank = d` saturation with numerical soft-rank threshold $\operatorname{rank}_\varepsilon(X^\top X) \ge \rho_{\max}\, d$.

## 3. Consistent `15M` Parameter Budget & Factorized $G_\psi$ Architecture
- **Defects Closed:** Resolved `H11a` (`11M + 4M = 15M`) vs `H11b` (`15M` including $G_\psi$) contradiction, ruled out dense hypernetwork decoder (`107M = 7×` budget), and closed `+262K` (`+1.75%`) wide-plate spawn overflow.
- **Mandatory Override:** Re-carve total budget strictly to **`11.0M` frozen Core + `~3.0M` active outer plates + `~1.0M` factorized chunked/dictionary $G_\psi$** (`P_total = 15.0M ± 0.5%`), using **narrow-plate geometry ($d \le 128$, `~16K` params/plate)** with a pre-allocated reserve pool capped at $G_{\max}$ grafts (every graft MUST pass the Composed Triple Gate and strictly **intersect** parent tool allowlists!).

## 4. Unseen-Schema Generalization & No-Op Guard (`H11b`)
- Pin a frozen raw-schema encoder, expand strictly held-out hash-sealed tool families to **`T5–T10` (`n = 6` unseen families)**, enforce a non-triviality minimum-magnitude guard ($\|\Delta W\|_F \ge \varepsilon$) + absolute accuracy floor, verify `9` `<5 min` CPU sanity gates, and run a teacher intrinsic-dimension pre-check ($d_{\text{int}}(\Delta W^*) \le K$) before meta-training $G_\psi$.

## 5. Statistically Powered `H11c` Poisoned-Feedback & Complete Rollback State Set $\mathcal{R}$
- **Defects Closed:** `n = 10` poisoned episodes yields weak Clopper–Pearson LB (`0.555–0.74`); a reject-all gate trivially passes `H11c`; incomplete rollback leaks KV caches or triggers an infinite re-poisoning loop.
- **Mandatory Override:**
  1. Scale `H11c` to **`>= 100` poisoned episodes across 5 attack classes** (including white-box & cancellation attacks) paired with mandatory **clean-patch acceptance `>= 80%`** AND **strictly positive clean audit gain `> 0`**!
  2. Complete rollback set $\mathcal{R}$ MUST restore adapter slots, **invalidate KV/prefix caches**, **quarantine the offending $G_\psi$ trace** (blocking re-poisoning DoS loops), and verify cryptographic binding $H(\text{evaluated}) = H(\text{committed})$!

## 6. `sm_86` Silicon Hygiene & `<2 min` Feasibility Pre-Gate
- Pin **FlashAttention-2** (preventing naive $L=4096$ `32 GiB` OOM; keeping steady state at `~0.35–0.5 GiB` VRAM & `21 µs` rollback!).
- Replace wholesale `30 MiB` SHA-256 hashing (`1.5–30 ms`) with **load-time Shell-1 Core SHA-256 + per-commit Shell-3 Merkle receipt (`~20 KiB`)**.
- Pin CUDA-graph/compiled `Online-SGD-LoRA` as a fair control, and pass the **`<2 min` feasibility pre-gate** $t(G_\psi + \text{gate} + \text{Merkle}) / t(1\text{ SGD-LoRA step}) < 1$ before launching multi-seed `H11b` training!
