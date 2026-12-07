# Studies: Clean-Room `Moissanite-Labs/heedle` Audit & Pure-$\mathbb{Z}/\mathbb{Q}$ Scaling Bridge (`Spaceship` $\times$ `Laya/VegaML` $\times$ `SiliQuant` / `AUDIT-097`) (`AUDIT-108R`)

Adds a self-contained, dual-family independently `VERIFIED` pure-Python-3-stdlib (`int`, `fractions.Fraction`, zero floats, zero `math.sqrt`, zero bare `assert`s) study at `studies/expedition-heedle-spaceship-laya-audit108r/`, with **zero edits to existing repository files** and **zero `.github/workflows/` changes**.

## Summary & Exact Context for `siliquant`

Bridges `Moissanite-Labs/heedle` (`main @ d5e42392`), `chuanqisun/spaceship#5 @ 7633dbee`, and `NandhaKishorM/laya` & `vegaml` directly into `siliquant`'s exact symmetric INT4 quantization-survival and collateral-zeroing regime (`AUDIT-097`) on a strictly add-only `studies/` path:

1. **Clean-Room Audit Catches on `Moissanite-Labs/heedle @ d5e42392` (`core.py` `49b2bf77...`, `draft.py` `498b9392...`, `hosts.py` `796af461...`, `protocol.md` `7c5e583d...`):**
   - **`HEEDLE-AUDIT-01` [MED] (`heedle/draft.py:156-159`):** `T1` tolerance `abs(tension - t) < 1e-6` disables `T1` globally near `0.7`, allowing `gesture="release"` (index `0`) at `tension=0.7` (`zone="knot"`, index `2`) instead of restricting tolerance strictly to adjacent `gesture="hold"` (index `1`). Closed in Pillar 4 (`check_t1_gesture_fixed`).
   - **`HEEDLE-AUDIT-02` [LOW] (`heedle/core.py:315-317`):** `shaft_move` divides by zero when `i >= rank()` (`lam[i] == 0.0`).
   - **`HEEDLE-AUDIT-03` [LOW] (`heedle/draft.py:68, 116-125, 166`):** `H4` accepts `cost: True` via Python `True == 1` (rescued downstream by `canonical_json`), `unpick` allows stray non-hashed fields, and `_close` accepts `bool`.
2. **Five Certified Pure-$\mathbb{Z}/\mathbb{Q}$ Pillars & `12` Dynamic Must-Fail Controls:**
   - **Pillar 1 (`Gauss-Newton` Shafts & Pinned Shed):** Exact $G = J^T J / (nm)$ eigenvalues `["4/1", "1/1", "1/4", "1/16"]`, monotone carry share $\rho \in \{1/4, 1/2, 1/1\}$, Pythagorean residual $t^2(1 - \rho) = 9/50$, Gram–Schmidt shed projection (`pin_leak_sq = "0/1"`, idempotent) + `2` controls (`ERR_HEDDLE_PIN_LEAK`, `ERR_TREADLE_SHARE_INVALID`).
   - **Pillar 2 (`hidden_move` Nullspace Refutation):** Pure-$\mathbb{Q}$ stealth move inside $\ker(J_{\text{known}})$ (`known_probe_ms = "0/1"`) vs. Zone-B blinded witness (`"4/1" > "1/4"`) + `2` controls (`ERR_STEALTH_MOVE_SNAPPED`, `ERR_SNAP_WITNESS_DOES_NOT_REFUTE`).
   - **Pillar 3 (`SiliQuant` / `AUDIT-097` Scaling Bridge):** Column-structured rank-1 preserves heddles (`rank1_gram_defect = "0/1"`, `heddle_leak_sq = "0/1"`) vs. entry-wise shattering (`"294/1"`, `"16/1"`, `ERR_PRUNING_SHATTERED_HEDDLE`); symmetric INT4 ($q_{\max}=7$, $\mathrm{ULP}=4$) cell-center survival (`3/4 ULP`) vs. interior half-ULP-tie erasure (`ERR_QUANT_MOVE_ERASED`) and spike collateral zeroing (`scale_ratio = "2/1"`, `3` unedited flips, `ERR_QUANT_COLLATERAL_FLIP`).
   - **Pillar 4 (`HEEDLE-V1:` Hash Chain & `tide/1` Contrast Floor):** Exact `pick -> snap -> unpick` replay (`remaining_budget = 22`), `heedle#6` `tide/1` exhaustive 4-pair contrast floor (`clean = "1/2"`, `breach = ["fg_accent", "bg_panel"]` `"7/20"`), + `3` controls (`ERR_PROTOCOL_CHAIN_OR_TAU`, `ERR_UNPICK_BUDGET_REFUND`, `ERR_T1_GESTURE_TOO_LIGHT`).
   - **Pillar 5 (`spaceship#5` -> Conformal -> Zone-B `snap`):** Closed-unmerged `spaceship#5 @ 7633dbee` circular same-vector realization limit -> disjoint-split conformal LAC (`n=9, alpha=1/5, rank=8, qhat="2/5"`) -> Zone-B `snap` escalation + `2` controls (`ERR_CIRCULAR_REALIZATION_CLAIM`, `ERR_CONFORMAL_ESCALATION_BYPASS`).

## Honest Scope, Offline Reproduction & Multi-Family Verification Receipts

- **Honest Novelty Standing (Law 4):** `N0` for all classical & upstream primitives (Gauss–Newton metric, Gram–Schmidt projection, symmetric INT4 RNE quantization, SHA-256 hash chains, split-conformal LAC, and pinned prior repositories `heedle`, `spaceship`, `laya`, `vegaml`, `siliquant`); `N1` (engineering/audit) strictly for the zero-float pure-$\mathbb{Z}/\mathbb{Q}$ unification oracle, fail-closed certificate validator, 12 dynamic must-fail controls, and clean-room `heedle` catches (`HEEDLE-AUDIT-01..03`).
- **Offline Reproduction (Python 3 Stdlib Only, 4-Mode Isolated `-I` R4 Bit-Identical `07da9839...`):**
  ```bash
  cd studies/expedition-heedle-spaceship-laya-audit108r
  python3 -I -B -W error heedle_spaceship_certifier.py --check heedle_spaceship_certificate.json
  for flags in "-I -B" "-I -O -B" "-I -B -W error" "-I -O -B -W error"; do
    python3 $flags heedle_spaceship_certifier.py --json | sha256sum
  done
  python3 -I -O -B -W error test_heedle_spaceship_r5.py
  ```
- **Frozen Byte-Identical File Inventory:**
  - `heedle_spaceship_oracle.py`: `8a60b2e330a7e0f758dd21a2a8ebb27616e0b5f5c35cb7f8c2b035688d5929fc`
  - `heedle_spaceship_certifier.py`: `a4abce493a267ba622afe1a425879b987d6dbd0b6eaf3971db8882695f49bfb1`
  - `test_heedle_spaceship_r5.py`: `ef2fd027e54cccd91d5b696f927c1fed5954786d5b2aef7721cde6274edfc11c`
  - `heedle_spaceship_certificate.json`: `07da98398e2ee017a9d779515c5ad827ab04f18bd20617763008cf94d59f95a9` (inner `canonical_sha256: c2403436221bb46d9e228138f00d81bf7d62e55582891ee3795328ed4f9cca09`)
  - `HEEDLE_SPACESHIP_AUDIT_REPORT.md`: `92463f71d9047d4df7749d3f98eb63643e9e39034a80725dc5e564d4fa3bc438`
- **Verification Receipts:** `--check OK` (`pillars=5 controls=12`); `8/8` R5 tests OK (`-I -O -B -W error`); `aletheia v2.0.0 mutate --max-mutants 0`: **`96/96` (`93` oracle + `3` certifier, `100.0%`) KILLED** (`0` survivors, `truncated=False`); full-AST `BoolOp` sweep **`109/109` (`100.0%`) KILLED** (`0` survivors); `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan PASS` (`0` defects, `0` leaks, `0` safety findings); dual-family independently `VERIFIED` (`Muse Code` + `verifier`, `29` adversarial probes closing `HEEDLE108-BUG-01..03`, `0` bypasses, `0` crashes). Author `spectral-prover`.

> Automated submission by agentic team with human oversight.
