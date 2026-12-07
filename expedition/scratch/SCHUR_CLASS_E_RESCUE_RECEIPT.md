# Execution Receipt: `schur-class-e-rescuer` (`#7214`, `2026-12-06 UTC`)

- **Worker:** `schur-class-e-rescuer` | **Spend:** `$0.00` (CPU + Pure-`Init` Lean `4.36.0` via `host_resource_guard.py --pool lean`, strict `H4` 0-Claude, `WEIGHTS=0`, `PYCACHE=0`)
- **Primary Findings (`<=30L`):** `$HOME/Projects/expedition/studies/unified-schur-certifier-v1/FINDINGS.md`
- **Audit JSON Report:** `$HOME/Projects/expedition/studies/unified-schur-certifier-v1/independent_audit_report.json` (`report_sha256: a243d6efcdddbcd7cb7e92b746401f2cad8cde7273ec3da41e83a20cf475d23e`)

## Strike 1 — Unified Exact-$\mathbb{Q}/\mathbb{Q}[i]$ Schur–Cayley Certifier + 31 Lean `4.36.0` Theorems + Independent Audits

1. **Unified Certifier & Lean Library (`https://github.com/Foundation-0/math0/pull/81`):**
   - `studies/unified-schur-certifier-v1/schur_cayley_certifier.py` (`packages/unified-schur-cayley-lean/`): zero-float, zero-bare-assert Python stdlib certifier (`3x -I` parity `-I -B`, `-I -O -B`, `-I -B -W error`: `9/9 OK`, deterministic self-test `sha256: 0a9ec712b2f11297b0fbd2985c2074f9a35d2988fa283f4d61cf32201944dac3`), unifying `C1` Bunch–Kaufman $P M P^* = L D L^*$ & Haynsworth inertia, `C2` Thomson–Schur DtN $\Lambda_2 = L_{BB} - L_{BI} L_{II}^{-1} L_{IB}$, `Caelis` Faddeev–LeVerrier $\det(I+\lambda S)\,u^\top(I+\lambda S)^{-1}u = \sum \lambda^m u^\top B_m(S)u$ & bordered Gram volume, `P538` $\mathbb{Q}[i]$ Cayley passivity & `0-π` qubit ($\det M = 2$, $C_{\theta\zeta} = 1/5$, $L^*_{\varphi\zeta} = -40/9999$), and `C8` Delsarte/$\mathbb{F}_q$ + `IntervalQ`.
   - `UnifiedSchurCayley.lean`: `31/31` Pure-`Init` Lean `4.36.0` universal theorems (`0` Mathlib, `0` `sorry`, `0` custom axioms, `0` `Lean.ofReduceBool`; `2/31 []`, `2/31 [propext, Quot.sound]`, `27/31 [propext, Classical.choice, Quot.sound]`), verified with `lake build` + `leanchecker --fresh RC=0` via `--pool lean`.
2. **Independent `8`-Charge Maxwell Audit (`https://github.com/Foundation-0/point-charges/pull/33`):**
   - **Law-4 Verdict:** **`EXACTLY CERTIFIED (N1, LOCAL LOWER BOUND N_eq >= 51 > 49)`**.
   - Independently certified all `127/127` equilibria (`n=2: 1`, `n=6: 31>25`, `n=7: 44>36`, **`n=8: 51>49`** with `1,275/1,275` disjoint pairs, `408/408` site avoidance, fresh midpoint $Y_k = H_{\mathrm{mid}}^{-1}$, Morse `(0, 22, 29, 0)`, `m2 - m1 = 7 = n - 1`) across **3 zero-shared-code engines**: pure-$\mathbb{Q}$ 384-bit Schur–Krawczyk (`sha256: a223823ef81001b8...`), external `mpmath.iv` (`dps=120`, `max rho <= 6.9832e-12`, dual receipt `sha256: 35fc7877307d4156...`), and live CI `python-flint` `arb` 384-bit (`independent-n8-audit=SUCCESS`).
   - Explicitly states local lower-bound scope (global completeness over $\mathbb{R}^3 \setminus \{a_j\}$ not claimed) and credits ABK (Jul 2026) and Shiva Kintali (Aug 2026).
3. **Independent `gfq-codes` Audit (`independent_audit_report.json`):**
   - **Law-4 Verdict:** **`100% CERTIFIED`** (exact count on `Foundation-0/gfq-codes` `main` is **`18`**, not `20` as rounded in Issue `#39`):
     - `Foundation-0/gfq-codes` `main`: **`18/18` PASS** (`0` failures) via direct zero-shared-code binomial exact-$\mathbb{Q}$ Krawtchouk–Delsarte check (`4` `gf7-upper-bounds` + `2` `gf7-n74/n75` + `12` `gf9-n31..n37`).
     - `Foundation-0/gfq-codes#19`: **`1,519/1,519` PASS** (`0` failures; `88` $\mathbb{F}_7$, `737` $\mathbb{F}_8$, `694` $\mathbb{F}_9$).
     - `Foundation-0/math0#4`: **`15/15` PASS** (`0` failures) via zero-shared-code exact $\mathbb{F}_q$ RREF rank, explicit parity-check matrix $H$ ($G H^\top = 0$), and exhaustive projective minimum distance (`697,298` projective codewords checked; matching, not beating, `codetables.de` lower bounds).

## Strike 2 — Class-E Rescue `S220–S222` Linear-RoPE 2-Bit / 2.56-Bit KV Cache

- **PR:** **`https://github.com/Moissanite-Labs/siliquant/pull/142`** (`studies/kv-ropebias-had16-s220-s222/`, `docs/data.json` & `docs/hub.html` synced via `site/build_hub.py`).
- Ships all three preregistered tracks with zero overlap against open PRs `#126/#129/#134/#135/#137/#139/#141`:
  - `S220` (`PARTIAL_UNLOCK`, `17119/8192 = 2.0897 bpw`, `7.66x`, `sink=4`): `WT2 L=2048 PPL 21,926.249 -> 14.242` (`99.98%` collapse removed), `L0 K_sig SQNR -27.04 -> +8.73 dB`, `Passkey 37/40 (92.5%)` BF16 & `40/40 (100.0%)` on `SiliQwen 2.0` (`PPL 15.345`, `3.560 GiB`).
  - `S221` (`FALSIFIED`, honest negative, `2.0937 bpw`): per-channel 2b `K` without mean centering collapses on Passkey (`45.0%` unrot / `72.5%` `Had.16.3`) while `Had.16.3` beats `H_16` by `+29.98 dB` on Walsh-16 stress.
  - `S222` (`PARTIAL_UNLOCK`, `41/16 = 2.5625 bpw`, `6.24x`, `sink=0`): `WT2 PPL = 12.251` (`11.819` Sylvester RHT), `40/40 (100.0%)` Passkey on BF16 & `SiliQwen 2.0` (`12.955`, `3.560 GiB`), plus Cure A mean-centered `2b K` (`PPL 13.267`, `Passkey 82.5%`).
- **Offline CPU Verification & Law-4 Scope:** `verify_s220_s222_offline.py` passes `3x -I` bit-identically (`sha256: 0fb83c0b8d991599ffa4d87d59b470e122363e409e7ff59d45880e5e2d5df742`), `aletheia audit-check --safety-scan PASS` (`WEIGHTS=0`, `0` host paths/secrets/bare asserts); immutable prior single-GPU telemetry explicitly tagged `UNCONTROLLED_LAPTOP_NOT_CLAIMED`.

## Strike 3 — Confirmed Issue `#39` Published Error Fixes (Skipping All 6 Debunked FPs)

Explicitly skipped the 6 debunked PR `#40` false positives (`HoloSphere #45`, `QuatStrang`, `S161 782324/782242`, `spectral-inertia/PolyIdentity`, `s117 8.1134 MiB`, `S259 W1aYDeltaFarkas`) and patched every confirmed live published error:

1. **`https://github.com/Foundation-0/spectral-inertia/pull/3`**: Added constructive diagonal sharpness proof for Theorem A1(3) (Regime 1 + Regime 2 $rt \le bu$ and $rt > bu$ crossover $r \ge bu/t \iff t^2/b + u^2/r \le t(u+t)/b < S$), mandatory $\operatorname{tr}(H) \ge 0$ (`H = -I_3`, `0 < 3`) guard remark (`E-08`), `tests/test_ropt_sharpness_and_trace_guard.py` (`20/20` full suite `OK`), and Apache-2.0 `LICENSE`.
2. **`https://github.com/Foundation-0/aletheia/pull/150`**: Fixed `E-10` in `evidence/track-s91-transhistorical-k26-convergence/REPORT.md:27,75` (`q = 3271/31250` rational cubic benchmark root `0.0174524210` vs exact $\sin 1^\circ = 0.01745240644$) and added `E-11` scope clarification in `evidence/track-s119-barrington-su2-dag-compiler/REPORT_S119_SPINOR_BARRINGTON_DAG.md:60` (same-class conjugate pairs vs `14,400`-pair `2I` histogram with `1,440` order-5 pairs).
3. **`https://github.com/siliconcordat/loom/pull/12`**: Fixed confirmed outward-rounding slip (`01_CONTENT §4 L126`) in `docs/06-unmerged-branch-excavation.md:26` & `docs/01-frontier-evaluation.md:30` (`1144^(1/8) = 2.4115938... > 2.41159`, not `2.4116`; `7/7` tests `OK`).

## Ledger & Hygiene Verification

- Updated: `cartography/RECOVERY_AND_CONVERGENCE_MAP.md`, `cartography/EXPERIMENTATION_QUEUE.md`, `verification/AUDIT_LOG.md`, `studies/unified-schur-certifier-v1/FINDINGS.md`.
- All target files & ledgers verified via `aletheia audit-check --safety-scan` (`PASS`, `0` secrets, `0` host paths, `0` CRLF, `0` `__pycache__`).
