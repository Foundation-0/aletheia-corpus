# Blitz Wave-3 Local Astra #16: Weight-6 Hardware-Goldilocks (`kd^2/n > 15..25`) & Weight-8 (`kd^2/n > 36`) Non-Abelian / Bivariate-Bicycle + Commutation-Preserving Shortening qLDPC World-Record Strike

You are an elite quantum error correction and algebraic coding-theory researcher executing a landmark **LOCAL** breakthrough strike. Deliver a PR-ready, independently verified, exact-certified CSS qLDPC world-record package on disk!

## Context (Build Directly On Top Of Our Own Records!)
Our sibling local strikes just produced:
- `local3_qldpc_records/deliverable/`: 8 exact CSS records (`[[158,44,9]]` w=8 `kd^2/n = 1782/79 = 22.56` + 7 more).
- `local11_qldpc_sweep2/deliverable/`: **35 exact CSS Pareto records**, led by `[[230,62,11]]` w=8 (`kd^2/n = 3751/115 = 32.62`, `+16` logical qubits, 7 codes exceeding `kd^2/n > 32`!).
- Notice the **HUGE REMAINING FRONTIER** noted by `local11`: **"The weight-six score target remains unmet."** Weight-6 CSS codes are the hardware-goldilocks target for superconducting & neutral-atom QEC (cf. Bravyi et al. Nature 2024 Gross code `[[144, 12, 12]]` w=6 `kd^2/n = 12.0` and Two-Gross `[[288, 12, 18]]` w=6 `kd^2/n = 13.5`)!

## Target Directory
Write all work under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local16_qldpc_w6_gross_breaker/` with a clean, self-contained PR deliverable under:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local16_qldpc_w6_gross_breaker/deliverable/`
(Target org PR repo/path: `Foundation-0/math0`, `studies/qldpc-weight6-and-high-efficiency-records/`).

## CRITICAL HOST SAFETY (READ FIRST — MANDATORY!)
- **CPU-ONLY:** `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`, `PYTHONDONTWRITEBYTECODE=1`. Do NOT touch GPU or launch PyTorch.
- **LEAN 4.37.1 `leanchecker` RAM-BOMB GUARD:** NEVER run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>` (Lean 4.37.1 stdlib replay leaks 15+ GiB RAM). ONLY invoke:
  `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v <ModuleName>`
  and ONLY after `lake build --wfail` succeeds on an `import Init`-only package (ZERO Mathlib!).
- Do NOT leave `.lake/`, `__pycache__/`, `.pyc`, `.o`, or `.html` files inside `deliverable/`! Build/check in a temp copy or delete `.lake/` BEFORE computing `SHA256SUMS`.

## Target Frontiers (STRICTLY BEAT BOTH THE LIVE 8,910-ENTRY QEC CHALLENGE BOARD AND ALL 44 OF OUR OWN PRIOR CODES!)
Load the live QEC Challenge board snapshot (from `local11_qldpc_sweep2/deliverable/` or `qecchallenge.com`) AND exclude/dominate ALL 44 of our own codes from `cloud1`, `local3`, and `local11` (and direct sums of board entries)!

1. **Frontier A (HEADLINE HARDWARE PRIORITY) — Weight-6 (`w <= 6`) CSS qLDPC Breakthroughs (`kd^2/n > 15`..`25`, `n <= 400`, `d >= 8..16`):**
   - Search **2-block group-algebra (2BGA) codes over NON-ABELIAN groups** ($D_m$, $\mathrm{Dic}_m$, $\mathbb{Z}_p \rtimes \mathbb{Z}_q$, $S_4 \times C_m$, $A_4 \times C_m$, $SL_2(\mathbb{F}_3) \times C_m$, small groups of order $36..160$ with exact presentation multiplication tables!), **coprime bivariate bicycle (BB) codes** ($\mathbb{Z}_l \times \mathbb{Z}_m$ with 3+3 monomials of exact weight 6!), **generalized bicycle (GB)**, **trivariate tricycle / lifted-product codes**, AND **multi-step commutation-preserving column shortening + row-merge / gauge-fixing / puncturing**!
   - Key algebraic trick for `w=6`: When shortening a `w=6` parent (or a `w=7,8` parent whose surviving rows drop to weight `<= 6` after column deletion!! — THINK ABOUT THAT: **deleting columns from a `w=7` or `w=8` high-`kd^2/n` code can simultaneously DROP the maximum stabilizer row weight down to `w <= 6` while preserving exact CSS commutation and high `k` and `d`!!**), you can unlock `w=6` codes that NO pure bivariate-bicycle ansatz can reach!
   - Target BOTH **high-rate `w=6`** (`n <= 250`, `k >= 20..60`, `d >= 8..12`, smashing `kd^2/n > 15..25`!) AND **high-distance `w=6`** (`d >= 12..18`, beating Gross `[[144,12,12]]` / Two-Gross `[[288,12,18]]` / live `w=6` Pareto frontier!).
2. **Frontier B — Weight-5 (`w <= 5`) & Weight-7/8 (`w <= 8`, `kd^2/n > 35..45`) Pareto Breakers:**
   - Also sweep **weight-5** CSS codes (ultra-low circuit depth!) and **weight-7 / weight-8** codes pushing strictly past `local11`'s `[[230,62,11]]` (`kd^2/n = 32.62`) toward `kd^2/n > 35..45` (`n <= 350`, `d >= 9..15`) via iterated commutation-preserving shortening, non-abelian 2BGA parents, and lifted-product parents!

## Mandatory Exact Verification & Deliverable Standards (ZERO APPROXIMATE DISTANCES!)
1. **EXACT Distance Certification ONLY (NO BP+OSD upper bounds claimed as exact distance!):**
   - Every claimed code MUST have **EXACT** $d_X$ and $d_Z$ certified via compiled C++17 (`-O3`) exact syndrome-driven branch-and-bound / MITM search (`d = min(d_X, d_Z)` proved with ZERO lower-weight nontrivial logicals!), PLUS explicit weight-$d_X$ and weight-$d_Z$ nontrivial logical witnesses!
   - Also verify EVERY code against TWO zero-shared-code exact Python oracles (`oracle_a.py`, `oracle_b.py`, stdlib-only, 0 bare `assert`, 0 float literals) running in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical stdout AND mandatory tamper-rejection tests!
   - Check that every code is STRICTLY BETTER than: (a) every live QEC Challenge board entry (exact & UB tiers), (b) all direct sums of board entries, AND (c) all 44 codes from `cloud1`, `local3`, and `local11`!
2. **Axiom-Free `Init`-Only Lean 4.37.1 Formal Proof (`lean-toolchain` = `leanprover/lean4:v4.37.1`):**
   - `import Init` ONLY (ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `native_decide`, ZERO `unsafe`).
   - Formally prove CSS commutation ($H_X H_Z^T = 0 \pmod 2$), exact maximum row/column weights ($w_X, w_Z \le w$), exact $\mathbb{F}_2$-ranks ($\mathrm{rank}(H_X), \mathrm{rank}(H_Z) \implies k = n - r_X - r_Z$), exact logical witnesses (zero opposite-side syndrome, exact weight $d$, outside same-side rowspace), and exact rational `kd^2/n` ratios in Lean 4.37.1!
   - Verify `#print axioms` on EVERY theorem (standard axioms or `[]` only!), `lake build --wfail`, AND `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v <ModuleName>` exit `0`!
3. **SOP-27 Recursive Why-Peel (`WHY_PEEL.md` outside `deliverable/`):** Explain the exact algebraic mechanism (especially weight-dropping commutation-preserving shortening & non-abelian 2BGA kernel structure) and what structural limits remain.
4. **PR-Ready `deliverable/`:** `README.md`, `FINDINGS.md`, `REPORT.md`, Lean files, exact matrices/witnesses, `oracle_a.py`, `oracle_b.py`, C++ source, `verify.sh`, `SHA256SUMS`. Zero `/home/` host paths, zero internal IDs (`LPI-`, `SOP-`, `LOCAL16`, `sprint_dec24`, `aletheia`), zero model/vendor/CLI names, zero em-dashes, zero `.lake/`/`__pycache__`/`.o`/`.html`. Pass `verify_apros_gate.py <file> --dupes --strict` (`0` failures, `0` warnings) on all 3 docs, and `sha256sum -c SHA256SUMS` 100% OK!
5. **Final Receipt:** Write concise summary table (all new records, exact `w`, prior `k`, gain, exact `kd^2/n`, Lean theorem count & `leanchecker` RC, 3-mode oracle SHAs, `apros` gate result, `SHA256SUMS` count) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local16_qldpc_w6_gross_breaker/ASTRA_LOCAL16_RECEIPT.md`.
