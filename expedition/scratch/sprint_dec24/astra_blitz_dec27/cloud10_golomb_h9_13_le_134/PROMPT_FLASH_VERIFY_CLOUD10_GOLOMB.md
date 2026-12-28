# Local Verification, Axiom-Free Lean 4.37.1 Formalization & PR-Sealing — Disjoint Golomb Rulers (`H(9,13) <= 134` & `H(2,24) = 427`)

You are an independent formal-verification and combinatorial mathematics engineer. Locally verify from scratch, formalize completely in axiom-free `Init`-only Lean 4.37.1, and seal a PR-ready deliverable for the disjoint Golomb ruler witnesses in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/CLOUD10_HARVEST_SHORT.md`

## Target Directories
- Working folder: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/cloud10_golomb_h9_13_le_134/`
- Clean PR deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/cloud10_golomb_h9_13_le_134/deliverable/`
- Target org PR repo & path: `Foundation-0/math0`, `studies/disjoint-golomb-rulers-h9-13/`

## CRITICAL HOST SAFETY (MANDATORY!)
- **CPU-ONLY:** `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`.
- **LEAN 4.37.1 `leanchecker` RAM-BOMB GUARD:** NEVER run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>` (Lean 4.37.1 stdlib replay leaks 15+ GiB RAM). ONLY invoke:
  `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v DisjointGolomb`
  in a temporary build directory (e.g. `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/verify_cloud10_golomb/`), NEVER leave `.lake/`, `__pycache__/`, `.pyc`, `.o`, or `.html` inside `deliverable/`, and DELETE the temporary build directory after checks pass!

## Mandatory Deliverables & Verification Gates
1. **Two Zero-Shared-Code Exact Python Oracles (`oracle_a.py` and `oracle_b.py`):**
   - Stdlib-only (`int`, exact sets/dicts), ZERO float literals, ZERO bare `assert`s.
   - Independently verify from raw witness data (`witnesses.json` / `witnesses.txt`):
     * All 9 rulers $R_1, \dots, R_9 \subset [1, 134]$ are strictly increasing of length 13, pairwise disjoint (117 distinct marks, 17 unused positions in `[1, 134]`), and each has 78 distinct positive pairwise differences (and 91 distinct unordered pair sums including doubles) -> proving $H(9, 13) \le 134$.
     * Both rulers $B, C \subset [1, 427]$ are strictly increasing of length 24, pairwise disjoint (48 distinct marks), and each has 276 distinct positive pairwise differences (and 300 distinct unordered pair sums including doubles) -> proving $H(2, 24) \le 427$, plus verifying the exact endpoint-pigeonhole implication from OGR-24 (`span >= 425 => H(2,24) >= 427 => H(2,24) = 427`).
     * Mandatory **tamper-rejection test**: perturbing 1 mark in $R_1$ or $B$ (creating a duplicate difference or collision) causes both oracles to reject cleanly.
   - Run both oracles under `-I -B`, `-I -O -B`, and `-I -B -W error`: all 6 runs must exit 0 with byte-identical stdout per oracle!
2. **Axiom-Free `Init`-Only Lean 4.37.1 Formal Proof (`lean-toolchain` = `leanprover/lean4:v4.37.1`, `lakefile.toml` or `lakefile.lean`, `DisjointGolomb.lean`):**
   - `import Init` ONLY (ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `native_decide`, ZERO `unsafe`).
   - Define `IsGolomb`, `Packing`, and `LeastScope` cleanly and prove ALL FIVE theorems:
     1. `cert` : `Packing 9 13 134 rows`
     2. `bound` : `LeastScope 9 13 n -> n <= 134`
     3. `step` : `LeastScope 8 13 128 -> LeastScope 9 13 m -> m <= 128 + 6` (or `n = 128 -> LeastScope 9 13 m -> m <= n + 6`)
     4. `cert24` : `Packing 2 24 427 pair24`
     5. `exact24` : assuming no single 24-mark Golomb ruler fits in `[1, 425]`, prove `LeastScope 2 24 427` (explicitly proving that any 24-mark ruler in `[1, 426]` must contain both `1` and `426`, so two disjoint ones cannot fit in `[1, 426]`).
   - Verify `#print axioms` on all 5 theorems outputs ONLY standard axioms (`[]` or subset of `[propext, Classical.choice, Quot.sound]`).
   - Verify `lake build --wfail` AND `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v DisjointGolomb` exit 0 in temp copy, then clean temp copy!
3. **External Prose (`README.md`, `FINDINGS.md`, `REPORT.md`) Passing `apros` (`0` failures, `0` warnings):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
   - Honest Law-4 scope accounting: `H(9,13) <= 134` improves the previously reported bound `135` (`131 <= H(9,13) <= 134`, exact optimality at `134` remains open); `H(2,24) = 427` explicitly depends on the established OGR-24 lower bound (`span 425`).
   - ZERO `/home/` host paths, ZERO internal IDs (`LPI-`, `SOP-`, `CLOUD10`, `sprint_dec24`, `aletheia`), ZERO model/vendor/CLI names, ZERO em-dashes, ZERO `.html`.
   - Verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` exits 0 with 0 failures and 0 warnings on `README.md`, `FINDINGS.md`, and `REPORT.md`!
4. **Checksum Manifest (`SHA256SUMS`) & Final Verification:**
   - Generate `SHA256SUMS` covering EVERY file inside `deliverable/` (excluding `SHA256SUMS` itself), verify `sha256sum -c SHA256SUMS` is 100% OK, verify zero `.lake/` / `__pycache__/` / `.pyc` / `.o` / `.html` inside `deliverable/`, and check no collision in `Foundation-0/math0` under `studies/disjoint-golomb-rulers-h9-13/`.
5. **Write Receipt:** Write your complete verification receipt ending with `**VERDICT: PASS**` (or `**VERDICT: FAIL**`) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/cloud10_golomb_h9_13_le_134/LOCAL_VERIFY_CLOUD10_RECEIPT.md`.
