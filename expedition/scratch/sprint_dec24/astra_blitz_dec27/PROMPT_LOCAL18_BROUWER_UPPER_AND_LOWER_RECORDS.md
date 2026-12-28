# Wave-4 Local Frontier Strike #18: Brouwer Constant-Weight Upper-Bound & Lower-Bound World Records + `Init`-Only Lean 4.37.1 Certificates

Working directory for all outputs:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local18_brouwer_upper_lower_records/`

## Environment & Strict Safety Rules
- Local GPU is PAUSED: keep `CUDA_VISIBLE_DEVICES=""` and `OMP_NUM_THREADS=2` for every command. Never use PyTorch or GPU.
- Use `g++ -O3 -march=native` / `clang++` for high-speed C++ search and exact verification (`python3 -I -B` for exact `int` / `fractions.Fraction` dual verification).
- **CRITICAL LEAN 4.37.1 RAM-BOMB PREVENTION:**
  - Use ONLY `import Init` (NO Mathlib!).
  - **NEVER** run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>` (bare `leanchecker` dumps >15 GiB RAM!).
  - ALWAYS verify compiled Lean modules ONLY via:
    `lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh <ModuleName>`
  - Confirm `#print axioms` shows ZERO non-standard axioms (only `propext`, `Quot.sound`, `Classical.choice` or empty `[]` — ideally completely axiom-free `[]`!).

## Mission (Brouwer `A(n, d, w)` Upper-Bound & Lower-Bound Records)
Fetch Andries Brouwer's live constant-weight code tables (`https://www.win.tue.nl/~aeb/codes/Andw.html` and linked sub-tables for `d=6, 8, 10, 12`) to verify exact live bounds as of December 27, 2026.

**Avoid duplicating already-sealed records:**
- We have ALREADY sealed and Lean-proved lower-bound records for `A(37..43, 8, 7)` (`924, 1099, 1308, 1561, 1861, 2181, 2297`). Do NOT duplicate `n=37..43, d=8, w=7`.

**Two high-impact targets (pursue BOTH and certify every strict improvement over live Brouwer tables):**
1. **UPPER-BOUND RECORDS (Pair-Counting / Johnson Shortening / Exact Rational Delsarte-Schrijver LP/SDP Duals):**
   - Check and formally prove from first principles in `Init`-only Lean 4.37.1 whether exact pair-counting / Johnson-bound sharpening improves live Brouwer upper bounds, starting with:
     - `A(55, 10, 7) <= 706` (live table `707`) and shortening `A(56, 10, 8) <= 4942` (live table `4949`), AND
     - Systematically scan the ENTIRE live Brouwer `A(n, d, w)` upper-bound table (`d in {6, 8, 10, 12}`, `w in {5..12}`, `n <= 80`) for every pair-counting, Johnson-recursion, divisibility-refined Johnson (Agrell-Vardy-Zeger / Ostergard / Schrijver / Delsarte exact rational LP dual) improvement!
   - Every claimed upper bound MUST have an independent exact rational (`fractions.Fraction` / integer inequality) check AND an `Init`-only Lean 4.37.1 proof starting from binary words / subset families of fixed weight and pairwise minimum Hamming distance (zero vacuity, zero trusted external bounds unless proved inside Lean!).
2. **LOWER-BOUND RECORDS (`A(44..55, 8, 7)` and/or `A(n, 10, w)` / `A(n, 6, w)`):**
   - Target `A(44, 8, 7)`, `A(45, 8, 7)` (published seed by Rafael Portugal Porto is `2577`; search C++ multi-word swap/clique-extension beyond `2579+`), `A(46, 8, 7)` (`2660+`), `A(47, 8, 7)` (`2765+`, beating Brouwer's `2644` by `120+`!), and `n=48..52` or `d=10` tables!
   - Every claimed lower bound MUST include the complete explicit codeword witness file (clean plain text / compact representation), verified by TWO independent exact checkers (`C++` + `python3 -I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s) AND kernel-checked in `Init`-only Lean 4.37.1 (`leanchecker --fresh`).

## Deliverable Packaging (Ready for Blinded Audit & `Foundation-0/math0` PR)
Place a clean self-contained study package inside:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local18_brouwer_upper_lower_records/deliverable/`
containing:
- `README.md` (clear, direct prose matching external writing gate; ZERO internal IDs, ZERO host paths, ZERO vendor/model names, ZERO em-dashes, ZERO `.html` files)
- `lean/` (`lean-toolchain` = `leanprover/lean4:v4.37.1`, `lakefile.toml`, `.lean` sources using `import Init` only — clean out `.lake/` BEFORE computing `SHA256SUMS`!)
- `scripts/` (independent exact verifier, zero bare `assert`s, passes `-I -B`, `-I -O -B`, `-I -B -W error`)
- `data/` (explicit witnesses & exact rational certificates)
- `evidence/` (`lean.log`, `oracles.log`, live-table comparison snapshot as `.txt`/`.json` — NO `.html`!)
- `SHA256SUMS` covering every file in `deliverable/` (verified with `sha256sum -c SHA256SUMS` exit 0 after deleting `.lake/`, `__pycache__/`, `.pyc`, `.o`).
- Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" deliverable/README.md --dupes --strict` and ensure `0` failures, `0` warnings.

Finally write a concise receipt (<=45 lines) to:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local18_brouwer_upper_lower_records/ASTRA_LOCAL18_RECEIPT.md`
listing every verified upper-bound and lower-bound record (exact old vs new bound, exact theorem names, `leanchecker --fresh` exit code, 3-mode Python exit codes, `SHA256SUMS` count, and `verify_apros_gate.py` result).
