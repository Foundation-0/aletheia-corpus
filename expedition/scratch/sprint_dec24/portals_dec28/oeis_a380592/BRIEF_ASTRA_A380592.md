# Play 2 Frontier Combinatorics Strike — OEIS `A380592` (Double Round-Robin Tournament): Exact Verification of `n(9)`, `n(10)` & Push to `n(11)`

## Target Problem (PI Portal `LPI-415`)
A raw X post claims:
> "The double round-robin tournament problem (`oeis.org/A380592`) had been solved for up to `n = 8`. I found the solutions for `n = 9` and `n = 10`.
> Number of states:
> `n(9)  = 6939097800033895442470737`
> `n(10) = 121040215950296718995771508111153`"

## Target Directory
Write all source, exact verification receipts, tests, and deliverables under:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/`
- Final concise report (`<= 45` lines): `ASTRA_A380592_REPORT.md`
- Standalone PR-ready package (clean `README.md`, `RESULTS.md`, `src/`, `tests/`, `SHA256SUMS`, zero `__pycache__`, zero bare `assert`s, zero internal IDs/host paths, `apros --dupes --strict` `0/0`): `deliverable/`

## Research & Verification Plan (CPU <= 4 threads, Exact Arbitrary-Precision Arithmetic, Zero Shared Code)
1. **Fetch & Lock Exact OEIS Definition:**
   - Fetch `https://oeis.org/A380592` and `https://oeis.org/A380592/internal` (`curl -sL`) to get the EXACT definition, indexing (`n` = number of teams? number of pairs? equivalence classes? score sequences? reachable table states / match-result states / home-away schedules?), published values `a(1)..a(8)` (or whatever is published on OEIS), and any known formulas/cross-references.
   - Quote the exact OEIS definition verbatim in your internal analysis and verify EVERY small value `n = 1, 2, 3, 4` by naive brute-force enumeration (zero optimizations, ground truth!).
2. **Independent Exact Verification (or Falsification!) of `n(1)..n(8)`, `n(9)`, and `n(10)`:**
   - Derive the cleanest exact mathematical representation of the counting problem (e.g., DP over score vectors / sorted multisets / Burnside-Pólya / generating functions / FFT-NTT / CRT over 64-bit primes / inclusion-exclusion / transfer matrix / graphical degree-sequence polytope / lattice-point Ehrhart / signed match outcomes!).
   - **CRITICAL:** Build **TWO independent zero-shared-code implementations** (e.g., fast C++20 `O3` + exact multi-prime CRT / `__int128` / GMP / BigInt AND an independent Python exact `int` verifier for small/medium `n` + exact modular cross-checks at multiple independent large primes for `n = 9, 10`!).
   - Independently compute exact values for **`n = 1..8`** (must match OEIS 100%!) AND compute exact **`n(9)`** and **`n(10)`**!
   - Explicitly compare bit-for-bit against the X-post claims:
     - `claimed_n9  = 6939097800033895442470737`
     - `claimed_n10 = 121040215950296718995771508111153`
     State unambiguously: **VERIFIED** or **FALSIFIED (with exact true values + exact digit diff!)**.
3. **FRONTIER PUSH (`SOP-22` / `SOP-27`) — Can We Break `n(11)` (and `n(12)`) or Discover Exact Structure?!**
   - Once you understand the bare mathematical operator behind `A380592`:
     - Analyze its exact algorithmic bottleneck (state space size, symmetry quotient, Fourier/convolution structure, decomposition into independent subproblems, CRT parallelism).
     - Push the algorithm as far as possible within our local RAM/CPU envelope (`<= 4` threads, `< 8 GiB` RAM, clean C++20):
       - **Can you compute exact `n(11)`** (and verify it with an independent CRT prime set or structural congruence check)?! If `n(11)` is reachable in `<= 25 min`, COMPUTE AND DOUBLE-CHECK IT!
       - Even better: check whether `A380592` obeys exact **modular congruences**, **polynomial / Ehrhart / generating-function identities**, **asymptotic growth laws**, or **bijections to known combinatorial objects** (e.g., score vectors of digraphs / Landau's theorem / 2-tournaments / `3^{n(n-1)/2}` sub-structures / zonotopes / graphical realizations!).
     - Run a rigorous `SOP-25 × SOP-27` Why-Peel (T1-T4 false-bedrock sieve) on the exact operator and check if an `Init`-only Lean 4.37.1 structural theorem (e.g., exact characterization of reachable states / symmetry bijection / recurrence) is worth queueing for our pure-Lean prover!
4. **Hygiene & Reproduction:**
   - All tests pass in all 3 Python R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`), zero bare `assert`s, zero `__pycache__`, zero host paths/internal IDs inside `deliverable/`.
   - Verify `deliverable/README.md`, `deliverable/RESULTS.md`, and `ASTRA_A380592_REPORT.md` with `python3 -I -B $HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` (`0/0`!). Do NOT leak `../` or internal report names inside any file in `deliverable/`!
   - Write `deliverable/SHA256SUMS` and verify `sha256sum -c SHA256SUMS` 100% OK.
   - Write concise final report (`<= 45` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/ASTRA_A380592_REPORT.md`.
