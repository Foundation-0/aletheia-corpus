You are completing `LPI-272E` (Collatz cycle obstructions in standalone pure-`Init` Lean 4 + 3-mode R4 exact Python) inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/collatz`.

STRICT OPERATIONAL RULES (DO NOT VIOLATE):
- Do NOT run `ls` on `[REDACTED_SECRET:unix_home_path]/Projects/` or any parent ML directories; work strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/collatz` and `/tmp/collatz_lab/` (where your previous run already built helper files `arith.lean`, `k1.lean`, `explore.py`, `gen5.py`, `gen6.py`, `gen7.py`!).
- Do NOT run `WebSearch` or `WebFetch`.
- Write and compile the three required deliverables EARLY and incrementally (do NOT burn 10 minutes re-proving all of `Init` from scratch; use standard pure-`Init` lemmas and `omega`/`decide`/`decide +kernel` cleanly so `CollatzCycleObstructions.lean` compiles fast with `~/.elan/bin/lean`!).

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/PROMPT_LPI272E_COLLATZ.md` and check `/tmp/collatz_lab/` first, then produce ALL THREE verified deliverables inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/collatz`:
1. `CollatzCycleObstructions.lean`: ZERO imports (pure `Init`), ZERO `sorry`, compiles RC=0 with `~/.elan/bin/lean`, with `#guard_msgs in #print axioms` on every headline theorem (targeting `[]` zero axioms; clearly state if any helper uses `propext` only). Must prove:
   - Exact Bohm-Sontacchi cycle divisibility identity `(2^S - 3^k) * n_0 = C(a)` (with exact integer arithmetic),
   - Steiner 1-circuit uniqueness (`k=1` and general `1`-circuit `(2^S - 3^k) | (3^k - 2^k)` forces the trivial cycle `1 -> 4 -> 2 -> 1`, i.e., `S=2, k=1, n_0=1`),
   - Unconditional non-existence of non-trivial positive odd Collatz cycles for `k in {1, 2, 3}` (and `k = 4, 5` if clean & fast; mark exact verified scope honestly under Law 4!).
2. `verify_collatz_cycles.py`: Exact `int` / `fractions.Fraction` ONLY (ZERO floats, ZERO bare `assert`), independently verifies Bohm-Sontacchi identities, Steiner 1-circuit obstructions, and exact Baker/Hercher-free exhaustive `k in {1..5}` cycle denominator-divisor checks + parity-vector bounds; byte-identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error` (empty stderr).
3. `REPORT_LPI272E_COLLATZ.md`: Concise rigorous report with Law-4 tags, theorem/axiom summary, SHA-256 hashes, ZERO em dashes (`U+2014`) and ZERO en dashes (`U+2013`).
