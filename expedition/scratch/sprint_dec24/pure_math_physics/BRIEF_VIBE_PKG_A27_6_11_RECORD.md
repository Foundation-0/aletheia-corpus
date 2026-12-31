# VIBE-PKG-A27-6-11-RECORD · Package Exact Coding Record A(27,6,11) <= 65,719 into R4 PR-Ready Bundle

## Source Material (Read Primary Proofs First!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra93_fallback_batch3/PROOFS.md` (§1: `A(27,6,11) <= 65,719`, exact integer variance floors for one 8-set and a disjoint pair with `t = 19/68`, failing at `M = 65,720` by `531063658125/1156`, beating cited `66,078` and `local26` `65,756` by 37)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra93_fallback_batch3/coding.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus27_exact_coding_bounds/` (for exact baseline `local26` / `A(27,6,11)` context and exact rational SDP/permutation certificate provenance — do NOT duplicate massive files unnecessarily; build a crisp self-contained bundle proving `A(27,6,11) <= 65,719` from first principles!)

## Target Clean Directory
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/a27_6_11_exact_record/`

## Deliverables Inside Target Directory
1. `verify_a27_6_11.py` — primary exact-arithmetic verifier (stdlib `int`, `fractions.Fraction`, `math.comb` only; zero floats, zero bare `assert`s). Explicitly proves and verifies:
   - Exact Johnson/local26 upper bounds (`A(19,6,3) <= 19`? Read exact local bounds from `PROOFS.md` §1 and `coding.py` — verify EVERY intermediate combinatorial/local inequality from scratch, not just the final rational deficit!).
   - Integer variance floors for one 8-set and a disjoint pair of 8-sets, exact Cauchy-Schwarz / rational multiplier `t = 19/68` (plus verify optimality/slack across nearby denominators), certifying `M = 65,720` fails by exact `531063658125/1156 > 0`, therefore `A(27,6,11) <= 65,719`.
   - Emits deterministic `a27_6_11_certificates.json`.
2. `independent_checks.py` — zero-shared-code independent verifier (0 shared `def`s, 0 shared lines `>=30` chars with `verify_a27_6_11.py`) re-deriving every step via an independent integer-quadratic / cleared-denominator formulation (`1156 * LHS < 1156 * RHS` in pure `int` arithmetic with zero `Fraction` objects!).
3. `A27_6_11.lean` (optional bonus ONLY if standalone zero-Mathlib Lean 4 file compiles in `<15s` with `lean` + `$HOME/.local/bin/leanchecker --fresh` with 0 `sorry`/0 `axiom` — verify exact cleared-denominator integer theorem `M <= 65719`!). If Lean is included, verify `leanchecker --fresh` RC=0 and record in receipt.
4. `mutate_a27_6_11.py` — comprehensive mutation suite (>=30 semantic logic + data + boundary + prose + refusal mutations; 100% killed by genuine semantic checks, 0 crash-as-kill, 0 survivors).
5. `run_r4.py` — supports `--write` and `--check` (safe on read-only snapshots!), runs `verify_a27_6_11.py`, `independent_checks.py`, and `mutate_a27_6_11.py` across all 3 `-I` modes (`-I -B`, `-I -O -B`, `-I -B -W error`), asserts byte-identical stdout, empty stderr, `PYCACHE=0`, and writes/checks `R4_RECEIPT.json` and `SHA256SUMS.txt`.
6. `MANUSCRIPT.md` & `README.md` — clean publication-grade mathematical exposition passing `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (`verify_apros_gate.py --dupes --strict 0/0`), zero internal IDs (`LPI-*`, `SOP-*`, `ASTRA-*`, `OPUS-*`, `Track S*`), zero `/home/` paths, zero em/en dashes (`—`/`–`), zero `@`-mentions.

## Final Verification & Receipt
- Run `run_r4.py --write` then `run_r4.py --check`, `sha256sum -c SHA256SUMS.txt`, `verify_apros_gate.py --dupes --strict MANUSCRIPT.md README.md` (`0/0`), and confirm `PYCACHE=0`.
- Write a crisp `<=25`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/A27_6_11_PKG_RECEIPT.md` listing exact theorem statement, exact deficit `531063658125/1156`, Lean status (if included), mutation count, `SHA256SUMS.txt` digest, `apros 0/0`, and `PYCACHE=0`.
