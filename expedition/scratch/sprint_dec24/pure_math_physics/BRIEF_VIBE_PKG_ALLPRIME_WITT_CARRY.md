# VIBE-PKG-ALLPRIME-WITT-CARRY · Package All-Prime Witt Carry Obstruction & Converse Refutation into R4 PR-Ready Bundle

## Source Material (Read Primary Proofs First!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra92_fallback_witt_mod4/ASTRA92_BATCH2_FULL_REPORT.md` (sections covering `v32`, `v34`, binary 28-term Fano $3\times 7\times 7$ witness with tangent rank `146/147` and dual pairing `1`, complementary affine fibers disproving the global-separation converse, all-prime $10p+2$-term construction in $3\times(2p+2)\times(2p+2)$ with pairing $-1$, vanishing through length 7 and at any length with a thin mode, placing binary first separating length in $[8, 28]$)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra92_fallback_witt_mod4/verify_fallback_batch2.py`

## Target Clean Directory
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/allprime_witt_carry_obstruction/`

## Deliverables Inside Target Directory
1. `verify_witt_carry.py` — primary exact-arithmetic verifier (stdlib `int`, `fractions.Fraction` only; zero floats, zero bare `assert`s). Explicitly verifies from scratch:
   - The binary 28-term Fano witness in $3\times 7\times 7$: exact tangent rank `146/147`, exact dual pairing `1 mod 2`, AND explicit complementary affine fibers certifying identical global union (disproving the claimed global-separation converse!).
   - The odd-prime $10p+2$-term construction in $3\times(2p+2)\times(2p+2)$ across concrete primes $p \in \{3, 5, 7, 11\}$ (exact tangent rank deficit and dual pairing $-1 \bmod p$), plus the exact general algebraic proof in `MANUSCRIPT.md` for all odd primes $p$.
   - Exact vanishing of all 3-factor Witt carry classes through length 7 and at any length when one mode has dimension $\le 2$ (thin-mode vanishing).
   - Emits deterministic `witt_carry_certificates.json`.
2. `independent_checks.py` — zero-shared-code independent verifier (0 shared `def`s, 0 shared lines `>=30` chars with `verify_witt_carry.py`) independently reconstructing the Fano incidence witness, finite-field Gaussian elimination over $\mathbb{F}_p$, dual pairing, affine fiber equality, and odd-prime family checks.
3. `mutate_witt_carry.py` — comprehensive mutation suite (>=30 semantic logic + data + boundary + prose + refusal mutations; 100% killed by genuine semantic checks, 0 crash-as-kill, 0 survivors).
4. `run_r4.py` — supports `--write` and `--check` (safe on read-only snapshots!), runs `verify_witt_carry.py`, `independent_checks.py`, and `mutate_witt_carry.py` across all 3 `-I` modes (`-I -B`, `-I -O -B`, `-I -B -W error`), asserts byte-identical stdout, empty stderr, `PYCACHE=0`, and writes/checks `R4_RECEIPT.json` and `SHA256SUMS.txt`.
5. `MANUSCRIPT.md` & `README.md` — clean publication-grade mathematical exposition passing `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (`verify_apros_gate.py --dupes --strict 0/0`), zero internal IDs (`LPI-*`, `SOP-*`, `ASTRA-*`, `OPUS-*`, `v32`, `v34`, `Track S*`), zero `/home/` paths, zero em/en dashes (`—`/`–`), zero `@`-mentions.

## Final Verification & Receipt
- Run `run_r4.py --write` then `run_r4.py --check`, `sha256sum -c SHA256SUMS.txt`, `verify_apros_gate.py --dupes --strict MANUSCRIPT.md README.md` (`0/0`), and confirm `PYCACHE=0`.
- Write a crisp `<=25`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/WITT_CARRY_PKG_RECEIPT.md` listing exact theorems verified, primes tested, mutation kill count, `SHA256SUMS.txt` digest, `apros 0/0`, and `PYCACHE=0`.
