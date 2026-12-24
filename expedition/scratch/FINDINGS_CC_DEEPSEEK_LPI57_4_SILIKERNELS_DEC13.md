# FINDINGS: EXP-LPI57-4 (`Moissanite-Labs/silikernels` — `ring_doorbell_gumbel_guard/`)

- **PR:** https://github.com/Moissanite-Labs/silikernels/pull/31 (`feat/lagged-epoch-doorbell-gumbel-guard`)
- **HEAD SHA:** `40027b94876b83bfcac819b0931c8774c63d6896` (10 new files in `ring_doorbell_gumbel_guard/`, 0 existing files modified)
- **Canonical Certificate:** `PAYLOAD_SHA256=6675cadd7802176e521e28d71dd40a12dc47f30ecf8af628c7c2ed6565ae46a0` (`stdout_sha256=64fdc054eaf9608f494cdfc7e8068d6993b3e6a6edde17545f8b0e4517a872a6`)
- **Lean 4.36.0 (`ring_doorbell_gumbel_guard/lean/RingDoorbellGumbelGuard.lean`):**
  - **74/74** universally quantified theorems over native `Nat.mod` (`%`) and signed heterogeneous `ExactRat`, pure `Init` (`packages = []`, minimal `prelude` + 5 `Init.*` submodules), `0` `sorry`/`axiom`/`native_decide`/`Classical.choice`, **74/74 `#print axioms` = `[]`**.
  - Covers: `doorbell_no_alias` ($R \ge \mathrm{lag}_{\max}+2$), `doorbell_active_window_pairwise_distinct`, `window_slot_bijection` on `< R`, boundary sharpness collision at $R = \mathrm{lag}_{\max}+1$, `doorbell_capacity_necessary_and_sufficient` ($\iff$), `epoch64_wrap_free_step`, `gumbel_0ulp_dominance`, `gumbel_argmax_unique`, `gumbel_zero_ulp_cross_impl_invariance`, `perturbation_margin_preserves_order`, `symmetric_eps_margin_preservation`, and `gumbel_overlap_admits_winner_flip`.
  - `lake build` `RC=0` (0 warnings); `leanchecker --fresh RingDoorbellGumbelGuard` `RC=0`, elapsed **`1.109s`**, peak RSS **`142.55 MiB`** (`<200 MiB`).
- **Exact Python Oracle (`ring_doorbell_gumbel_guard/verify.py`):**
  - Pure stdlib (`int`, `fractions.Fraction`), `0` bare `assert`s; 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical (`582 B`).
  - Ring oracle: `6` valid configs, `6,144` steps, `20,070` slot checks, `96` bijection checks, `0` collisions; `6/6` sharpness witnesses at $R = \mathrm{lag}_{\max}+1$; `108/108` exhaustive `iff`.
  - Gumbel 0-ULP oracle: `24` cases (`16` certified, `8` rejected near-ties, `16/16` perturbation-safe).
  - Isolated IEEE-754 rounding-cliff negative controls (`0.5 ULP` exact margin, 0 libm): both `binary32` and `binary64` flip strictly (`LTR=1, RTL=0, EXACT=0, GUARD_NEARTIE=0, GUARD_CERT=1`).
- **Independent Strict C11 (`ring_doorbell_gumbel_guard/verify.c`):**
  - Standalone JSON DOM + FIPS 180-4 SHA-256 + overflow-checked `__int128` recomputation; clean under `-std=c11 -O3 -Wall -Wextra -Werror -pedantic` and `-O1 -g -fsanitize=address,undefined`; byte-identical stdout to `verify.py`.
  - O3 throughput (`--bench 200`): `9,664,000` checks in `0.064481s` = **`149,874,114` checks/s** (`~149.9M checks/s`).
- **Mutation & Tamper Suite:** **`72/72` mutants killed across `8` tamper classes** independently in both Python and C11 (`0` false accepts).
- **End-to-End & Audit:** `./ring_doorbell_gumbel_guard/check.sh` `PASS`; `aletheia audit-check ring_doorbell_gumbel_guard --safety-scan --include-host-hygiene --lean-audit --scripts verify.py --json` -> **`PASS`** (`0` findings across 10 files); `apros` README (`0` internal IDs/host paths/AI names/secrets); `.commandcode/`, `.lake/`, binaries, `__pycache__`, and `/tmp/work_lpi57_4_silikernels` removed.
- **CI Status (`gh pr checks 31`):** `19/22` passed (`CI/cpu-build-and-hygiene`, `CodeQL`, `Exact16`, `Monarch-2`, `HoloSphere`, `Sloane`, `CTA-SMEM` green; `0` failing, `0` cancelled, `3` pending `Verify V720`).
