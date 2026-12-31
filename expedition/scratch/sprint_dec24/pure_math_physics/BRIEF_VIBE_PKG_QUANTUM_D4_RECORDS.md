# VIBE-PKG-QUANTUM-D4-RECORDS · Exact R4 PR-Ready Upgrade Package: Quantum D=4 Ceilings (n=19,21,23,25 -> 121735, 490504, 1973810, 7934894) + Classical A(18,6) <= 680

## Primary Sources (Read Before Writing Any Code)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra95_opus55_batch5/ASTRA95_BATCH5_FULL_REPORT.md` (Section 1: Classical Terwilliger `A(18,6) <= 680`; Section 8: Quantum codes `D=4` ceilings at `n=19,21,23,25` lowered to `121735, 490504, 1973810, 7934894`!).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra95_opus55_batch5/verify_batch5_meta_audit.py` (exact verification logic and references to underlying bundle certificates in `astra37_quantum_codes_sdp` / `classical_terwilliger`).
3. Inspect the referenced certificate/source bundles on disk (read-only!) under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/` so all exact rational/integer certificates, SDP dual variables, PSD checks, and Grassl/Brouwer comparisons are 100% primary-source verified!

## Mission
Build a complete, self-contained, PR-ready R4 verification bundle inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/quantum_d4_and_a18_6_records/` containing:
1. **`verify_quantum_d4_and_a18_6.py`** — Exact-arithmetic verifier (`int`, `fractions.Fraction`, `math.isqrt` ONLY; zero floats, zero bare `assert`s, zero external dependencies) certifying:
   - Quantum `((n, K, 4))_2` upper bounds: `n=19 -> K <= 121735`, `n=21 -> K <= 490504`, `n=23 -> K <= 1973810`, `n=25 -> K <= 7934894` (exact rational dual/PSD/Krawtchouk certificates, exact scaled gap floors, proving exclusion of `K_ceil + 1` and all larger `K`).
   - Classical binary code upper bound `A(18, 6) <= 680` (exact rational Terwilliger/H2 certificate + exact exclusion of `681` and all larger sizes).
   - Strictly READ-ONLY in default / `--check` mode (NEVER writes/modifies certificate JSON unless explicit `--write` flag is passed!).
2. **`independent_oracle.py`** — Genuinely independent zero-shared-code exact integer/rational verifier (orthogonal exact linear algebra / LDL^T / Sylvester principal-minor PSD check, zero floats, zero bare `assert`s) confirming every single bound and certificate independently.
3. **`mutate_records.py`** — `>= 30` genuine semantic mathematical/logic mutations (NEVER editing assertions! Every mutant must alter underlying Krawtchouk/Terwilliger coefficients, PSD diagonal/off-diagonal entries, parity/dimension bounds, or certificate parameters). Strictly exclude unexpected exceptions (`RuntimeError`, `TypeError`, `KeyError`, `ZeroDivisionError`, `AttributeError`, `NameError`, `SyntaxError`) from counting as semantic kills (`0` crash-as-kill!).
4. **`run_r4.py`** supporting `--write` and `--check`:
   - `--check` MUST be 100% READ-ONLY (never write/modify certificates, receipts, or `SHA256SUMS.txt`; fail cleanly if any certificate or receipt is corrupted `{}` or `null`!).
   - Enforces byte-identical stdout and empty stderr across `-I -B`, `-I -O -B`, `-I -B -W error` on primary verifier, independent oracle, and mutation suite.
   - Enforces COMPLETE bundle file inventory coverage in `SHA256SUMS.txt` (every file in the directory except `SHA256SUMS.txt` itself) and strict non-null canonical `R4_RECEIPT.json` validation.
   - Includes a real host-path (`/home/`, `/Users/`) and internal-ID (`LPI-`, `ASTRA-`, `OPUS-`, `VIBE-`, `SOL-`, `SOP-`, `EXP-Q`) cleanliness scanner + refusal tests.
5. **`README.md` & `MANUSCRIPT.md`** — Rigorous, honest publication-grade writeup (following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: Raz's voice, zero em/en dashes or spaced `--`, zero internal IDs, zero `/home/` paths, zero `@`-mentions, honest Law-4 prior-art comparisons against Grassl/Brouwer tables without unverified global-record claims). Run:
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md`
   and confirm **`0` failures, `0` warnings**!
6. Seal and verify:
   - `python3 -I -B run_r4.py --write` -> exit 0
   - `python3 -I -B run_r4.py --check` -> exit 0 (strictly read-only!)
   - `python3 -I -O -B run_r4.py --check` -> exit 0
   - `python3 -I -B -W error run_r4.py --check` -> exit 0
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK
   - Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
   - Do NOT push branches or open any GitHub PR yet (blinded audit comes next).
7. Write a concise `<= 25`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/QUANTUM_D4_A18_6_PKG_RECEIPT.md`.
