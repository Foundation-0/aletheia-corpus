# Focused Independent Delta Verification: Grothendieck Bridge & Exceptional Jordan Geometry Study

You are conducting a focused, independent, blinded delta verification of a repaired read-only pure-mathematics bundle in your current working directory (`.`).

A prior full review confirmed **zero mathematical errors (`P0: 0`)** across all six theorems (Theorems 1 through 6) and verified `grothendieck_bridge_certificates.json` (`sha256: e948cdc87ccf3553f9b14e8d87b7d9e7e5082b19752498ef4163ed5115d8d909`). That prior review raised **3 software-verification items (`P1-1..3`)** and **4 polish items (`P2-1..4`)**. This delta review checks whether all 7 items are genuinely closed with zero regressions.

**Output File (REQUIRED):** Write your complete verdict report to:
`../grothendieck_delta_audit_verdict.md`

**Strict Rules:**
- CPU only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
- Do NOT modify any file inside the read-only snapshot. Run any perturbation or reseal tests strictly on temporary copies under `/tmp/audit_groth_delta/` and **delete `/tmp/audit_groth_delta/` completely** before writing your verdict.
- Line 1 of `../grothendieck_delta_audit_verdict.md` MUST be:
  `VERDICT: <PASS | PASS_WITH_FIXES | FAIL> | P0:<int> | P1:<int> | P2:<int>`

## Verification Checklist

1. **Custody & Replay Integrity:**
   - Run `sha256sum -c SHA256SUMS.txt` and `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2`.
   - Confirm `grothendieck_bridge_certificates.json` still has SHA-256 `e948cdc87ccf3553f9b14e8d87b7d9e7e5082b19752498ef4163ed5115d8d909`.
   - Confirm `PYCACHE=0`, zero bare `assert`s, zero float/complex literals or runtime floats in exact arithmetic, and `8/8 SHA OK` before and after testing.

2. **Closure of All 3 Prior P1 Items:**
   - **P1-1 (Exhaustive facet computation & ray/inequality cone equivalence):** Verify that BOTH `verify_grothendieck_bridge.py` and `independent_checks.py` genuinely enumerate and test all `196,608` signed facet functionals against all `51` primitive rays (not hardcoded constants!), check face ranks (`26`) across all 3 families, verify interior/boundary/exterior cone membership constructively, and clearly distinguish the `51` integer coordinate-lattice rays from the `723` rays over the Coxeter maximal order in prose. On a temp copy, confirm that halving the facet loop (even with a matching halved certificate and fresh `--write`) FAILS!
   - **P1-2 (Theorem 5 end-to-end table-only reconstruction):** Verify that BOTH implementations reconstruct `Q_8^2` starting **only** from the 84 inverse-Lefschetz readings (recovering the binary norm pencil and normalized pair `(A, B)` directly from the table, NOT passed in by the caller), test permuted eigenvalue orders under rational orthogonal conjugation and octonion triality, test singular strata (`h = 0 => Q_8 = 0`, zero division by zero), test the 4-entry shared-triple recovery, and confirm sign ambiguity (`+4` vs `-4`).
   - **P1-3 (Prose numeric bindings & internal source/prose mutants):** Inspect `verify_grothendieck_bridge.py` and `mutate_grothendieck_bridge.py`. Confirm contextual numeric & logical prose checks run BEFORE digest checks, and confirm real source/input mutations inside primary + independent modules plus resealed prose mutations are included and killed (`0` survivors, `0` misattributions, `0` exception-only kills). On disposable copies under `/tmp/audit_groth_delta/`, verify that resealing a changed prose number (e.g., `-512` -> `-521`, `630` -> `640`, `51` -> `53`, or deleting the `h = 0` singular rule) FAILS under a fresh `run_r4.py --write --jobs 2`!

3. **Closure of All 4 Prior P2 Items:**
   - **P2-1:** Verify zero personal account names, host paths, or non-public identifiers across ALL 8 shipped files (including `.py` scripts and `R4_RECEIPT.json`), and confirm `run_r4.py`'s clean-room scanner checks all 8 files.
   - **P2-2:** Confirm `STUDY_REPORT.md` and `R4_RECEIPT.json` include the complete explicit CPU reproduction command, and confirm `run_r4.py` names both required environment variables when run without them.
   - **P2-3:** Confirm `Foundation-0/math0#523` and `Foundation-0/math0#531` are both cited for Theorem 5's question and that novelty tags are appropriately scoped.
   - **P2-4:** Confirm prior tautological checks (`gcd(6, 0) == 6`, redundant ray checks) were replaced by genuine checks and inspect for any newly introduced dead or vacuous checks.

Delete `/tmp/audit_groth_delta/` before writing `../grothendieck_delta_audit_verdict.md`.
