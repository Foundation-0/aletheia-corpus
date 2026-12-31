# Blinded Independent Delta-3 Verification Review — Erdős Problem #36 Minimum Overlap Study

You are an independent, adversarial mathematical and software reviewer conducting a **focused delta-3 verification review** on a read-only snapshot in your current working directory (`.`).

## Scope & Files
- Current working directory (`.`): read-only 7-file manifest bundle (`SHA256SUMS.txt`): `MANUSCRIPT.md`, `STUDY_REPORT.md`, `erdos36_certificates.json`, `verify_erdos36.py`, `mutate_erdos36.py`, `run_r4.py`, `R4_RECEIPT.json`.
- Prior delta-2 verdict (read-only): `../erdos36_min_overlap_delta3_prior_verdict.md`
- Repair summary (read-only): `../erdos36_min_overlap_delta3_repair_summary.md` (note: internal filenames/IDs in the two auxiliary summary files are redacted for blinding; `STUDY_REPORT.md` corresponds to the renamed report file in `.`).
- Output verdict file (ONLY file you may write outside `/tmp`): `../erdos36_min_overlap_delta3_verdict.md`

## Rules
- **CPU-ONLY** (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `--jobs 2`).
- Do NOT write or modify any file inside `.`. Put all temporary scripts, copies, and mutants under `/tmp/audit_e36_delta3/` and **delete `/tmp/audit_e36_delta3/` completely** before writing the final verdict.
- Do NOT trust the repair summary — independently verify every mathematical, verifier, mutator, and text-gate claim from raw code and `/tmp` execution.

## Mandatory Checks
1. **Custody & Integrity:**
   - Verify `sha256sum -c SHA256SUMS.txt` is `7/7 OK` before and after all tests, and `find . -name __pycache__ -o -name "*.pyc"` is empty (`0`).
   - Confirm `erdos36_certificates.json` matches its prior immutable SHA-256 digest byte-identically:
     `84a6e2f584bb0e1ed5739ed8451238701512c8958b706076e2aa4be7a6f9a401`
   - Confirm `R4_RECEIPT.json` and `SHA256SUMS.txt` are mutually consistent.
2. **Independent R4 Replay:**
   - Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2` inside `.` and record the exact output line (`checks`, `mutants killed`, `modes`, `usage tests`, `printed values`, `text changes refused`).
3. **Adversarial Verification of `P1-21`, `P1-22`, and `P2-09` Closures:**
   - Copy `.` into `/tmp/audit_e36_delta3/` and independently inspect and test:
     - **`P1-21` (`bath_floor_exact` cosine charge):** Verify the new 4th analytic case (`cos(pi x)`, 256 cells, `ms = S = [2]`, `g = [0, -2^30, 0]`) mathematically by exact independent arithmetic, AND inject the `abs(a) + abs(b) -> abs(b)` mutation (plus a fresh perturbation on the sine/cosine sign or exact constant) to confirm `verify_erdos36.py` rejects it cleanly and `mutate_erdos36.py` kills mutant 200 with exact check attribution.
     - **`P1-22` (`allowance_exact` nonzero-centre):** Verify both new nonzero-centre (`c = 1/2`) cases mathematically (`eps + eps**2` and `eps + 2*eps**2`) AND inject BOTH `abs(t)` and `c = 0` mutations (plus a fresh `c -> -c` or quadratic-term mutation) to confirm `verify_erdos36.py` rejects each cleanly and `mutate_erdos36.py` kills mutants 201 and 202 with exact check attribution.
     - **`P2-09` (Sonny `|h| < 0.006` source attribution):** Verify `run_r4.py` tracks `sonny_h = 6/1000` (`source [6]`, relation `is 3`) independently of `hull_e = 3/512`, AND verify single-occurrence text edits to `0.006` and the hull tolerance are each rejected cleanly.
4. **Regression & Consistency Sweep:**
   - Verify no regressions to `P1-01..P1-20`, `P2-01..P2-08`, clean-room hygiene, or prose/number consistency across `MANUSCRIPT.md` and `STUDY_REPORT.md` (including confirming whether the updated mutant count `202` is consistent everywhere).

## Output Format
Write `../erdos36_min_overlap_delta3_verdict.md` starting with a crisp header line:
`VERDICT: PASS | P0:0 | P1:0 | P2:0` (or `VERDICT: PASS_WITH_FIXES | P0:... | P1:... | P2:...` or `VERDICT: FAIL | ...`)
followed by concise evidence tables covering Checks 1–4, exact command outputs, and any findings (if none, state `0 open findings`).
