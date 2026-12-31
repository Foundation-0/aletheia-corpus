# Targeted CPU-Only Repair Brief: `ASTRA-85B-REPAIR` (Closing Blinded Audit `P1-1..2` & `P2-1..3`)

**Working Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/astra85_nvidia_quant_rl_ssm`
**Audit Verdict Reference:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/AUDIT_ASTRA85_VERDICT.md`

An independent cross-family blinded audit confirmed **`P0: 0`** — all 224 zero-shared-code exact mathematical checks and all 125 independent raw-JSON ledger checks passed with zero mathematical or empirical errors and full honesty on every failed gate! Five clean software-verification and hygiene items (`P1-1..2`, `P2-1..3`) remain to close before shipping to `Moissanite-Labs/weft-loom`.

**ABSOLUTE IMMUTABILITY & CPU-ONLY CONSTRAINTS:**
- **CPU ONLY (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`). DO NOT RE-RUN THE GPU SCRIPT!**
- **DO NOT MODIFY `gpu_results.json`, `DESIGN.md`, OR `gpu_validate_nvidia_convergence.py`!** Why: `gpu_results.json` (`sha256: d34da1ab578dd7ea345dac8af751bd86f9f02ba72c2c18e6ddd97ca39833fc76`) embeds the exact SHA-256 hashes of both `DESIGN.md` and `gpu_validate_nvidia_convergence.py` collected during the single guarded `SM_86` run! All three files MUST remain **100% byte-identical**!
- Always run Python with `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B`. Verify `PYCACHE=0` everywhere (`find . -name __pycache__ -o -name "*.pyc" | wc -l` == `0`).
- Zero bare `assert`s, zero float/complex literals in CPU exact modules (`exact.py`, `verify_nvidia_convergence.py`, `report.py`, `run_r4.py`, `mutate_nvidia_convergence.py`, `assemble.py`).

## Exact Items to Close (All 5 Required)

### P1-1 — Bind Static Prose Literals, Cross-Check `DESIGN.md` Gates & Pin Exact Mutant Count
1. **Eliminate unbound static prose literals in `report.py`:** Audit EVERY numeric literal, fraction (such as `209/1000`, `7/125`, `103/500`, `3/64`, `71/128`, `467/64`, `436736`, `166`, `2147483649`, `262145`, `1/8`, `2a`, seed count `3`, etc.), and verdict label inside `report.py`'s document templates, and render them dynamically from the live certificate/oracle data structure `c` rather than hardcoding static text copies that could contradict computed fields!
2. **Cross-check `DESIGN.md` preregistered gates inside `verify_nvidia_convergence.py`:** Parse the preregistered thresholds (`1e-10`, `0.05`, `1e-6`, `1e-5`, `1e-3`, `0.1`, `1e-12`, seed list `[1729, 2718, 3141]`, `4 GiB` / `50 MiB` telemetry limits) directly out of `DESIGN.md` AND assert that `verify_nvidia_convergence.py`'s live gate constants match `DESIGN.md` verbatim (so weakening a threshold in `verify_nvidia_convergence.py` without contradicting immutable `DESIGN.md` immediately FAILS even under `--write`!) — AND cross-check `gpu_results.json["design"] == sha256(DESIGN.md)` and `gpu_results.json["source"] == sha256(gpu_validate_nvidia_convergence.py)` inside `verify_nvidia_convergence.py`!
3. **Pin the exact mutant count** inside `run_r4.py` / `mutate_nvidia_convergence.py` (do NOT allow `>= 70` silent drops — require exact equality with the expected total mutant count!).
4. **Independent CPU cross-check module (`independent_checks.py`):** Add a zero-shared-code independent exact verifier module (optional or integrated into `verify_nvidia_convergence.py` / `run_r4.py`, re-deriving key exact witnesses like full/spike suprema, binary ratio variance `1/8`, int32 overflow `2147483649`/`262145`, `det = 3/64`, WY final state `(71/128, 467/64)`, rotation discrepancy `209/1000`, and upward-scale E2 fixed point `54` independently of `exact.py` so mutating `exact.py` AND running `assemble.py` + `--write` STILL immediately fails against `independent_checks.py`!).

### P1-2 — Add Genuine Source-Code Logic Mutations Inside `exact.py`, `verify_nvidia_convergence.py`, and `report.py`
- Extend `mutate_nvidia_convergence.py` so that in addition to the existing 176 certificate/document/telemetry mutations, it runs a comprehensive suite of **source-code logic mutations** (at least 25–35 targeted source edits across `exact.py`, `verify_nvidia_convergence.py`, `report.py`, and `independent_checks.py`) executed cleanly on disposable temporary copies (deleted cleanly after each trial!) with exact diagnostic attribution (`0` survivors, `0` misattributions, `0` exception-only kills)!
- Cover specifically:
  - Formula perturbations inside `exact.py` (e.g., `2*cap*gap` -> `cap*gap` in full_sup, spike sup background term, ratio variance formula, int32 overflow threshold, characteristic polynomial det, WY recurrence update, rank-1 downdate singularity, rotation discrepancy formula, deletion bound `2a`, upward-scale E2 ratchet threshold).
  - Gate/threshold perturbations inside `verify_nvidia_convergence.py` (e.g., weakening `1e-10` -> `1e-6`, `0.05` -> `0.1`, `1e-6` -> `1e-5`, `0.1` -> `0.5`, dropping a seed check, dropping `DESIGN.md` cross-check, weakening `SEAL` check).
  - Ledger direction-sign flip and static-vs-rendered prose checks inside `report.py` (confirming even `assemble.py` + `run_r4.py --write` rejects coordinated falsification when tested against `independent_checks.py` / `DESIGN.md`!).
- Keep full `run_r4.py --check --jobs 2` wall time reasonable (under ~60–90s).

### P2-1 — Add Upward-E2 Double-Precision Observation-Arm Disclaimer to `STUDY_REPORT.md`
- Update `report.py` so `STUDY_REPORT.md` includes the exact same honest double-precision observation-arm disclaimer for the upward-scale E2 drift arm that `MANUSCRIPT.md` already has (explicitly clarifying that upward E2 used float64 updates to keep the overflowing trajectory finite and observable, rather than leaving the misleading sentence implying all three drift arms used single-precision updates).

### P2-2 — Document Frozen GPU Script Guard Requirement Honestly (Without Editing Frozen GPU Script)
- Since `gpu_validate_nvidia_convergence.py` is hash-pinned inside immutable `gpu_results.json`, do NOT edit `gpu_validate_nvidia_convergence.py`. Instead, document clearly in `STUDY_REPORT.md` (and `MANUSCRIPT.md` reproducibility note) that CPU verification runs standalone via `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2`, while re-executing the archived GPU script requires running under a host resource guard that sets its required guard environment variable (stating honestly that the archived script is kept unmodified to preserve its exact `gpu_results.json` custody hash!).

### P2-3 — Scrub Internal Tokens from ALL CPU Scripts & Expand Clean-Room Scan
- Remove `"ASTRA-85"`, `"astra|lpi[-_ ]?446"`, and `"ASTRA85_RECEIPT.md"` from `run_r4.py`, `mutate_nvidia_convergence.py`, and `verify_nvidia_convergence.py`!
  - Use generic structural identifiers in negative leak tests (e.g., `"INTERNAL-99"`, `"[REDACTED_SECRET:unix_home_path]"`, `"\u2014"`) and generic regex patterns (`r"internal[-_ ]?[0-9]+|track[-_ ]?[0-9]+"`, `r"/home/[A-Za-z0-9._-]+/"`, `r"/Users/[A-Za-z0-9._-]+/"`).
  - Use `"VERIFICATION_RECEIPT.md"` (or allow `*_RECEIPT.md`? Better: whitelist `"ASTRA85B_REPAIR_RECEIPT.md"`? NO — don't put `ASTRA` in `run_r4.py`! Simply keep local receipts in the parent directory `../ASTRA85B_REPAIR_RECEIPT.md`, OR whitelist generic `"LOCAL_RECEIPT.md"` so ZERO codenames appear in `run_r4.py`!).
- Expand `run_r4.py`'s clean-room hygiene check to scan **ALL CPU scripts and JSON/prose files** for actual host paths (`/home/<real-user>`, `/Users/<real-user>`), personal account names, and internal model/workflow codenames (`astra`, `opus`, `claude`, `codex`, `gemini`, `mistral`, `lpi-`, `sop-`, `exp-`, etc., using careful pattern checks so device-stack tokens like `cuda`/`torch`/`nvml` in `gpu_validate_nvidia_convergence.py` and `gpu_results.json` are properly scoped!).

## Final Verification & Receipt
1. Re-generate docs & cert cleanly (`assemble.py` if needed) and run:
   ```bash
   CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 2
   CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2
   sha256sum -c SHA256SUMS.txt
   ```
2. Verify that ALL THREE immutable files kept their EXACT original SHA-256 digests:
   - `gpu_results.json`: `d34da1ab578dd7ea345dac8af751bd86f9f02ba72c2c18e6ddd97ca39833fc76`
   - `DESIGN.md`: `0b2afe8bb8f65cbbbac9e33533f749f631056a6c572f3388d90916a076cd15c3`
   - `gpu_validate_nvidia_convergence.py`: `9bcde7b6ad20ac34ae0c05806e4713ff9c8adfb8f1ea62efe4f33c5b9f4025e1`
3. Verify `PYCACHE=0` and zero model/codename/username leaks across ALL tracked files (`rg -i "astra|lpi|opus|claude|codex|gemini|mistral|shahid|/home/"` returns clean!).
4. Write the local receipt to the **parent directory** (so the study directory itself has ZERO untracked files!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/ASTRA85B_REPAIR_RECEIPT.md`
   summarizing each of the 5 closures (`P1-1..2`, `P2-1..3`), exact R4 counts, wall time, confirmation of the 3 immutable GPU-custody SHA-256s, and full `SHA256SUMS.txt`.
