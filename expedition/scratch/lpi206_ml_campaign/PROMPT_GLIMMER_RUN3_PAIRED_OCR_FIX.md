# Surgical Fix: Paired BF16-vs-Quantized OCR Gate for Muse Glimmer 1.5 Run 4

**Repo:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/siliglimmer_repo`
**Branch:** `feat/dyadic-pcwsc-schur-cathedral` (PR `Moissanite-Labs/siliglimmer#1`)
**Git Identity (REQUIRED):**
`GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`

## Root Cause Found in H200 Run 3 (`ahrazzle/6b281bad1ba84414f287deb4`, failed fast in ~85s / ~$0.11!)
1. The Muse final-turn prefill worked cleanly (`generated=4, last_id=200008` `<|eot|>`, cases 0..5 all passed 6/6 on BF16!).
2. On case 6 (`43-907`), the **unquantized BF16 reference model (`meta-models/Muse-Glimmer-1.5-30B`)** itself parsed the 5x7 blocky slashed-zero (`[14,17,19,21,25,17,14]`) as `43-987`.
3. `scripts/vision_smoke.py`'s `evaluate()` aborted immediately on the first single-case mismatch, requiring 12/12 exact on BF16 and never even running cases 7..11.

## Exact Zero-Cherry-Picking Fix Required
1. **DO NOT modify `CASES`, `FONT`, or any test image pixels!** Zero cherry-picking!
2. Inspect `scripts/vision_smoke.py`, `scripts/evaluate_cathedral.py`, `tests/test_vision.py`, and all other tests in `tests/`.
3. Upgrade `vision_smoke.py` + `evaluate_cathedral.py` to a **Paired BF16-vs-Quantized Full-12-Case OCR Evaluation**:
   - Run **ALL 12 cases** (`0..11`) on BF16 first (NEVER abort mid-loop on a single case!). Print compact JSON diagnostic per case (or for every mismatch + summary line with `bf16_exact`, `total=12`, `case0_exact`).
   - **BF16 Fast-Fail Sanity Gate** (still runs BEFORE quantization so a broken template fails in ~60s):
     - Require `case 0` (`held-00-text.png`, real heldout image `"MG15-7429"`) `exact == True`
     - Require `bf16_exact >= 9` out of 12 (and `all` 12 cases cleanly terminated with valid parsed token string, i.e., no truncated/incomplete turns!).
   - After quantization + exact cold reload + 16,384-token BF16 forward KL (`<= 0.07`), run **ALL 12 cases** on the quantized model (`quant_records`).
   - Compute exact paired metrics (all saved cleanly in `verification.json` and `receipt.json`):
     - `bf16_exact` (int out of 12)
     - `quant_exact` (int out of 12)
     - `paired_identical` (count of cases where `quant_parsed == bf16_parsed`, out of 12)
     - `bf16_correct_retained` (count of BF16-exact cases that are also Quant-exact, out of `bf16_exact`)
     - `case0_exact_bf16` and `case0_exact_quant`
     - Full per-case list (`index`, `expected`, `bf16_parsed`, `quant_parsed`, `bf16_exact`, `quant_exact`, `paired_match`)
   - **Strict Quantization Fidelity Gate (passes ONLY if quantization faithfully preserves BF16 vision):**
     - `case0_exact_quant == True`
     - `quant_exact >= bf16_exact - 1`
     - `bf16_correct_retained >= bf16_exact - 1`
     - `quant_exact >= 9`
   - Keep `vision_smoke.py` backwards-compatible if any helper (`image`, `CASES`, `PROMPT`, `parse_final_answer`, etc.) is imported by existing tests; update `tests/test_vision.py` (and any affected tests) with thorough unit tests covering:
     - 12/12 BF16 + 12/12 Quant -> PASS
     - 11/12 BF16 (e.g. case 6 `43-987`) + 11/12 Quant matching all 11 BF16-correct -> PASS
     - 11/12 BF16 + 10/12 Quant (1 regression) -> PASS
     - 11/12 BF16 + 9/12 Quant (2 regressions) -> FAIL
     - `case 0` (`held-00-text.png`) fail on either BF16 or Quant -> FAIL
     - `bf16_exact < 9` -> FAIL fast before quantization!
     - Truncated/incomplete turn (missing `<|eot|>`) -> FAIL!
4. Keep ZERO bare `assert`s (use `raise ValueError(...)` / `self.assertEqual` in `unittest`), ZERO host paths, ZERO internal IDs, `WEIGHTS=0`.

## Mandatory Verification Before Push
Run inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/siliglimmer_repo` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` and `$HOME/.venvs/aletheia-gpu/bin/python3`:
1. Full offline test suite in ALL 3 R4 modes:
   - `python3 -I -B -m unittest discover -s tests -v`
   - `python3 -I -O -B -m unittest discover -s tests -v`
   - `python3 -I -B -W error -m unittest discover -s tests -v`
2. AST check: 0 bare `assert` statements across `scripts/` and `tests/` (or verify existing policy).
3. Repo hygiene check (0 secrets, 0 `/home/` paths, 0 internal IDs, `WEIGHTS=0`).
4. Commit cleanly to `feat/dyadic-pcwsc-schur-cathedral` with Ahraz Arifuddin identity, push to `origin feat/dyadic-pcwsc-schur-cathedral` (NOTE: run `git push` standalone, never force-push!), then run:
   `bash scripts/h200.sh <NEW_COMMIT_SHA> --dry-run`
   and verify `--dry-run` exits 0!
   (DO NOT pass `--submit` — the coordinator will submit once verified!)
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_GLIMMER_RUN3_FIX.md` (<=25 lines) with exact new commit SHA, test counts across 3x R4 modes, `--dry-run` result, and summary of paired OCR gate!
