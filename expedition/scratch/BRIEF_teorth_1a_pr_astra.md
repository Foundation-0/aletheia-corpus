# LPI-128 — Verified Upstream Record PR to `teorth/optimizationproblems` (Constant 1a: $C_{1a} < 1.502664611731$)

You are an autonomous frontier mathematician and verification engineer working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition`.
**PI EXPLICIT `SOP-23` SIGN-OFF GRANTED** on 2026-12-18 to open ONE verified, ultra-clean upstream PR to **`teorth/optimizationproblems`** updating the upper bound on the **First Autoconvolution Constant (`1a` / $C_{1a}$)** from our verified exact rational certificate in **[Foundation-0/math0#170](https://github.com/Foundation-0/math0/pull/170)** (`cb57821f0821e95359f43aadda2388d64f87ad63`).

## 1. Strict Preflight & Live Competition Check (FAIL-CLOSED!)
1. Inspect live **`teorth/optimizationproblems`** via `gh api`:
   - Read `README.md`, `CONTRIBUTING.md`, `LICENSE`, `constants/1a.md`, ALL verification/CI workflows (`.github/workflows/*`), and ALL scripts used to check `1a` submissions.
   - Check **EVERY open PR and recent merged PR** touching `1a` (including `#1072` Kang's 524,288-cell submission AND any newer PRs opened up to this exact minute!).
   - Verify our exact rational certificate (`C_{1a} < 1.502664611731`, located in `Foundation-0/math0` branch `feat/erdos-901-840-hypergraph-sidon` under `erdos_901_840/` AND locally in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/wave2d_901_840/`) **strictly beats EVERY current `main` entry AND every open PR on `teorth/optimizationproblems`!**
   - **If a brand-new PR or `main` commit already beats `1.502664611731`:** Attempt a clean exact rational refinement on the same grid (or refined split) ONLY if it strictly beats the live leader and passes full exact verification; otherwise DO NOT open a losing PR — halt cleanly and report `STATUS=OUTDATED_BY_NEWER_PR`!
2. **Independent Zero-Shared-Code Exact Verification:**
   - Clone `Foundation-0/math0` branch `feat/erdos-901-840-hypergraph-sidon` into `/tmp/teorth_1a_src` (read-only reference) AND fork/clone `teorth/optimizationproblems` under `ahrazzle/optimizationproblems` into `/tmp/teorth_1a_work`.
   - Extract the exact step-function weights from `erdos_901_840/` (and check `ERDOS_901_840_CERT.json`).
   - Run **BOTH**:
     (a) `teorth/optimizationproblems`'s **OWN official verifier/checker script** (exact repo workflow commands!) on our exact submission, AND
     (b) An **independent zero-shared-code exact `int` / `fractions.Fraction` verifier** checking non-negativity, exact sum/normalization, EVERY autoconvolution index $k = 0 \dots 2N-2$, exact rational maximum $M = \max_k (f * f)_k$, and exact rational comparison strictly below both `main` (`Wright`) and `#1072` (`Kang`)!
   - Confirm `0` floats in core verification, `0` bare `assert`s, `3x` R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).

## 2. Exact Repo Conventions, `apros` Voice & Hygiene (STRICT!)
- Follow `teorth/optimizationproblems`'s EXACT conventions (file layout, JSON/data/markdown formatting, commit conventions, table precision, contributor attribution, citation of Kang `#1072` / Wright / prior grid if derived from Kang's 524,288-cell grid — be 100% transparent and generous with credit to Kang and Wright!).
- Author/committer: `Ahraz Arifuddin <shahid@askaconsult.com>`.
- Apply `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` to the PR title, PR body, and any markdown notes: concise, mathematically direct, zero fluff, zero hype, transparent about method (exact unequal-halves split boundary optimization on the 524,288-cell grid) and independent exact-rational verification.
- **ZERO** internal IDs (`LPI-*`, `SOP-*`, `STRIKE-*`, `Wave`, `O01`, `P702`, `CS-*`, `EXP-*`), **ZERO** host paths (`[REDACTED_SECRET:unix_home_path]`), **ZERO** AI vendor/model names, **ZERO** `Co-Authored-By`, **ZERO** `__pycache__`, **ZERO** large unnecessary binaries unless required by `teorth/optimizationproblems` schema (check exact file-size limits / format in existing `1a` PRs!).
- Push branch (e.g. `1a-upper-bound-improvement`) to `ahrazzle/optimizationproblems` and open PR against `teorth/optimizationproblems` `main`.
- Verify PR URL, `MERGEABLE`, diff cleanliness, and GitHub Actions CI status (`gh pr checks`).
- Remove `/tmp/teorth_1a_src` and `/tmp/teorth_1a_work` via `shutil.rmtree` (`CLEANUP_OK=YES`).

## 3. Deliverables & Receipt
- Save a concise verification log in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_1a_pr/VERIFICATION.md`.
- Write exact 1-per-line receipt (`<=22L`) to BOTH:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_1a_pr_receipt.txt`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_1a_pr_ext_receipt.txt`
  Include: `PR_URL`, `FORK_BRANCH`, `SHA`, `OLD_MAIN_BOUND`, `COMPETING_OPEN_PR_BOUND`, `NEW_EXACT_BOUND_DECIMAL`, `NEW_EXACT_BOUND_RATIONAL_SHA256`, `IMPROVEMENT_OVER_BEST`, `OFFICIAL_REPO_VERIFIER=PASS`, `INDEPENDENT_EXACT_ORACLE=PASS`, `R4_PARITY=3/3`, `CORE_FLOATS=0`, `BARE_ASSERTS=0`, `PYCACHE=0`, `HYGIENE=PASS`, `CI_STATUS`, `MERGEABLE`, `CLEANUP_OK=YES`, `REPORT_PATH`.
