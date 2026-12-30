# Ship Double-Family-Audited N1 Kagome SAW Connective Constant Breakthrough to `Foundation-0/math0`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md` FIRST before writing any prose (`README.md`, `REPORT.md`, `PRIOR_ART_SAW_CONNECTIVE.md`, PR title/body).

## Mission

Package and ship a clean, laser-focused, double-family-audited PR to **`Foundation-0/math0`** at path:
- `studies/saw-kagome-conflicting-detours/`
- Branch: `feat/saw-kagome-conflicting-detours` (from `main`)

Strictly CPU-only (`CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1`). Zero GPU, zero Lean. Stage your clone under `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/math0_kagome_saw/` and verify in a second fresh clone `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/math0_kagome_saw_verify/` (NEVER `/tmp`), and DELETE BOTH stage directories after fresh-clone verification passes!

## Read-Only Source Inputs (DO NOT MODIFY!)

1. Primary deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra27_saw_connective/`
   - `ASTRA27_SAW_CONNECTIVE_REPORT.md`
   - `PRIOR_ART_SAW_CONNECTIVE.md`
   - `verify_saw_bounds.py`
   - `mutate_saw_bounds.py`
   - `certificates/bounds.json`, `certificates/honeycomb.v`, `certificates/kagome.v`
2. Blinded independent cross-audit directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/saw_connective_blinded_r1/`
   - `BLINDED_AUDIT_VERDICT.md` (READ ALL OF IT — especially Findings `F1`–`F10` and Section 6 "Required changes before publication"!)
   - `independent_saw_recheck.py` (our zero-shared-code independent verifier!)

## Scope & Required Audit Fixes (`F1`–`F10` — EVERY ONE MUST BE APPLIED!)

To keep `Foundation-0/math0` lean (~6.4 MB instead of 51 MB of `N0` binary blobs) and spotlight the genuine double-family-audited `N1` breakthrough:
- **Ship ONLY the Kagome + Honeycomb spine certificates** (`certificates/honeycomb.v` [3.2 MB], `certificates/kagome.v` [3.2 MB], and a clean `certificates/bounds.json` containing the exact `honeycomb` and `kagome` entries — preserving the EXACT verified integer parameters and byte-identical `honeycomb.v` and `kagome.v` SHA-256s: `eb5ecb53b76861087a941dabbd41c40e96d8bb6cb1c9275287cf4527deeaa041` and `c00c22e47cfef0278149e6e1ec19ba2fb187d9f388dfbec41e858aef6dbdfc50`!).
- **Apply EVERY required fix and hardening from `BLINDED_AUDIT_VERDICT.md` §6 (`F1`–`F10`):**
  1. **F1 & F2 (CRITICAL):** Claim **ONLY ONE** `N1` improvement: **2D Kagome $\mu(\text{Kagome}) \le 16033823/6250000 = 2.56541168$**, beating the classical Guttmann–Parviainen–Rechnitzer + Duminil-Copin–Smirnov transfer bound $g(h) = (h+\sqrt{h^2+4h})/2 \approx 2.5674465$ by `> 0.00203482` (and beating Hernandez v2 Dec 8, 2026 Table 2, which uses $g(h)$ because Remark 8 notes $g(h)$ lies well below what direct finite-memory automata reach). Clearly note that the exact honeycomb sanity check (`748243567/400000000 = 1.8706089175 > \sqrt{2+\sqrt{2}}`) is `N0`. If mentioning our separate direct-automaton tests on cubic (`4.734266465`) and triangular (`4.234970235`) in `PRIOR_ART_SAW_CONNECTIVE.md`, tag them explicitly as **`N0`** (strictly weaker than Hernandez v1 `10.5281/zenodo.24624179` [2026-11-28] and v2 `10.5281/zenodo.24986341` [2026-12-08], though slightly tighter at matched memory $k=14$). Never claim `N2`.
  2. **F3 & F10 (MAJOR):** Update `PRIOR_ART_SAW_CONNECTIVE.md` completely: remove stale phrases ("No tighter value located", "no later improvement of the published 4.7387"); cite Hernandez v1 (`10.5281/zenodo.24624179`) & v2 (`10.5281/zenodo.24986341`), McBee (`4.73788`, 2026-12-25), Qiu (`arXiv:2611.31872`, `4.73195` as cited by Hernandez), and unverified open GitHub claims down to `4.71933`; credit Hernandez for forgetting-only automata + greedy policy iteration + integer Collatz–Wielandt certificates; refresh lower bounds (triangular `4.124341087`, Kagome `2.550092478`, cubic `4.646973425` `10.5281/zenodo.25551371`).
  3. **F4 (MINOR — MUST FIX IN VERIFIER!):** In `verify_kagome_saw.py` (adapted cleanly from `verify_saw_bounds.py` for the Kagome + Honeycomb spine certificates), check the contact weights against their exact definition **at the point of use**:
     `factor[c] * (p + q)**(2 * r * c) >= B * (p * (p + 2 * q))**(r * c)` for `c in (0, 1, 2)`!
     AND add known-answer checks for `(A^n 1)_0` and contact-weighted path sums through small lengths so under-counting faults (e.g. setting `c=1` or `c=2` factor to `0`!) are ALWAYS killed!
  4. **F5 & F7 (MINOR — MUST FIX IN MUTATION SUITE!):** In `mutate_kagome_saw.py`, test ALL rejection paths (including `weight count`, `graph size`, `unlisted state`, `memory capacity`, `spine size`, `c=1/c=2` zeroed contact factor [`F4`], under-counted path sums, radical tests, JSON/bool/float/non-positive faults, AND tightening thresholds to **`10^-20` below the exact optimum** [`F7`] — NOT just `p=q`!). Confirm **100% kill rate, 0 survivors**!
  5. **F6 & F8 & F9:** Remove/relabel any stale hardcoded comparison thresholds; explicitly verify and print `strict=True` (all rows strictly positive) in `verify_kagome_saw.py`; add a `--check-sha256` option or document `sha256sum -c SHA256SUMS`; explicitly document in `REPORT.md` that the constant in $D \le C + 4$ is **sharp**, first attained at spine length $m = 16$ (`max(D - C) = 0,0,0,0,0,1,1,1,1,2,2,2,3,3,2,3,4,4,3` for $m=0..18$).
  6. **Ship BOTH Independent Zero-Shared-Code Verifiers:**
     - `verify_kagome_saw.py` (hardened primary verifier, pure stdlib `int`/`Fraction`, zero floats, zero bare asserts)
     - `independent_kagome_recheck.py` (adapted cleanly from `independent_saw_recheck.py` for Kagome + Honeycomb spine, sharing ZERO code with `verify_kagome_saw.py`, checking all `553,991 × 2 = 1,107,982` rows, tightest rational ratio `2.565411679140130`, brute-force Kagome walk enumeration through `n=11`, exact $D \le C+4$ sharpness verification, and Hölder/tilted-sum inequalities for $m \le 18$!)
     - Confirm BOTH scripts have zero float literals, zero true divisions (`/`), zero bare `assert`s, and zero non-stdlib imports!

## Verification, Prose Gate, Leak Hygiene & Push Checklist

1. Run **3× R4 parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on:
   - `verify_kagome_saw.py` (save `verification.txt`)
   - `independent_kagome_recheck.py` (save `independent_verification.txt`)
   - `mutate_kagome_saw.py` (save `mutation_audit.txt`)
   Confirm `rc=0`, empty stderr, and byte-identical stdout across all 3 runs for each script!
2. Seal ALL files in `studies/saw-kagome-conflicting-detours/` (except `SHA256SUMS` itself) in `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` returns `RC=0` (and fixpoint after re-running verification).
3. Run **`verify_apros_gate.py --dupes --strict`** (`python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>`) and verify **0 failures / 0 warnings (`0/0`)** on ALL FOUR texts:
   - `README.md`
   - `REPORT.md`
   - `PRIOR_ART_SAW_CONNECTIVE.md`
   - Staged PR body (and re-fetched live PR body after `gh pr create`!)
   Remember: Raz's voice, zero em dashes, zero `@`-mentions, zero internal IDs (`ASTRA-27`, `OPUS-26`, `LPI-*`, `SOP-*`, `Track S*`, `CS-*`, `EXP-Q*`), zero model/CLI/vendor names, zero `/home/` paths! End the PR body with the exact line:
   `Posted via an automated research workflow on behalf of ahrazzle.`
4. Run strict leak scan (`rg -in "/home/|shahid|astra|opus|codex|claude|gemini|mistral|vibe|aletheia|LPI-|SOP-|CS-[0-9]|Track S|AUDIT-"`) across the ENTIRE study directory -> MUST return **0 hits**! Check `git grep '/home/'` in fresh clone -> 0 hits! No `__pycache__` or `.pyc` committed.
5. Commit cleanly (single commit on `feat/saw-kagome-conflicting-detours`, NO vendor/co-author trailers!), push to `Foundation-0/math0`, open PR via `gh pr create`, re-fetch live PR body (`gh pr view <num> --repo Foundation-0/math0 --json body --jq .body`) and run `verify_apros_gate.py --dupes --strict` on the live body -> `0/0`!
6. Clone the pushed branch fresh into `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/math0_kagome_saw_verify/`, verify `sha256sum -c SHA256SUMS`, re-run 3× R4 on `verify_kagome_saw.py`, `independent_kagome_recheck.py`, and `mutate_kagome_saw.py` (confirming identical SHA-256s to staged!), confirm `0` leaks, and THEN DELETE BOTH `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/math0_kagome_saw/` and `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/math0_kagome_saw_verify/`.
7. Write the complete receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/KAGOME_SAW_MATH0_SHIP_RECEIPT.md` including live PR URL, commit SHA, all `SHA256SUMS` counts, 3× R4 SHA-256 table (staged vs fresh clone), mutation kill count (`0` survivors), `apros 0/0` pass on all texts + live PR body, leak scan `0`, and stage-dir cleanup confirmation.
