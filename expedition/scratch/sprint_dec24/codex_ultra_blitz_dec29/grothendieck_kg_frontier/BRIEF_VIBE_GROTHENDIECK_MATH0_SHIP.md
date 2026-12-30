# PR Shipping Task — Five Exact-Rational Lower Bounds for Real Grothendieck Constants $K_G(4)$ through $K_G(8)$ (`Foundation-0/math0`)

## Objective
Package and open a clean, double-family-audited, standalone, zero-host-dependency PR to **`Foundation-0/math0`** under `studies/grothendieck-kg-4-to-8-exact-bounds/` containing the five finite-game exact-rational lower-bound certificates for $K_G(4), K_G(5), K_G(6), K_G(7), K_G(8)$ from:

- Primary certificates, builder & verifier: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/grothendieck_kg_frontier/`
- Independent blinded cross-audit report (MUST read lines 1–135 carefully and apply ALL THREE findings `F1`, `F2`, `F3` cleanly!): `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/blinded_audit_grothendieck/BLINDED_AUDIT_GROTHENDIECK_REPORT.md`

**CRITICAL CONSTRAINTS:**
- Work purely on CPU (`CUDA_VISIBLE_DEVICES=""`). ZERO GPU, ZERO Lean (do NOT claim Lean formalization — this is a pure-Python exact-rational computer-assisted proof with explicit analytic reduction in `REPORT.md`).
- Stage clone strictly inside `$HOME/.cache/pr_stage/grothendieck_kg48_math0_ship/` (NEVER `/tmp`). Delete `$HOME/.cache/pr_stage/grothendieck_kg48_math0_ship/` completely AFTER fresh-clone verification and live PR body re-fetch pass!
- **Mandatory `apros` Gate (`SOP-24`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST! Write `README.md`, `REPORT.md`, and the PR body in Raz's voice and verify ALL THREE with:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` -> **0/0 findings**!
  Zero em dashes (`—`), zero `@`-mentions, zero internal IDs (`ASTRA-17`, `OPUS-22`, `LPI-*`, `SOP-*`, `EXP-Q*`, `Track S*`, `CS-*`, `KG-*`), zero `/home/<user>` paths, zero model/vendor/CLI names (`astra`, `codex`, `opus`, `claude`, `gpt`, `gemini`, `mistral`, `vibe`, `aletheia`), `WEIGHTS=0`. End the PR body with:
  `Posted via an automated research workflow on behalf of ahrazzle.`

## MANDATORY FIXES FROM INDEPENDENT BLINDED AUDIT (APPLY ALL THREE — F1, F2, F3!)
All five lower bounds, every lemma in §§1–6, independent asymmetric sign handling ($a \ne b$), exhaustive small-game checks, and `227/227` independent mutations passed zero-shared-code audit with zero counterexamples. Apply these three exact fixes before shipping:

1. **F1 (Exact Paper-to-Code Tail Check Fix in `verify_grothendieck.py`):**
   - In `verify_grothendieck.py` (around lines 277 and 279), the tail check previously passed `mu_hi**2*(...)` instead of `mu_lo**2*(...)`, while `REPORT.md` (§3) states that `check_tail` compares against a rational **lower** enclosure (`mu_lo**2*(...)`) proving $G \ge -\delta$ directly!
   - Patch `verify_grothendieck.py` so `check_tail` uses the **stronger** rational lower enclosure `mu_lo**2*(...)` (matching `REPORT.md` 100% — already verified to hold with wide margins `8.4e-4, 3.2e-4, 1.1e-4, 5.8e-5, 5.9e-5` across $d = 4..8$!), AND verify that `verify_grothendieck.py` passes ALL 5 certificates, `audit_arithmetic.py` (`100%` exact `Fraction` true divisions), all `>= 72` mutations (`100%` kill rate, adding a tail-enclosure mutation too!), and `3x R4` byte-identical parity!
   - Also check the certificate parameters against the exact parameter table in `REPORT.md` §3 inside `verify_grothendieck.py` (F3)!
2. **F2 (Updated $K_G(4)$ Benchmark Comparison):**
   - Include **BOTH** Marseille Team Maths (`9624375*pi^2/63093368 < 1.505527076281`, strict gain `> 0.000651207063`) **AND** the later Dec 20, 2026 public claim (`[REDACTED_EXCLUDED:recon_ref]/physics-commons#4107`: `9563625*pi^2/62681888 < 1.505844804649`, marked pending expert review; our bound still strictly exceeds it by **`> 0.000333478695`**!) in `README.md`, `REPORT.md`, and the PR body!
   - Include all exact reduced rational fractions `Q / (R^2 B)` and strict Machin-certified decimal comparisons for $d = 4, 5, 6, 7, 8$, clearly labeling priority as provisional pending independent human peer review.
3. **F3 (Editorial & Self-Containment Hygiene):**
   - Fix the verifier docstring to match `REPORT.md`, remove any broken links to files not in the study folder (`r4_*.txt`, `search/README.md`), and verify ZERO `/home/` paths, ZERO forbidden IDs, ZERO vendor/model/CLI names, and ZERO bare `assert`s across every file in the study folder (`cert_dual_{4..8}.json.gz` kept 100% byte-identical!).

## Step-by-Step Packaging & Verification
1. Inspect `Foundation-0/math0` existing `studies/` layout so there are zero conflicts.
2. Copy into `$HOME/.cache/pr_stage/grothendieck_kg48_math0_ship/math0/studies/grothendieck-kg-4-to-8-exact-bounds/`:
   - `cert_dual_4.json.gz`, `cert_dual_5.json.gz`, `cert_dual_6.json.gz`, `cert_dual_7.json.gz`, `cert_dual_8.json.gz` (verbatim, zero byte changes!).
   - Patched `verify_grothendieck.py` (with F1 `mu_lo` fix + F3 docstring/parameter check + zero bare `assert`s + zero forbidden IDs/names).
   - `audit_arithmetic.py`, `build.py` (verified clean, zero `/home/` or forbidden terms), and `run_parity.sh`.
   - Clean `apros 0/0`-verified `README.md` and `REPORT.md` (preserving the COMPLETE mathematical proof §§1–7 from `ASTRA17_GROTHENDIECK_REPORT.md` faithfully with F1/F2/F3 fixed and zero `ASTRA17`/vendor/model/CLI/em-dash leaks — note that an independent zero-shared-code verifier confirmed all 5 bounds, exhaustive small-game asymmetric sign bounds, and 227/227 independent mutations!).
3. Run:
   - `python3 -I -B -W error audit_arithmetic.py` (confirm 100% exact `Fraction` true divisions),
   - `3x R4` parity on `verify_grothendieck.py` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) -> confirm byte-identical stdout + SHA-256 and `100%` mutation kill rate!
4. Generate `SHA256SUMS` covering every file in the study folder (excluding `SHA256SUMS`).
5. Run full hygiene & leak scan (`0` `/home/`, `0` forbidden IDs, `0` vendor/model/CLI names, `0` bare `assert`s, `0` em dashes, `apros 0/0` on `README.md` and `REPORT.md`).
6. Push branch `feat/grothendieck-kg-4-to-8-exact-bounds` to `Foundation-0/math0` and open a Ready (non-draft) PR with an `apros 0/0`-verified PR body (ending with `Posted via an automated research workflow on behalf of ahrazzle.`).
7. **Fresh-Clone & Live-Body Verification:**
   - Fresh clone into `$HOME/.cache/pr_stage/grothendieck_kg48_math0_ship/fresh_verify/`, verify `sha256sum -c SHA256SUMS` (`100%` OK), run `3x R4` parity on `verify_grothendieck.py` and `audit_arithmetic.py` inside the fresh clone.
   - Re-fetch live PR body via `gh pr view <num> -R Foundation-0/math0 --json body --jq .body` and run `verify_apros_gate.py --dupes --strict` -> confirm **0/0 findings**!
   - Delete `$HOME/.cache/pr_stage/grothendieck_kg48_math0_ship/` completely (`rm -rf`) and confirm deletion.

## Deliverable
Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/grothendieck_kg_frontier/GROTHENDIECK_KG48_MATH0_SHIP_RECEIPT.md` (`<= 40` lines) with PR URL, commit SHA, file count, `SHA256SUMS` pass count, `3x R4` SHA-256, mutation kill count, `audit_arithmetic.py` result, `apros 0/0` confirmation on all prose + live PR body, and stage-dir deletion confirmation.
