# Ship Double-Family-Audited 2D Frustrated Heisenberg LTI World Records to `Foundation-0/physics0`

**Task:** Assemble, harden, verify, `apros`-gate, and open a clean PR on **`Foundation-0/physics0`** adding the double-family-audited exact-rational thermodynamic-limit ($N \to \infty$) ground-state energy certificates for 2D frustrated spin-1/2 Heisenberg antiferromagnets under:
`studies/heisenberg-2d-frustrated-lti-bounds/`

## 1. Source Artifacts (All Verified on Disk)
- Original study directory:
  `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus25_quantum_heisenberg_lti/`
  (contains `certificates/` [20 exact-rational JSONs], `verify_heisenberg_lti.py`, `mutate_heisenberg_lti.py`, `OPUS25_HEISENBERG_LTI_REPORT.md`, `PRIOR_ART_HEISENBERG_LTI.md`)
- Blinded cross-audit directory:
  `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/heisenberg_lti_blinded_r1/`
  (contains `BLINDED_AUDIT_VERDICT.md`, `literature_verification_complete.md`, `candidate_hardening_v2.patch`, `patched_verify_test/verify_heisenberg_lti.py`, `patched_verify_test/independent_heisenberg_recheck.py`, `patched_verify_test/check_boundaries_v2.py`, `probe_inputs/`)

## 2. Mandatory Hardening & Audit Fixes (ALL `F1`–`F7` — ZERO Skips!)
1. **Stage repo in `$HOME/.cache/pr_stage/physics0_heisenberg_lti_ship/` (NEVER `/tmp`!):**
   - Clone `https://github.com/Foundation-0/physics0.git` into `$HOME/.cache/pr_stage/physics0_heisenberg_lti_ship/` (check default branch, inspect top-level layout and any existing `studies/` conventions, create branch `feat/heisenberg-2d-frustrated-lti-bounds`).
2. **Apply `F1`–`F5` & `F7` Verifier Hardening + Bundle Independent Verifier & Boundary Suite:**
   - Copy all 20 JSON files from `opus25_quantum_heisenberg_lti/certificates/` into `studies/heisenberg-2d-frustrated-lti-bounds/certificates/` (verify exact original SHA-256 of all 20 JSONs!).
   - Copy `opus25_quantum_heisenberg_lti/verify_heisenberg_lti.py` and apply `candidate_hardening_v2.patch` cleanly (`0` rejects, `0` fuzz; confirm SHA-256 equals `156f2262fc9e03a74889b32f94e46495925d35c90b347d4e9935d8b1fb6b21b4`!).
   - Copy `opus25_quantum_heisenberg_lti/mutate_heisenberg_lti.py` (ensure zero `/home/` host paths anywhere inside it!).
   - Copy the portable zero-shared-code independent verifier `patched_verify_test/independent_heisenberg_recheck.py` (confirm SHA-256 `c2d0613166979a06490994c83e8447f0521e1fb8c3dc1970ec4ee9a7323f5050` and zero `/home/` paths!).
   - Copy `patched_verify_test/check_boundaries_v2.py` and `probe_inputs/` (verify zero `/home/` paths inside `check_boundaries_v2.py` and every JSON in `probe_inputs/`!).
3. **Apply `F6` Documentation & Honest Novelty Revisions (`README.md`, `REPORT.md`, `PRIOR_ART.md`):**
   - Read `$HOME/.agents/skills/apros/SKILL.md` AND `$HOME/.agents/skills/apros/references/source-examples.md` FIRST!
   - Write crisp, publication-grade `README.md`, `REPORT.md`, and `PRIOR_ART.md` in Raz's voice (`apros` compliant):
     - **Replace blanket `N1` labels with exact audited priority accounting:** All five positive square $J_1$–$J_2$ lower bounds strictly improve every located exact-rational thermodynamic-limit bound as of 30 December 2026 (`N2` / strict improvement over earlier published exact TL bounds, including Zenodo `25504226`, `25563872`, and `25774407` Remark 2!):
       - Square $J_2 = 1/4$: `-184563/312500 = -0.5906016` (improves `-0.638375` from Zenodo `25774407` Remark 2 and `-0.611702901875` combining $J_2=0$ record with $0.40$; UB `-0.5187188`).
       - Square $J_2 = 1/2$: `-159417/312500 = -0.5101344` (improves `-0.5563` exact TL in `25563872`/`25774407`, `-0.541429` numerical TL in `25526038`, and even finite `10×10` floating-point SDP `-0.510813` in Wang et al. 2026 `SciPost Phys. 21, 074`; UB `-0.4690973`).
       - Square $J_2 = 11/20$: `-1009067/2000000 = -0.5045335` (improves `-0.5508` Remark 2 interpolation and `10×10` FP SDP `-0.504854`; UB `-0.4603138`).
       - Square $J_2 = 3/5$: `-2521953/5000000 = -0.5043906` (improves `-0.5453` exact TL in `25563872`/`25774407` and `10×10` FP SDP `-0.505984`; UB `-0.4520883`).
       - Square $J_2 = 1$: `-7698361/10000000 = -0.7698361` (improves `-0.7962` exact TL in `25563872`/`25774407`, weaker than finite `10×10` FP SDP `-0.717637`; UB `-0.5014150`).
     - **Cite ALL 2026 literature accurately** from `literature_verification_complete.md` and `BLINDED_AUDIT_VERDICT.md`: `10.5281/zenodo.25504226`, `25563872`, `25774407`, `25023397`, `25027064`, `25750641`, `25645573`, `25214331`, `25721159`, `25643657`, `25586773` (§4.2), `25526038` (Remark 5.3), `24618645` (secondary kagome result), Wang et al. 2024 `PhysRevX.14.031006` (Table XIII), and Wang et al. 2026 `SciPostPhys.21.3.074` (Table 12).
     - Explain clearly how unverified stronger postings enter the conservative `N0` tag for Triangular (`-0.5835900`, tighter than archival Zenodo `-0.584281` and `-0.5967`, conservatively tagged `N0` due to stronger posted claims `-0.568440`/`-0.568445`), Kagome (`-0.4577195`, `N0`), Square $J_2=0$ (`-0.6943678`, `N0`), Chain $J_2=0$ (`-0.4473968`, `N0`), and Chain $J_2=1/2$ (`-3/8`, exact dimer control `N0`).
     - Document the signed 64-bit packed-slot arithmetic guard and the conservative rejection rule (`F1`) plus schema/duplicate-key/boolean/tile hardenings (`F2`–`F5`, `F7`).
     - **ZERO `/home/<user>` host paths, ZERO internal IDs (`OPUS-*`, `ASTRA-*`, `LPI-*`, `SOP-*`, `Track S*`, `CS-*`, `KG-*`, `EXP-*`), ZERO model/CLI/vendor names, ZERO em dashes (`—`), ZERO `@`-mentions!**

## 3. Verification Gates (MUST ALL PASS Before `git push`!)
1. **3× R4 Byte-Identical Execution on BOTH Verifiers (`-I -B`, `-I -O -B`, `-I -B -W error`):**
   - `verify_heisenberg_lti.py --jobs=4` -> `20/20 ALL VERIFIED`, all 3 outputs byte-identical (`6c866004d53fac57e95d11acad651705bd2e6c7af3e4b98b816025ffff7d1e52`), empty stderr! Save `verification.txt`.
   - `independent_heisenberg_recheck.py` -> `PASS 14 lower, 6 upper`, all 3 outputs byte-identical (`f712002cac2e31399c5b0df4f294895b09dbfd9cbc5bcaa516b04bbb773c1dbf`), empty stderr! Save `independent_verification.txt`.
   - `verify_heisenberg_lti.py --torus-check` -> `14/14` PASS, exit 0 (`fddbe14cc2a395f1fba9ef7a0061c5d1bed63ef3a6a435460c846aa7b89f17bd`).
   - `mutate_heisenberg_lti.py` -> `242/242` killed (`0` survivors, exit 0). Save refreshed `mutation_audit.txt`.
   - `check_boundaries_v2.py` -> ALL 5 required boundary cases (`wide_indefinite`, `repeated_key`, `boolean_permutation`, `unknown_coupling`, `negative_tile`) + 25 extra boundary rejections + positive control PASS! Save `boundary_audit.txt`.
   - **Ensure zero `/home/` paths appear in `verification.txt`, `independent_verification.txt`, `mutation_audit.txt`, or `boundary_audit.txt`!** (Run from inside `studies/heisenberg-2d-frustrated-lti-bounds/` using relative paths, and grep the whole directory for `/home/` or `shahid` -> MUST BE `0` hits!)
2. **Generate `SHA256SUMS`** inside `studies/heisenberg-2d-frustrated-lti-bounds/` covering every shipped file (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS`.
3. **Strict `apros` Gate (`0/0`):**
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on `README.md`, `REPORT.md`, `PRIOR_ART.md`, and the staged PR body file -> MUST return `0` errors / `0` warnings on every file!
   - End the PR body with `Posted via an automated research workflow on behalf of ahrazzle.`.
4. **Zero-Leak Scan across the ENTIRE staged git diff & commit:**
   - Grep for `/home/`, `shahid`, `OPUS`, `ASTRA`, `Claude`, `Codex`, `Gemini`, `Vibe`, `Mistral`, `LPI-`, `SOP-`, `EXP-`, `Track S`, `—` (em dash) -> `0` hits!
   - Confirm `WEIGHTS=0`, `0` `__pycache__`/`.pyc`, `0` stray files.
5. **Push & Open PR on `Foundation-0/physics0`:**
   - Commit cleanly on `feat/heisenberg-2d-frustrated-lti-bounds`, push to `origin`, open PR via `gh pr create --repo Foundation-0/physics0 ...`.
   - Re-fetch the live PR body via `gh pr view <num> --repo Foundation-0/physics0 --json body -q .body` and run `verify_apros_gate.py --dupes --strict` on the live PR body -> MUST be `0/0`!
6. **Fresh-Clone End-to-End Verification + Cleanup:**
   - Clone `Foundation-0/physics0` at the pushed branch into `$HOME/.cache/pr_stage/physics0_heisenberg_verify/`, run `sha256sum -c SHA256SUMS`, run `verify_heisenberg_lti.py --jobs=4` (`-I -B`), `independent_heisenberg_recheck.py` (`-I -B`), `verify_heisenberg_lti.py --torus-check`, `check_boundaries_v2.py`, and confirm `0` leaks!
   - **Delete BOTH `$HOME/.cache/pr_stage/physics0_heisenberg_lti_ship/` AND `$HOME/.cache/pr_stage/physics0_heisenberg_verify/`** AND clean up `/tmp/heis_work` if present!
7. **Write Receipt:**
   - Write concise ship receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/HEISENBERG_PHYSICS0_SHIP_RECEIPT.md` with: live PR URL, commit SHA, branch name, file count, `SHA256SUMS` pass count, both verifier `3× R4` SHA-256 digests, mutation count (`242/242`), boundary check result (`30/30`), `apros 0/0` summary (including live PR body), leak check `0`, and stage cleanup confirmation.
