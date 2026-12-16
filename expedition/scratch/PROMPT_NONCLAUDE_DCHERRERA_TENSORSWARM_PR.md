Prepare and ship our FIRST signed-CLA + DCO contributor PR to `dcherrera/tensorswarm` (100% NON-CLAUDE `H4`-compliant!).

STRICT RULES & LEGAL/CLA COMPLIANCE:
1. PI explicitly authorized signing the `dcherrera/tensorswarm` Individual CLA (`.cla/signatures.md`) and DCO (`git commit -s`) under **Ahraz Arifuddin** (`git-email: shahid@askaconsult.com`, `forge-username: ahrazzle`).
2. NEVER copy ANY AGPL code from `dcherrera/tensorswarm` outside this worktree! All edits stay strictly inside `$HOME/.cache/aletheia-work/dcherrera_tensorswarm_pr1` and are pushed to our fork `https://github.com/ahrazzle/tensorswarm.git` (create fork with `gh repo fork dcherrera/tensorswarm --clone=false` if it doesn't exist yet!).
3. Read `CONTRIBUTING.md`, `CLA.md`, `.cla/signatures.md`, `.github/workflows/contributions.yml`, `scripts/check-dco.sh`, `scripts/check-cla.sh`, and any file-header check script FIRST so EVERY CI check in `contributions.yml` passes 100% locally BEFORE pushing!
4. Inspect our prior audit notes in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/dcherrera_ingot_bep52_receipt.txt` & `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/dcherrera_ingot_bep52_audit/DCHERRERA_ORACLES_CERT.json` AND inspect the actual bencode decoder + BEP52 tests in `dcherrera/tensorswarm` (`main` at `84e83b01`):
   - Confirm the EXACT canonical bencode nesting-depth off-by-one asymmetry in the real `tensorswarm` codebase (empty containers `[[...[]...]]` allowed at depth 33 vs scalar-bearing containers allowed at depth 32 — check how `MAX_DEPTH` / depth counter is checked on container entry vs scalar leaf!).
   - Fix the nesting-depth off-by-one cleanly and minimally so the documented maximum nesting depth limit (`32` — or whatever exact constant the codebase specifies) is enforced consistently for BOTH empty containers and scalar-bearing containers, WITHOUT breaking any existing tests!
   - Add crisp, focused regression tests covering BOTH:
     (a) the exact empty-vs-scalar nesting-depth boundary (`depth == MAX` accepted, `depth == MAX + 1` rejected for both empty lists/dicts and scalar-bearing lists/dicts),
     (b) canonical bencode malformed inputs (`-0`, leading zeros, unsorted/duplicate dict keys, trailing bytes) + BEP52 Merkle edge cases if helpful and idiomatic in the repo's own test framework (Rust/Go/C/Python — match the repo's exact language, style, and license header!).
5. Append Ahraz Arifuddin's CLA signature entry to `.cla/signatures.md` following the EXACT format above `<!-- Add your entry above this line, following the format exactly. -->`:
   ```yaml
   - name: Ahraz Arifuddin
     git-email: shahid@askaconsult.com
     forge-username: ahrazzle
     commit-name: Ahraz Arifuddin
     date: 2026-12-16
     agreement: ICLA v1.0
     statement: I have read the TensorSwarm ICLA and I agree to it.
   ```
   (Verify against `scripts/check-cla.sh` so the YAML/script parser accepts it with exit code 0!)
6. Run the repo's FULL test suite AND `./scripts/check-dco.sh` AND `./scripts/check-cla.sh` (and any header/lint checks in `.github/workflows/`)!
   - Commit with `git config user.name "Ahraz Arifuddin"`, `git config user.email "shahid@askaconsult.com"`, and `git commit -s` (`Signed-off-by: Ahraz Arifuddin <shahid@askaconsult.com>`).
   - ZERO internal IDs, ZERO host paths, ZERO AI/model/vendor mentions, ZERO `Co-Authored-By` trailers!
7. Push branch `fix/bencode-nesting-depth-symmetry` to `fork` (`git push -q -u fork fix/bencode-nesting-depth-symmetry`) and open PR against `dcherrera/tensorswarm` `main` using `gh pr create --repo dcherrera/tensorswarm --head ahrazzle:fix/bencode-nesting-depth-symmetry --base main --title "..." --body-file - <<'EOF'` in Raz's direct, concise technical voice (`apros`).
8. Write a compact receipt (`<= 15` lines, ZERO host paths) to `$HOME/Projects/expedition/scratch/dcherrera_tensorswarm_pr1_receipt.txt`:
   - `PR_URL=...`
   - `COMMIT_SHA=...`
   - `TESTS_PASS=...`
   - `DCO_CHECK=PASS`
   - `CLA_CHECK=PASS`
   - `HEADER_CHECK=...`
   - `SUMMARY=...`
   - `VERDICT=PASS`
