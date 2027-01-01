# Packaging-Only Fast Finisher (2027 Trophy PR #6): `SkewMajoritySignedTribonacci`
`studies/skew-majority-signed-tribonacci/SkewMajoritySignedTribonacci.lean` (35,247 B) and `verify_skew_tribonacci.py` (20,075 B) are ALREADY written and compiled!
**DO NOT rewrite proofs or add new theorems! Time budget is ~2.5 minutes — package & verify ONLY:**
1. Wrap ALL Lean commands with `ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec --`. NEVER call `leanchecker --help`/`-h`!
   - Compile `SkewMajoritySignedTribonacci.lean` with `lean -DwarningAsError=true -o <isolated_tmp_dir>/SkewMajoritySignedTribonacci.olean` (use a fresh `mktemp -d` for `LEAN_PATH`!).
   - Run `LEAN_PATH=<isolated_tmp_dir>` `leanchecker --fresh SkewMajoritySignedTribonacci`.
   - Run `#print axioms` check (`0` `sorry`/`admit`/custom axioms) and count exact theorems/lemmas.
2. Run R4 3-mode parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) on `verify_skew_tribonacci.py` (verify `0` floats, `0` bare asserts, byte-identical stdout, `RC=0`).
3. Write `studies/skew-majority-signed-tribonacci/README.md` and `PR_BODY.md` strictly following `apros`: British English, pure 7-bit ASCII punctuation, ZERO `/home/` paths, ZERO internal IDs (`LPI-*`, `SOP-*`, `Phase-*`, `Wave-*`, `W2C`, `N0..N2`), ZERO AI vendor/model/CLI names, and top blockquote in `PR_BODY.md`:
   `> Automated posting note: this pull request was prepared and submitted by an automated research workflow on behalf of the maintainer; all code, proofs, and verification logs are open for human review before merging.`
   Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on BOTH until **`0/0` PASS**!
4. Generate `SHA256SUMS.txt` (`3/3 OK`), run leak scan (`0` hits), write `STAGE_RECEIPT.md` (`<=35L`), and exit immediately!
