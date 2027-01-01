# Packaging-Only Fast Finisher (2027 Trophy PR #7): `CarryWordTransducerHorizon`
`studies/carry-word-transducer-horizon/CarryWordTransducerHorizon.lean` (33,836 B) and `verify_carry_horizon.py` (7,074 B) are ALREADY written and verified!
**DO NOT rewrite proofs or add new theorems! Time budget is ~2.5 minutes — package & verify ONLY:**
1. **IMPORTANT `/tmp` ISOLATION:** Create a fresh `ISODIR=$(mktemp -d /tmp/lean_carry_iso.XXXXXX)` and compile directly into `$ISODIR/CarryWordTransducerHorizon.olean`, then run `LEAN_PATH="$ISODIR" leanchecker --fresh CarryWordTransducerHorizon` (NEVER pass bare `/tmp` as `LEAN_PATH` because `/tmp` has unreadable system subdirs!). Wrap ALL Lean commands with `ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec --`. NEVER call `leanchecker --help`/`-h`!
   - Compile with `lean -DwarningAsError=true -o "$ISODIR/CarryWordTransducerHorizon.olean" CarryWordTransducerHorizon.lean`.
   - Run `LEAN_PATH="$ISODIR" leanchecker --fresh CarryWordTransducerHorizon`.
   - Run `#print axioms` check (reusing `/tmp/CarryAudit.lean` if helpful, confirming `0` `sorry`/`admit`/custom axioms) and count exact theorems/lemmas.
2. Run R4 3-mode parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) on `verify_carry_horizon.py` (verify `0` floats, `0` bare asserts, byte-identical stdout, `RC=0`).
3. Write `studies/carry-word-transducer-horizon/README.md` and `PR_BODY.md` strictly following `apros`: British English, pure 7-bit ASCII punctuation, ZERO `/home/` paths, ZERO internal IDs (`LPI-*`, `SOP-*`, `Phase-*`, `Wave-*`, `W2B`, `Anomaly`, `N0..N2`), ZERO AI vendor/model/CLI names, and top blockquote in `PR_BODY.md`:
   `> Automated posting note: this pull request was prepared and submitted by an automated research workflow on behalf of the maintainer; all code, proofs, and verification logs are open for human review before merging.`
   Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on BOTH until **`0/0` PASS**!
4. Generate `SHA256SUMS.txt` (`3/3 OK`), run leak scan (`0` hits), write `STAGE_RECEIPT.md` (`<=35L`), clean up `$ISODIR`, and exit immediately!
