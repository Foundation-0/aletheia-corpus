# Fast Finisher: Complete Phase-2 Lean 4.37.1 PR Stage for SignedSplitShiftFlow (Trophy PR #2)

Your combined pure-`Init` Lean `4.37.1` file `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0a_faraday_miner/math0_pr_stage/studies/signed-split-shift-flow/SignedSplitShiftFlow.lean` (`61.8 KB`) is ALREADY written and its earlier build + `leanchecker --fresh` ALREADY passed!

Finish staging cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0a_faraday_miner/math0_pr_stage/` (do NOT add new scope — lock in what is already proved!):
1. Remove any temporary/scratch `.lean` files (`Probe.lean`, `Basic.lean`, `CheckBasic.lean`, `CoreFlow.lean`, `Frame.lean`, `CheckFrame.lean`, `Bridge.lean`, `Siphon.lean`, `RationalSiphon.lean`, `Independent.lean`, `Quadratic.lean`, `Periodicity.lean`, `Orbit.lean`, `CheckOrbit.lean`) and stale `.olean`s inside `studies/signed-split-shift-flow/` so ONLY the clean standalone `SignedSplitShiftFlow.lean` remains (make sure `SignedSplitShiftFlow.lean` has ZERO local imports — pure `Init` only!).
2. Compile `SignedSplitShiftFlow.lean` to `.olean`, run standalone `leanchecker --fresh` (**NEVER call `leanchecker --help` or `-h`!**), AND run `#print axioms` audit on every headline theorem (only standard Lean axioms or none, ZERO `sorry`/`admit`!).
   - MANDATORY K-06 GUARD: Wrap `lean` and `leanchecker` with:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec -- ...`
   - Delete the `.olean` AFTER `leanchecker --fresh` passes (do NOT commit binary `.olean` files to git!).
3. Verify `studies/signed-split-shift-flow/verify_miracle1_theorem.py` passes ALL 3 R4 modes identically:
   - `python3 -I -B verify_miracle1_theorem.py`
   - `python3 -I -O -B verify_miracle1_theorem.py`
   - `python3 -I -B -W error verify_miracle1_theorem.py`
   (Zero floats, zero bare `assert`s, zero `/home/` paths or internal IDs in code/comments!)
4. Write clean public-facing files:
   - `studies/signed-split-shift-flow/README.md`
   - `studies/signed-split-shift-flow/PROOF.md` (include the Takagi `1401.3395` Lemma 5 precedent for the independent-set lower-sum monotonicity & honestly mark the rational rotation-band conjecture open!)
   - `PR_BODY.md` (at `math0_pr_stage/PR_BODY.md`, include the standard automated-posting disclaimer blockquote from `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`!)
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first! British English, ASCII punctuation only (`-`, `--`, `'`, no em-dashes or curly quotes), ZERO `/home/` paths, ZERO internal IDs (`LPI-*`, `SOP-*`, `Phase-*`, `Pilot`, `Miracle 1`, `Wave-*`, `N0/N1/N2`), ZERO AI vendor/model/CLI names!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `PROOF.md`, AND `PR_BODY.md` — MUST PASS `0/0`!
5. Generate `studies/signed-split-shift-flow/SHA256SUMS.txt` covering `SignedSplitShiftFlow.lean`, `verify_miracle1_theorem.py`, `README.md`, `PROOF.md` and verify `sha256sum -c SHA256SUMS.txt` passes `4/4 OK`!
6. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0a_faraday_miner/math0_pr_stage/STAGE_RECEIPT.md` (<=35 lines) summarizing theorem count, `lean` + `leanchecker --fresh` RC=0, `#print axioms`, R4 3-mode parity, `apros --dupes --strict` 0/0 on all 3 markdown files, `sha256sum -c` 4/4 OK, and leak scan = 0.
