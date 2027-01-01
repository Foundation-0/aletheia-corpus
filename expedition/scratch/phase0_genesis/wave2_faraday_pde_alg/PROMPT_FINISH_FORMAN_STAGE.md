# Fast Finisher: Complete Phase-2 Lean 4.37.1 PR Stage for FormanAbelianCayleyHomology (Trophy PR #3)

Your pure-`Init` Lean `4.37.1` proof modules are ALREADY written and compiled in `/tmp/FCHRoot.lean` (`54.1 KB`) and `/tmp/FCH*.lean` (`/tmp/FCHBase.lean`, `/tmp/FCHCurv.lean`, `/tmp/FCHCyclic.lean`, `/tmp/FCHTriv.lean`, `/tmp/FCHTwist.lean`, `/tmp/FCHGrid.lean`, `/tmp/FCHSharp.lean`, `/tmp/FCHField.lean`, `/tmp/FCHPeriod.lean`, `/tmp/FCHQ.lean`)! And `studies/forman-abelian-cayley-homology/verify_forman_homology.py` is ALREADY written!

Finish staging cleanly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_pde_alg/math0_pr_stage/` (do NOT rewrite from scratch — assemble from `/tmp/FCHRoot.lean` & `/tmp/FCH*.lean`!):
1. Produce a single clean, standalone, pure-`Init` Lean `4.37.1` file `studies/forman-abelian-cayley-homology/FormanAbelianCayleyHomology.lean` (ZERO local imports, ZERO Mathlib imports, ZERO `sorry`, ZERO `admit`, ZERO custom axioms) containing the complete compiled classification + sharpness witnesses!
2. Compile `FormanAbelianCayleyHomology.lean` to `.olean`, run standalone `leanchecker --fresh` (**NEVER call `leanchecker --help` or `-h`!**), AND run `#print axioms` audit on every headline theorem (only standard Lean axioms or none!).
   - MANDATORY K-06 GUARD: Wrap ALL `lean` / `leanchecker` commands with:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec -- ...`
   - Delete `.olean` files AFTER `leanchecker --fresh` passes (do NOT leave binary `.olean` files in the stage dir!).
3. Verify `studies/forman-abelian-cayley-homology/verify_forman_homology.py` passes ALL 3 R4 modes identically:
   - `python3 -I -B verify_forman_homology.py`
   - `python3 -I -O -B verify_forman_homology.py`
   - `python3 -I -B -W error verify_forman_homology.py`
   (Zero floats, zero bare `assert`s, zero `/home/` paths or internal IDs! Also include an exact check of the non-abelian $A_4$ cuboctahedron witness $|V|=12, |E|=24, |T|=8, F \equiv -1, \beta_1=5$ proving commutativity is sharp!)
4. Write clean public-facing files:
   - `studies/forman-abelian-cayley-homology/README.md`
   - `studies/forman-abelian-cayley-homology/PROOF.md` (mention both the $F=-2$ hypercube $Q_3$ sharpness witness AND the non-abelian $A_4$ cuboctahedron sharpness witness proving both curvature and commutativity hypotheses are sharp!)
   - `math0_pr_stage/PR_BODY.md` (include the standard automated-posting disclaimer blockquote from `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`!)
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first! British English, ASCII punctuation only (`-`, `--`, `'`), ZERO `/home/` paths, ZERO internal IDs (`LPI-*`, `SOP-*`, `Phase-*`, `Wave-*`, `Pilot`, `N0`/`N1`/`N2`), ZERO AI vendor/model/CLI names!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `PROOF.md`, AND `PR_BODY.md` — MUST PASS `0/0`!
5. Generate `studies/forman-abelian-cayley-homology/SHA256SUMS.txt` covering `FormanAbelianCayleyHomology.lean`, `verify_forman_homology.py`, `README.md`, `PROOF.md` and verify `sha256sum -c SHA256SUMS.txt` passes `4/4 OK`!
6. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_pde_alg/math0_pr_stage/STAGE_RECEIPT.md` (<=35 lines) summarizing theorem count, `lean` + `leanchecker --fresh` RC=0, `#print axioms`, R4 3-mode parity, `apros --dupes --strict` 0/0 on all 3 markdown files, `sha256sum -c` 4/4 OK, and leak scan = 0.
