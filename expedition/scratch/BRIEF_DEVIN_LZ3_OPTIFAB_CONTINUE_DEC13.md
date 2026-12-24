# Continuation Assignment: Finish & Ship `studies/hinged-cayley-rodrigues-chart-switch/` on `aska-physical/optifab`
Working repo: `/tmp/work_lz3_optifab` (branch `feat/hinged-cayley-rodrigues-chart-switch` ALREADY checked out!).
The Lean formalization (`studies/hinged-cayley-rodrigues-chart-switch/lean/{CayleyAtlas.lean,CayleyAtlas/ZInt.lean,CayleyAtlas/ZPoly.lean}`) is ALREADY written (~92 KB)!
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BRIEF_DEVIN_LZ3_OPTIFAB_CAYLEY_ATLAS_DEC13.md` for full requirements, and finish cleanly in this order (do NOT rewrite already-working Lean proofs from scratch!):
1. **Verify & Clean Lean (`lean/`):**
   - Remove scratch file `lean/TestOrder.lean` if unused.
   - Run `lake build` inside `studies/hinged-cayley-rodrigues-chart-switch/lean/` (fix any tiny remaining compile error if present), verify EVERY theorem prints literal `[]` via `#print axioms` (ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, ZERO `Classical.choice`, ZERO literal `9=9` tautologies!), and run `$HOME/.local/bin/leanchecker --fresh CayleyAtlas` (`RC=0`, record peak RSS `<200 MiB`).
2. **Write Exact Python Oracle (`python/verify_cayley_atlas.py`):**
   - Pure stdlib (`int`, `fractions.Fraction`, `hashlib`, `json`, `sys`), ZERO bare `assert`s, deterministic `certificate.json` + SHA-256.
   - Verify: exact quaternion `M(q) M(q)^T = N(q)^2 I_3`, `det(M(q)) = N(q)^3`, composition `M(q1*q2) = M(q1)*M(q2)`, 4-chart pigeonhole `||u_c||^2 <= 3`, antipodal blowup sequence `w=1, x=2^k` (`k=1..16`) + volatile `binary64` orthogonality-loss negative control at `k=28`, smooth `256`-step hysteresis toolhead trajectory (`w^2 <= (1/2) N(q)` vs `w^2 >= (3/4) N(q)`, `0` chatter, exact `R_chart0 == R_chart1` at every handoff), and kill `>= 72` forged certificates across `>= 6` tamper classes (`0` false accepts).
   - Byte-identical stdout across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
3. **Write Independent Strict C11 Verifier (`src/cayley_atlas_cert.c`):**
   - Independently recomputes ALL quaternion matrices, orthogonality/determinant identities, `256`-step handoff trajectories, and `>= 72` mutant rejections from parsed inputs using overflow-checked `__int128` arithmetic (ZERO hardcoded summary literals!).
   - Compile & pass BOTH `-std=c11 -O3 -Wall -Wextra -Werror -pedantic` (report benchmark rotations/s) AND `-std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic`, byte-identical to Python.
4. **End-to-End Check, Hygiene & Ship PR:**
   - Add `check.sh`, `.gitignore` (ignoring `.lake/`), and concise technical `STUDY.md` (ZERO internal IDs like `LPI-*`/`EXP-*`/`SOP-*`/`LZ-*`/`B32`/`S131`, ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO AI/model names, ZERO secrets).
   - Remove `.lake/`, compiled binaries, and `__pycache__` before commit.
   - Run `$HOME/.local/bin/aletheia audit-check studies/hinged-cayley-rodrigues-chart-switch --safety-scan --include-host-hygiene --lean-audit --json` (`PASS`, `0` findings).
   - Commit cleanly on `feat/hinged-cayley-rodrigues-chart-switch`, push to `origin` (`aska-physical/optifab`), open PR via `gh pr create`, and check `gh pr checks`.
   - Write a compact `<=25L` findings receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_DEVIN_LZ3_OPTIFAB_CAYLEY_ATLAS_DEC13.md` and remove `/tmp/work_lz3_optifab` after verified push.
