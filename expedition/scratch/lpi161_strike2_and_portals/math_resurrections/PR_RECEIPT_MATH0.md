# PR Receipt — math0 #194

- PR: https://github.com/Foundation-0/math0/pull/194 (OPEN, base main)
- Branch: feat/tropical-farkas-z5-and-erdos311-crossing, commit 9b4dd71 (pushed)
- Files (10, no .lake/.olean staged): erdos-311/{README.md, lean/Crossing311.lean, lean/lakefile.toml, verify_erdos311_branch_crossing.py}, tropical-farkas-z5/{README.md, TropicalFarkasZ5.lean, lakefile.toml, lake-manifest.json, lean-toolchain, verify_tropical_farkas_z5.py}
- Lean fresh-checker: `leanchecker --fresh -v Crossing311` and `-v TropicalFarkasZ5` both replayed OK (Lean 4.33.1, prebuilt Mathlib LEAN_PATH); axioms only propext/Classical.choice/Quot.sound, extraDigit none; `lake build` OK for tropical-farkas-z5.
- 3x R4 (python modes): both .py scripts exit 0 under `-I -B`, `-I -O -B`, `-I -B -W error` with byte-identical stdout; zero bare asserts.
- rg scan (LPI-/SOP-/CS-/FB-/EXP-/Track S/AUDIT-/home paths/model names): no hits.
- Fixes applied: tropical README "15"->"16 strict cancellations" (matches script output); erdos-311 README now attributes the 0.81272134509199892 bound to #185, no improved bound claimed.
- Worktree /tmp/wt_math0_tropical_erdos311 removed via `git worktree remove --force`.
