# Flash fix receipt: huang_rao_and_kneser_poulsen_repairs

- P1-1: MANUSCRIPT.md states each repaired claim in full: the failed Helly-type inference (every three triples sharing a point forces a common point) with the tetrahedron counterexample; the two-plane residual converse (strict expansion, residuals in a two-plane iff joint rank j <= d+2), replacing the opaque label everywhere; and the wall volume lemma (radial pushforward always has a Lebesgue density given by the polar formula), counterexampled by the zero-dimensional projection whose pushforward is the point mass at zero.
- P2-1: added the missing step before the volume criterion: a fixed basis of joint differences stays independent for s > 0 (explicit inverse map), analytic Gram-Schmidt frame carries the moving span into one fixed R^(d+2), and volume continuity extends the criterion to the endpoints.
- P2-2: the incidence-total mutant pair now flips the computed bound 5 * degree_cap > 3 * family_cap, derived from the live link table in both engines; no literal-arithmetic-only mutants remain.
- P2-3: AST scanner now bans bare math module references, vars, globals, __builtins__, the __truediv__ family, json load/loads without parse_float/parse_constant hooks, and exec/compile in all files (exemption removed); 8 new live negative controls, 36 total, all enforced at runtime.
- P2-4: verify_bundle.py and mutate_repairs.py validate TMPDIR, TEMP and TMP (unresolved and resolved containment) before calling gettempdir(); live test rejected all three with exit 1 and created no probe directory.
- P2-5: coverage floors raised to exact counts: semantic 32, certificates 16, crashes 12, AST controls 36.
- P2-6: verify_repairs.py derives boundary {"7": at_seven, "8": at_eight} from boundary_search and computes the wall atom mass by evaluating the squared norm on the projected singleton built from the computed radical foot.
- Counts: semantic mutants 32 (16 pairs), certificate tampers 16 (32 rejections), crash controls 12 over 6 classes, crash_as_kill 0, exactness controls 36.
- 3-mode check (plain, -O, -W error): all exit 0, empty stderr, byte-identical stdout SHA-256 ee3960248680fb6b674b0c277499a34d7cc8c0d2d57b8b07ca12a5c0f133eab0.
- sha256sum -c SHA256SUMS.txt: 8/8 OK. Mathematical output SHA-256 unchanged: 29dd5609edd60541a8c9605ac6291779c681acc12d4b29d1ad3f3d5e916e9f3f.
- Read-only run (0444 files, 0555 dir): exit 0, identical stdout digest, empty stderr. PYCACHE=0.
- apros gate --dupes --strict on README.md and MANUSCRIPT.md: 0 failures, 0 warnings. Zero /home/ paths and zero internal tracking IDs across all 9 files.
