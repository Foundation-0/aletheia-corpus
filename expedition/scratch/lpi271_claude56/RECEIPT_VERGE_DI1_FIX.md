# Receipt: verge DI-1 gate and falsifiable oracles
- Commit: b28f0b628dd9c9649ae6b23cbc17fbcc84123fa3 on fix/di1-gate-and-falsifiable-oracles (local, not pushed)
- Author and committer: Ahraz Arifuddin <ahraz.arifuddin@gmail.com>
- Diff: 6 files, +1279/-108
  - .github/workflows/ci.yml, verge/lean_axiom_auditor.py, verge/reverse_math.py, verge/ef_compression.py
  - tests/test_lean_axiom_auditor.py, tests/test_di1_and_oracles.py (new)
- Tests, 9 scripts per mode, output byte-identical across modes:
  - python3 -I -B: 9/9 | python3 -I -O -B: 9/9 | python3 -I -B -W error: 9/9
  - test_gram and test_weyl needed numpy, so they ran in a throwaway venv outside the repo
- Live DI-1 cases: 20/20 as expected (2 admitted, 18 rejected). Old gate admitted 16 of those 18.
- Also passing: benchmark.py with VergeCore, check_torus.sh, check_stability.py, verge.cli in 3 modes
- Stage-1 certificate: byte-identical to HEAD~1
- Hygiene in touched files: 0 bare asserts, 0 em dashes, 0 en dashes
- Prose gate on PR body with --dupes: exit 0, 0F/0W
- Behavior change: a report compared with itself is now rejected; one existing test was updated for this
- Not changed: verify-physics-conservation-braid.yml exists only on
  feat/physics-conservation-obstruction-braid-lean, not here or on main, so its KeyError needs a fix there
- Not run: full VergeCore lake build and leanchecker --fresh (no Lean sources changed; fixtures were built)
- READY_TO_PUSH: YES
