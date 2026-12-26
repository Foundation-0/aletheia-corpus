# 0thernes batch 3 (non-Erdős) return PRs

| Repo | PR | Head | Status |
|---|---|---|---|
| quantum_geometric_tensor | https://github.com/0thernes/quantum_geometric_tensor/pull/1 | ahrazzle:fix/householder-qr @ 650d1aa | open, MERGEABLE, no CI configured |
| xenophora | https://github.com/0thernes/xenophora/pull/4 | ahrazzle:fix/stuart-landau-phase @ 32e181f | open, MERGEABLE, only CodeRabbit (skipped) |
| libirrep | https://github.com/0thernes/libirrep/pull/1 | ahrazzle:fix/racah-factorial-table @ ddfb167 | open, MERGEABLE, no CI configured |

Preflight: live default-branch heads matched the pinned bases (QGT 770994a, libirrep 6c6acab, xenophora 7b95323). All MIT. No open PRs or fixes upstream. Only libirrep and xenophora have a CONTRIBUTING.md; neither requires AI-assist confirmation.

## Verification
- QGT: new test aborts on base (`got 0.9599998, expected 0`), passes patched under -Wall -Wextra and ASan+UBSan. The full CMake build fails on this host before and after the patch in untouched files (`advanced_memory_system.c`, `memory_optimization_linux.c`), so the test is compiled directly against `matrix_qr.c`.
- xenophora: `npm test` 8/8; independent RK4 check, 240 cases, max error 4.8e-11; mutants fail the regression. Renderer not run.
- libirrep: baseline TSan data-race witness at `init_small_factorial_`; patched `make asan ubsan` 76/76; CMake Release + CTest 76/76. TSan could not be re-run in this session (the sanitizer segfaults at startup on this kernel), so the race witness comes from the earlier run's log. `make lint` has pre-existing violations on base and patched; added lines add none.
- Hygiene: author/committer Ahraz Arifuddin, no Co-Authored-By, no internal IDs, host paths or model names in commits or PR bodies. PYCACHE=0, no GPU, Lake or weights.
