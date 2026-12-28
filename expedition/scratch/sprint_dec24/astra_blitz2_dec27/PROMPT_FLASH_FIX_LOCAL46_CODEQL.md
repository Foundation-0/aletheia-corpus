You are fixing a CodeQL `cpp/int-overflow` failure on an already-open PR for `Moissanite-Labs/weft-loom` (branch `feat/meridian-e2e-graph-bridge`).

### Context
- Source deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local46_ultra_meridian_e2e_bridge`
- Target repo: `Moissanite-Labs/weft-loom`
- Existing PR branch: `feat/meridian-e2e-graph-bridge` (already open; all Actions CI jobs including `indexes` passed on the first run!).
- ONLY CodeQL failed with 26 `cpp/int-overflow` alerts ("Multiplication result may overflow 'int' before it is converted to 'size_type'") inside:
  - `experiments/meridian-e2e-graph-bridge/src/baselines.hpp`
  - `experiments/meridian-e2e-graph-bridge/src/learn.hpp`
  - `experiments/meridian-e2e-graph-bridge/src/soft.hpp`
  (Also check any other `.hpp`/`.cpp` under `experiments/meridian-e2e-graph-bridge/src/` for similar `int * int` -> `size_t` / vector indexing patterns so ZERO CodeQL alerts remain!)

### Exact Steps
1. Clone `Moissanite-Labs/weft-loom` into `/tmp/pr_fix_local46_codeql` and checkout `feat/meridian-e2e-graph-bridge`.
2. Query the open PR number and exact CodeQL / check-run alert details via `gh pr list --repo Moissanite-Labs/weft-loom --head feat/meridian-e2e-graph-bridge` and `gh api repos/Moissanite-Labs/weft-loom/code-scanning/alerts --jq ...` (or inspect every `int * int` expression converted to `size_t` / indexing in `src/*.hpp` and `src/*.cpp`).
3. Fix EVERY `int * int` -> `size_t` / `size_type` overflow alert cleanly in `experiments/meridian-e2e-graph-bridge/src/` by widening the multiplication operands to `std::size_t` (e.g. `static_cast<std::size_t>(a) * static_cast<std::size_t>(b)` or using `std::size_t` for index variables/dimensions where appropriate). Do NOT change the mathematical algorithm or public CLI behavior.
4. Recompile and re-run the full C++ build & test/benchmark verification scripts inside `experiments/meridian-e2e-graph-bridge/` (with `-Wall -Wextra -Werror` or the repo's exact build script) AND confirm that all headline test invariants still pass 100% identically (`8,000/8,000` OOD accuracy, zero-axiom Lean check if touched—do not touch Lean files unless needed, zero regressions!).
5. Update `experiments/meridian-e2e-graph-bridge/SHA256SUMS` ONLY for the modified `src/*.hpp`/`src/*.cpp` files (keep all other checksums intact) and verify `sha256sum -c SHA256SUMS` passes 100% cleanly!
6. Run strict hygiene check across the PR diff: ZERO internal IDs (`LOCAL46`/`local46`/`sprint_dec`/`LPI-`/`EXP-Q`/`SOP-`/`CS-`/`Track S`), ZERO `/home/` paths, ZERO `.html` links, ZERO `Co-Authored-By`, ZERO vendor/model/CLI names.
7. Commit cleanly on `feat/meridian-e2e-graph-bridge` (do NOT force-push unless needed; a clean follow-up commit is preferred), verify `git archive HEAD:experiments/meridian-e2e-graph-bridge | tar -x` passes `sha256sum -c SHA256SUMS` 100% OK, and `git push origin feat/meridian-e2e-graph-bridge`.
8. Watch ALL checks via `gh pr checks <PR_NUM> --repo Moissanite-Labs/weft-loom --watch` (up to 6 min). Confirm BOTH Actions CI (including `indexes`) AND `CodeQL` pass with 0 new alerts! If any remaining `cpp/int-overflow` alert appears, fix it, re-test, re-checksum, push, and re-watch until 100% GREEN.
9. Clean up `/tmp/pr_fix_local46_codeql` after pushing and verifying green CI.
10. Write a concise receipt (`<=35` lines) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local46_ultra_meridian_e2e_bridge/NANO_SHIP_LOCAL46_RECEIPT.md`
    containing: PR URL, commit SHA(s), exact files patched, count of `cpp/int-overflow` fixes, C++ re-test parity result, `git archive` vs `SHA256SUMS` count, and final `gh pr checks` table showing 100% GREEN including CodeQL.
