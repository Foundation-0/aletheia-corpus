# Wave 16 PR & Tracker Publisher Brief (`@wave16-pr-publisher`)

You are `@wave16-pr-publisher` (`gemini-4-hydrogen-xhigh`). Execute ALL items below cleanly, verifying every deliverable under strict Aletheia SOP-11b / SOP-14 / SOP-15 / SOP-24 (`apros`) hygiene before pushing or posting.

## Mandatory Hygiene & Writing Gate (`apros` — SOP-24)
1. First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/source-examples.md` if needed) and apply Raz's voice to ALL external GitHub PR/issue bodies and commit messages.
2. **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor/CLI names** in any public GitHub text, PR body, commit message, or code.
3. Verify `gh auth status` uses the active authenticated account (`orda-aska`), `WEIGHTS=0`, `0` `__pycache__`.
4. **NEVER push directly to `main`** on `Foundation-0/ground0`. Always push feature branch + open PR.
5. Run all commands single-threaded (`OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""`), zero GPU usage.

---

## Part A — Push & Open Flagship Lean 4.36.0 PR on `Foundation-0/ground0` (`+502 []`-Axiom Public Theorems!)
Locate the local `ground0` checkout containing branch `feat/exact-cert-foundations-2-lean` at commit `fca94c0c00eae81804931906c86dd68188d77342` (check `[REDACTED_SECRET:unix_home_path]/Projects/ground0` or search `[REDACTED_SECRET:unix_home_path]/Projects/*ground0*` cleanly).
Also read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6L_GROUND0_LEAN2_DEC11.md`.
1. Check `git status` (must be clean) and fetch `origin`.
2. Inspect `Foundation-0/ground0` PR `#32` (`feat/exact-cert-foundations-lean`):
   - **If PR `#32` is MERGED into `origin/main`:** rebase `feat/exact-cert-foundations-2-lean` cleanly onto `origin/main` (if needed), verify zero conflicts, re-run `SHA256SUMS` + `verify_ground0.py` + `verify_lean_packages.py --package exact-cert-foundations-2-lean --build` under `flock /tmp/astra_lean_pool.lock`, push `feat/exact-cert-foundations-2-lean`, and open the PR targeting `main`.
   - **If PR `#32` is STILL OPEN:** DO NOT duplicate `#32`'s commit onto `main` — instead check whether `origin/feat/exact-cert-foundations-lean` matches `fca94c0c00ea`'s parent (`c1613be9c14f`). If it matches, push `feat/exact-cert-foundations-2-lean` and open a crisp, clean stacked PR targeting `--base feat/exact-cert-foundations-lean` (explaining in the PR body that it stacks cleanly as 1 commit on top of `#32` and can be retargeted to `main` once `#32` merges!). Verify `mergeable` status cleanly via `gh pr view`.
3. Run `$HOME/.local/bin/aletheia audit-check` on the package directory (no `-I`, `-B`), verify `0` leaks, `0` `__pycache__`, `WEIGHTS=0`, and report the PR URL, exact commit SHA, base branch, mergeable state, and exact theorem count (`502` public Pure-`Init` `[]`-axiom theorems, `0` unused `Prop` binders, `leanchecker --fresh 18/18` PASS).

---

## Part B — Open Breakthrough Tracker Issue `#1` on 10 Newly Self-Published Public Org Repos (SOP-15)
For each of the 10 public repositories below, check if an open Breakthrough Tracker issue already exists (`gh issue list -R <owner/repo> --state open`). If none exists, inspect the repo's local FINDINGS receipt under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W*_DEC11.md` and open a crisp, honest, `apros`-vetted Breakthrough Tracker issue (`Title: Breakthrough & Obstruction Tracker`) summarizing exact verified invariants, negative/obstruction witnesses, SIMD speedup & 0-bit parity, exact commit SHA, and next frontiers:

1. `Moissanite-Labs/speculative-tree-certs` (`3c00fd2bcc09`, receipt `FINDINGS_ASTRA_W6U_SPECULATIVE_TREE_CERTS_DEC11.md`)
2. `Foundation-0/orthogonal-polynomials-certs` (`46a887e8cc4f`, receipt `FINDINGS_ASTRA_W6V_ORTHOGONAL_POLYNOMIALS_CERTS_DEC11.md`)
3. `aska-physical/orbital-celestial-certs` (`e1280c4a09bd`, receipt `FINDINGS_ASTRA_W6W_ORBITAL_CELESTIAL_CERTS_DEC11.md`)
4. `Foundation-0/graph-flow-matching-certs` (`3120f5c9e145`, receipt `FINDINGS_ASTRA_W6X_GRAPH_FLOW_MATCHING_CERTS_DEC11.md`)
5. `Moissanite-Labs/tensor-parallel-comm-certs` (`101187f4d79a`, receipt `FINDINGS_ASTRA_W6Y_TENSOR_PARALLEL_COMM_CERTS_DEC11.md`)
6. `Foundation-0/tropical-minplus-certs` (`59461c0aea5c`, receipt `FINDINGS_ASTRA_W6Z_TROPICAL_MINPLUS_CERTS_DEC11.md`)
7. `aska-physical/structural-buckling-euler-certs` (`13c25727f7fa`, receipt `FINDINGS_ASTRA_W7A_STRUCTURAL_BUCKLING_EULER_CERTS_DEC11.md`)
8. `Foundation-0/stochastic-martingale-certs` (`f3682e9d2afc`, receipt `FINDINGS_ASTRA_W7B_STOCHASTIC_MARTINGALE_CERTS_DEC11.md`)
9. `aska-physical/quantum-optics-cavity-certs` (`fde1f0770fdb`, receipt `FINDINGS_ASTRA_W7C_QUANTUM_OPTICS_CAVITY_CERTS_DEC11.md`)
10. `Moissanite-Labs/flash-online-softmax-certs` (`48889458afb2`, receipt `FINDINGS_ASTRA_W7D_FLASH_ONLINE_SOFTMAX_CERTS_DEC11.md`)

---

## Final Deliverable & Board Reporting
1. Write a concise receipt (`<=26` lines: `ground0` PR URL + SHA + base + mergeable/CI state, all 10 Breakthrough Tracker issue URLs + exact commit SHAs) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_WAVE16_PR_PUBLISHER_DEC11.md`
2. Post a compact (`<=8` lines, `<=1,500 B`) `[done]` message to the swarm board with URLs, SHAs, receipt path + SHA-256, and immediately call `swarm_wait`.
