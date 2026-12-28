You are a careful release engineer shipping a verified pure-mathematics Lean 4.37.1 (`Init`-only) study (`SimplicialTopology`) to `Foundation-0/math0` as a clean Draft PR (matching `#434` and `#435`).

EXECUTION RULE (CRITICAL):
- NEVER call `self.wait` or sleep/poll inside long loops! Use bounded `gh pr checks` polling cleanly.
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). NEVER touch the GPU!
- NEVER edit `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v40_simplicial_topology_sperner/deliverable/` directly (read-only source).
- Author MUST be `shahid arifuddin <shahid@askaconsult.com>` with ZERO `Co-Authored-By` trailers.
- ZERO internal IDs (`OPUS56*`, `V40`, `Track S*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`), ZERO model/vendor/CLI/agent names, ZERO `/home/` host paths, ZERO em dashes (`—`), ZERO `.lake/`, ZERO `__pycache__`/`*.pyc`.
- MUST follow `apros` skill (`[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`): read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first, check `README.md`, `FINDINGS.md`, and the PR body with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0` errors, `0` warnings) BEFORE creating the PR AND verify live read-back via `gh pr view` AFTER creating the PR!

SOURCE DELIVERABLE:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v40_simplicial_topology_sperner/deliverable/`
- Independent blinded 7-gate audit PASSED (`VERDICT: PASS`, 0 R1, 0 R2, 2 minor R3 robustness notes; `46/46 SHA256SUMS` OK, `624` public Lean 4.37.1 `Init`-only theorems, `178` axiom-free, `0` forbidden axioms across `2,518` constants, `lake build --wfail` 0 warnings, `leanchecker --fresh` PASS, `1,338/1,338` kernel==Python parity across `138` stored + `1,200` random mutants, byte-identical 3-mode Python, `9/9` Lean negative controls, zero-shared-code SNF/GF(2) PASS, `apros 0/0` on BOTH docs).

TARGET REPO & PATH:
- Repo: `Foundation-0/math0`
- Fresh clone into `/tmp/ship_simplicial_math0_pr` (DELETE `/tmp/ship_simplicial_math0_pr` + `/tmp/pr_*simplicial*.md` after PR is created and ALL CI + CodeQL checks pass!).
- Branch: `studies/simplicial-topology-sperner-surfaces` (off `origin/main`).
- Destination directory inside repo: `studies/simplicial-topology-sperner-surfaces/`

STEPS:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
2. Clone `Foundation-0/math0` (`gh repo clone Foundation-0/math0 /tmp/ship_simplicial_math0_pr -- --depth 1`) and create branch `studies/simplicial-topology-sperner-surfaces` from `origin/main`.
3. Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v40_simplicial_topology_sperner/deliverable/.` into `/tmp/ship_simplicial_math0_pr/studies/simplicial-topology-sperner-surfaces/`.
4. Verify inside `/tmp/ship_simplicial_math0_pr/studies/simplicial-topology-sperner-surfaces/`:
   - `sha256sum -c --status SHA256SUMS` (`46/46` OK).
   - Confirm `0` `.lake/`, `0` `__pycache__`, `0` `/home/` paths, `0` internal IDs, `0` em dashes.
   - Run `verify_apros_gate.py --dupes --strict` on `README.md` and `FINDINGS.md` (`0/0` on both).
   - Check `git status` and ensure ALL `47` files (`46` hashed + `SHA256SUMS`) are staged cleanly (`git add -f` if any file is matched by root `.gitignore`, verify zero missing hashed files!).
5. Commit cleanly with `git -c user.name="shahid arifuddin" -c user.email="shahid@askaconsult.com" commit -m "Add exact Lean 4.37.1 simplicial topology, Sperner, surfaces and planarity study"` (ZERO `Co-Authored-By`), and push branch `studies/simplicial-topology-sperner-surfaces` to `origin`.
6. Write PR body to `/tmp/pr_body_simplicial_math0.md` in Raz's voice with exact verified numbers:
   - `624` public Lean 4.37.1 (`Init`-only) theorems (`178` axiom-free, `0` forbidden axioms across `2,518` constants, `lake build --wfail` 0 warnings, `leanchecker --fresh` PASS, `0` external deps).
   - Five unified pillars: arbitrary-commutative-ring chain complexes with `d o d = 0` (`bd1_bd2`, `bd2_bd3`), Euler-Poincare over arbitrary fields, and exact simplicial subdivision invariants (edge cut, stellar split, Pachner flip); 1D and 2D Sperner lemmas plus discrete Brouwer fixed-point theorem on `T_N` for every `N`; closed connected surface Betti numbers and `H_1` torsion (`Z/2` vs torsion-free) separating the torus `T^2` from the Klein bottle `K^2` over `Z` while agreeing mod 2 (alongside `S^2` and `RP^2`), plus the explicit disconnected counterexample `S^2 u RP^2` (`cycle_without_orientation`); hereditary MacLane cycle-space planarity yielding `E <= 3V - 6`, triangle-free `E <= 2V - 4`, constructive 6-coloring, and exact non-planarity + criticality of `K_5` and `K_{3,3}` (plus why single-graph Euler inequality alone fails heredity); and a verified certificate kernel where Lean==Python parity across `1,338` checks (`138` stored + `1,200` mutants) is backed by kernel soundness, byte-identical 3-mode stdlib Python, `9/9` Lean negative controls, and `46/46 SHA256SUMS`.
   - Honest limits stated clearly (general continuous Brouwer/Jordan/Kuratowski converse remain beyond the finite combinatorial setting).
   Run `verify_apros_gate.py /tmp/pr_body_simplicial_math0.md --dupes --strict` until `0` errors & `0` warnings!
7. Open a DRAFT PR (`--draft`, matching `#434` and `#435`) via `gh pr create --repo Foundation-0/math0 --draft --base main --head studies/simplicial-topology-sperner-surfaces --title "Add exact Lean 4.37.1 simplicial topology, Sperner, surfaces and planarity study" --body-file /tmp/pr_body_simplicial_math0.md`.
8. Read back live PR body via `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body -q .body > /tmp/pr_live_simplicial_math0.md` and confirm `verify_apros_gate.py /tmp/pr_live_simplicial_math0.md --dupes --strict` reports `0/0`!
9. Wait for CI + CodeQL checks (`gh pr checks <PR_NUM> --repo Foundation-0/math0 --watch` or bounded check until complete). Confirm 100% PASS!
10. Clean up `/tmp/ship_simplicial_math0_pr`, `/tmp/pr_body_simplicial_math0.md`, `/tmp/pr_live_simplicial_math0.md`, and write a concise receipt (`<= 35` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v40_simplicial_topology_sperner/NANO_SHIP_OPUS56_V40_RECEIPT.md` with PR URL, PR number, commit SHA, file count, `SHA256SUMS` status, live `apros` score, and exact CI+CodeQL status.
