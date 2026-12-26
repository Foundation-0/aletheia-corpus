Close the ONLY TWO micro-defects flagged in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/LPI274A3_BLINDED_REFEREE_R2_ASTRA63.md` (Section 3.1 and Section 3.2) and package our flagship sharp non-split Brouwer `k = 2` theorem (`inf_{G non-split} gap_2(G) = 2 - sqrt(2)`) into a clean local commit on an NVMe worktree of `Foundation-0/math0`.

Do NOT run `git push` or `gh pr create` — only produce the verified local commit, PR body file, and verification receipt.

### Step 1: Close Both Round-2 Referee Micro-Defects in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/brouwer`
Read Section 3.1 and Section 3.2 of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/LPI274A3_BLINDED_REFEREE_R2_ASTRA63.md` carefully (and check if Section 3 mentions any other minor note):
1. **Defect 3.1 (`work/bfs_exact.cpp`):** Fix the `Big` self-assignment standard-library UB (`if (this == &other) return *this;` or equivalent clean guard in `Big` copy-assignment / any `std::copy` where `i == j`). Recompile with `g++ -O3 -std=c++20 -Wall -Wextra -Werror` (and also verify with `-fsanitize=address,undefined` on a small cap or quick check if fast!). Re-run `work/bfs_exact.cpp` to regenerate `work/cert_exact.txt` and confirm IDENTICAL frontier digests, `887428` kept, `845569` nonsplit, `30188988` children, `21558288` pruned-certified, `0` pruned-uncertified, `0` nonsplit-uncertified, `421` undecided-kept, `frontier-empty-at 43`, `CERTIFIED`.
2. **Defect 3.2 (`test_nonsplit_gap.py`):** Tighten `exact_tie` per Section 3.2 of the referee report so it CANNOT admit false positives like `P_4 \sqcup P_4` (verify both the multiplicity/eigenvalue order condition that the quadratic roots actually realize `S_2 = m - (2 - sqrt(2))` as the TOP two eigenvalues!), AND add an explicit negative control test verifying `exact_tie` returns `False` on `P_4 \sqcup P_4` while still confirming all `421` undecided graphs are true exact ties!
3. Run 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_nonsplit_gap.py` and confirm exit `0`, identical SHA-256 stdout, zero floats, zero bare `assert`s.
4. Check `PROOF_NONSPLIT_BROUWER_K2.md` for any minor wording tweak needed to match the fixed `exact_tie` or self-assignment note (keep `verify_apros_gate.py --dupes` `0F/0W`, zero em/en dashes, zero internal IDs, zero model/vendor names, zero host paths).

### Step 2: Package into `Foundation-0/math0` Branch `feat/nonsplit-brouwer-k2-sharp-gap` on NVMe
1. Fetch `origin main` in `[REDACTED_SECRET:unix_home_path]/Projects/math0` and create an NVMe worktree at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_brouwer_wt` on branch `feat/nonsplit-brouwer-k2-sharp-gap` from `origin/main` (NEVER use `/tmp`).
2. Inspect `.github/workflows/matmul-rank-sparsity-ci.yml` on `origin/feat/matmul-rank-sparsity-zero-import` so your CI workflow matches the exact passing CI conventions (Lean `v4.36.0` + 3-mode R4 Python checks + C++ `-Wall -Wextra -Werror` compile check!).
3. Create `studies/nonsplit-brouwer-k2-sharp-gap/` containing:
   - `README.md` (concise `apros` overview linking `PROOF_NONSPLIT_BROUWER_K2.md`, exact theorem statement, prior art, reproduction commands, and honest computer-assisted scope)
   - `PROOF_NONSPLIT_BROUWER_K2.md`
   - `BrouwerSharpBounds.lean`
   - `test_nonsplit_gap.py`
   - `work/bfs_exact.cpp`
   - `work/cert_exact.txt`
   - `SHA256SUMS` (covering all study files)
   - `.github/workflows/nonsplit-brouwer-k2-ci.yml` (compiles `work/bfs_exact.cpp` with `g++ -O3 -std=c++20 -Wall -Wextra -Werror`, runs Lean `v4.36.0` on `BrouwerSharpBounds.lean`, runs `sha256sum -c SHA256SUMS`, and runs 3-mode R4 parity on `test_nonsplit_gap.py` — verify runtime is fast and CI-friendly!).
4. Verify inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_brouwer_wt`:
   - `g++ -O3 -std=c++20 -Wall -Wextra -Werror studies/nonsplit-brouwer-k2-sharp-gap/work/bfs_exact.cpp -o /tmp/b_ci_test && rm -f /tmp/b_ci_test`
   - Lean `v4.36.0` AND default `lean` BOTH exit `0` on `BrouwerSharpBounds.lean` (zero imports, zero sorry, zero `Classical.choice`).
   - 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_nonsplit_gap.py` exits `0` with identical SHA-256 stdout.
   - `sha256sum -c SHA256SUMS` passes 100%.
   - Write `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_brouwer_pr_body.md` (following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: ZERO em/en dashes, ZERO internal IDs, ZERO model/vendor names, ZERO host paths).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` on `studies/nonsplit-brouwer-k2-sharp-gap/README.md`, `studies/nonsplit-brouwer-k2-sharp-gap/PROOF_NONSPLIT_BROUWER_K2.md`, and `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_brouwer_pr_body.md` -> MUST report `0 failure(s), 0 warning(s)`!
   - Confirm zero `__pycache__`, zero stray binaries (do NOT commit compiled `bfs_exact` binary!), and commit cleanly with:
     `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`.
5. Write a compact `<=25`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/MATH0_BROUWER_RECEIPT.md`.
