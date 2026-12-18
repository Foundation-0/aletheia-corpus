# Ship Foundation-0/math0 PR for Erdős #616 & #644 (`studies/erdos-open-progress/erdos-616-644/`)

Be maximally efficient (batch shell commands so you finish in <=15 tool turns!).

Steps:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md` FIRST (mandatory for `README.md` and PR body). Also read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/neon_erdos_geom/FINDINGS.md` (23L).
2. Create a clean git worktree off `origin/main` from `[REDACTED_SECRET:unix_home_path]/Projects/math0`:
   `git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 fetch origin main && git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree add -b feat/erdos-616-644-lean-theorems [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_616_644 origin/main`
3. Populate `studies/erdos-open-progress/erdos-616-644/` inside the worktree:
   - `.gitignore` ignoring `.lake/` and `__pycache__/`
   - `lean/`: copy `Erdos616And644.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/neon_erdos_geom/lean_erdos_616_644/`.
   - Copy `oracle_a_616_644.py` and `oracle_b_616_644.py` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/neon_erdos_geom/`.
   - Set `chmod 644` on all tracked files. Scrub any internal IDs (`LPI-`/`SOP-`/`W2-`/`CS-`/`EXP-`/`Track S`/`AUDIT_LOG`) or `/home/` paths in comments/strings ONLY (do NOT alter any theorem statement, proof, or oracle assertion!).
4. Verify in ONE batched command inside `studies/erdos-open-progress/erdos-616-644/`:
   - Check 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe` in `lean/Erdos616And644.lean`.
   - `cd lean && lake build && lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh Erdos616And644` (confirm RC=0 and standard axioms only `[propext, Classical.choice, Quot.sound]`).
   - Run 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) on BOTH `oracle_a_616_644.py` and `oracle_b_616_644.py`, confirming identical stdout SHA-256 across all 3 runs, 0 bare asserts, 0 `__pycache__`.
5. Write `studies/erdos-open-progress/erdos-616-644/README.md` in Raz's voice (`apros` style — direct, causally dense, honest about full conjectures remaining open, zero internal IDs, zero `/home/` paths) covering:
   - **Erdős #616** (3-uniform-local covering/transversal problem, $3r/16 \le t(r) \le r/5 + O(1)$):
     * Universal $s$-intersecting lemma (`(s-1)(t-1) < r`) & universal Helly-order Farkas bounds ($m \ge 4$).
     * Complete 4-intersecting closure: $11t \le 2r + 9$ (strictly below $3r/16$ for $r \ge 176$).
     * Pairwise & triple closure: $5t \le r+4$; $9s \ge 10t \implies 16t \le 3r + 12$ (exact $3/16$ threshold); $3s + 2|E_0 \cap E_2 \cap E_3| \le r+2$.
     * Complement-design star rigidity on $[3t-1]$ ($t \ge 2$) via 2-step Kneser graph $KG(2t-1, t-1)$ connectivity.
     * Exact $k$-edge symmetric all-4-empty LP: $r_{\min}(k) = 6 - 4/(k-2)$, plus the exact knife-edge obstruction ($m=4, s \in [t, 10t/9), \max(y_0,y_1) < 7t/6$) where $C_5$ and 6-edge symmetric Venn LPs survive at $r=5t$.
   - **Erdős #644** ($P(r,2)$ hypergraph transversal problem, $f(k,7) \sim 3k/4$):
     * Sharpened Fano static killing under $P(7,2)$: $\tau(H) \le \lfloor |E_0 \cup E_1 \cup E_2|/2 \rfloor + 1$.
     * Exact $\alpha \ge 1/2$ pairwise-intersection closure: $\tau(H) \le \lfloor 3k/4 \rfloor + 1$ (matching FKW99's $f(4m,7) \ge 3m+1$ to the exact integer), plus universal lower bound $f(k,r) \ge \lceil \frac{\gamma(r)}{1-\gamma(r)} k \rceil$ with $\gamma(7) = 3/7$.
     * Exact obstructions: $PG(\lceil r/2 \rceil, q)$ hyperplanes refuting bounded $\tau^*$, 5-edge AM-GM wall $2/\sqrt{5} > 7/8$, adaptive 4-edge rectangle hitting $7/8$, and naive vertex blow-up breaking $P(r,2)$.
   - Reproducibility commands (`lake build`, `leanchecker --fresh`, `python3 -I -B oracle_a_616_644.py`, `python3 -I -B oracle_b_616_644.py`).
6. Run leak scan: `rg -n '/home/|shahid|LPI-|SOP-|CS-|W2-|EXP-|Track S|AUDIT_LOG|aletheia-corpus' studies/erdos-open-progress/erdos-616-644` -> 0 hits! Ensure `git status` shows ONLY files under `studies/erdos-open-progress/erdos-616-644/` (0 `.lake/`, 0 `__pycache__`).
7. Commit, `git push -u origin feat/erdos-616-644-lean-theorems`, open PR on `Foundation-0/math0` (`gh pr create` with `apros` prose body, zero internal IDs/host paths).
8. Remove the temporary worktree cleanly:
   `git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree remove --force [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_616_644`
9. Write compact <=25L receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_MATH0_616_644_RECEIPT.md` with PR URL, commit SHA, Lean file + 13 theorems + `leanchecker --fresh` RC=0 + axioms, both oracles' 3x R4 SHA-256, leak scan=0, worktree removed=YES.
