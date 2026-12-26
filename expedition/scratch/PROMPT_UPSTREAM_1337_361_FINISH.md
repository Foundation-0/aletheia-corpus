# Finish Upstream PR #3 (PI-Approved): `1337isnot1337/solved-conjectures` Erdős #361

**CRITICAL RULES:**
- **MATH ONLY — ZERO mention of process, workflow, swarms, SOPs, or methodology!**
- **NEVER run `leanchecker --help`!**
- Already cloned & staged at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_1337_361` (branch `feat/erdos-361-involution-d-gt-half`) with `results/erdos-361-involution/{Erdos361Involution.lean, verify_erdos361_wall.py, verify_q3_and_neighbors.py}`!

Finish cleanly in <=12 turns (batch shell commands!):
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md`, AND `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_1337_361/AGENTS.md` + `README.md` (follow EVERY repo layout/Lean/CI rule in her `AGENTS.md`, e.g., `results/` index, `lean-toolchain`, `lakefile.toml`, `-M8192` memory gate, check if `results/erdos-361*` already exists so we extend cleanly without clobbering!).
2. Verify `results/erdos-361-involution/` in ONE batched command:
   - Add `lakefile.toml` + `lean-toolchain` (matching her repo's convention or standalone `v4.36.0`) + `.gitignore` (ignoring `.lake/` and `__pycache__/`).
   - Run `lake build && timeout 180s lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh Erdos361Involution` (confirm RC=0, 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, standard axioms only).
   - Run 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) on BOTH `verify_erdos361_wall.py` (9,696 gates) and `verify_q3_and_neighbors.py` (43 gates) -> confirm identical stdout SHA-256, 0 bare asserts, 0 `__pycache__`.
3. Write `results/erdos-361-involution/README.md` in Raz's `apros` voice (**strictly math only! zero process/workflow/SOPs/internal IDs/host paths**):
   - Exact $d > 1/2$ involution reduction: $V_G(\nu;d) = (d-1/2) + B_G(\nu;1-d)$ for every finite abelian $G$, $\nu \in G$, $1/2 < d < 1$ via $\phi(z) = (1,\nu)-z$ (attained by $\Omega = \langle M \cup R \rangle$).
   - Exact uncapped Q3 verification $F_{1/2}(n) = \lceil n/6 \rceil + 1$ for all even $32 \le n \le 112$, exact finite exception set $\{2,12,16,18,22,24,30\}$, explicit witness $F_{1/2}(42)=8$ ($4/21 < 1/3$), honest reduction to the charging lemma with counterexample $A_{\mathrm{lo}}=\{2,10,11\}$ at $N=17$ to naive closing inequalities.
   - Non-abelian ($S_3, D_4, Q_8$) even-cycle survival + zero-cost two-target matching union + cylinder defect $\le |G|$.
   - Reproducibility commands.
4. Run leak scan: `rg -n '/home/|shahid|LPI-|SOP-|CS-|W2-|EXP-|Track S|AUDIT_LOG|aletheia|swarm|kaizen' results/erdos-361-involution` -> 0 hits! Verify `git status` shows ONLY our clean files (0 `.lake/`, 0 `__pycache__`).
5. Commit, `git push -u origin feat/erdos-361-involution-d-gt-half`, and open upstream PR on `1337isnot1337/solved-conjectures`:
   `gh pr create --repo 1337isnot1337/solved-conjectures --head ahrazzle:feat/erdos-361-involution-d-gt-half --base main ...` (**math-only `apros` body!**).
6. Check `teorth/erdosproblems` (via `gh api repos/teorth/erdosproblems/contents/data/problems.yaml` or `gh search code --repo teorth/erdosproblems "361"`) to see if `teorth/erdosproblems` stores the problem statement text (`n/3` typo) or metadata only; if it stores the `n/3` typo with no open PR/issue fixing it, open a brief issue citing $F_{1/2}(42)=8$ ($4/21<1/3$). Also save the ready-to-send `apros` draft for the `arXiv:2612.28414v1` authors & `erdosproblems.com/361` comment to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/OUTREACH_ERDOS361_AUTHORS_AND_FORUM.md`.
7. Remove `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_1337_361` cleanly after confirming PR URL.
8. Write compact <=25L receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/UPSTREAM_PR_1337_361_RECEIPT.md` with PR URL, commit SHA, Lean + 3x R4 verification, `teorth/erdosproblems` finding/URL, outreach draft path, leak scan=0, cleanup=YES.
