# Upstream PR #3 (PI-Approved): `1337isnot1337/solved-conjectures` Erdős #361 + `erdosproblems` Typo Check & Author Outreach Draft

PI explicitly approved posting this upstream PR including to `1337isnot1337/solved-conjectures` (2026-12-18).
**CRITICAL PI RULE FOR `1337isnot1337/solved-conjectures`:**
- **MATH ONLY — ZERO mention of process, workflow, swarms, SOPs, or methodology!**
- Joint credit where building on her existing `erdos-361` work!
- Raz's `apros` prose (direct, causally dense, zero hype, zero internal IDs, zero `/home/` paths).

Source verified work:
- Shipped reference in `Foundation-0/math0#187` (`05db5a27`, `studies/erdos-open-progress/erdos-361/`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_qwen/{FINDINGS.md, REPORT.md, verify_erdos361_wall.py}`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_q3_proof/{FINDINGS.md, REPORT.md, verify_q3_and_neighbors.py}`

Execute cleanly:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md` FIRST (mandatory for ALL external writing!).
2. Inspect `1337isnot1337/solved-conjectures` thoroughly (`SOP-9`):
   - Check `README.md`, `CONTRIBUTING.md`, directory layout, non-`main` branches, open PRs, AND review comments on our previously merged PRs (`gh pr list -R 1337isnot1337/solved-conjectures --state all --limit 25`) so we follow every piece of her repo guidance!
   - Inspect `erdos-361*` (or wherever Erdős #361 lives in her repo!) to see what is already proved/formalized there and make sure our contribution cleanly extends/strengthens it without colliding or duplicating!
3. Fork/sync `1337isnot1337/solved-conjectures` to `ahrazzle/solved-conjectures` and clone into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_1337_361` (`git checkout -b feat/erdos-361-involution-d-gt-half origin/main`).
4. Add our clean, math-only Erdős #361 contribution matching her repo's directory and Lean/Python conventions:
   - Pure-`Init` Lean 4 proof (`Erdos361Involution.lean`, from `Foundation-0/math0#187` commit `05db5a27` — fetch cleanly via `git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 show 05db5a27:...` or `gh api` — verified with `lake build && timeout 180s lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh Erdos361Involution`, standard axioms only, 0 `sorry`/`axiom`/`native_decide`/`unsafe`).
   - Exact Python verifiers (`verify_erdos361_wall.py` 9,696/9,696 gates + `verify_q3_and_neighbors.py` 43/43 gates, cleaned of any internal strings/paths, 3x R4 parity PASS, 0 bare asserts, 0 `__pycache__`).
   - Concise `README.md` (math only! `apros` prose) covering:
     * Exact $d > 1/2$ involution reduction: $V_G(\nu;d) = (d-1/2) + B_G(\nu;1-d)$ for every finite abelian $G$, $\nu \in G$, $1/2 < d < 1$ via $\phi(z)=(1,\nu)-z$ (attained by composite $\Omega = \langle M \cup R \rangle$).
     * Exact uncapped Q3 verification $F_{1/2}(n) = \lceil n/6 \rceil + 1$ for all even $32 \le n \le 112$, exact finite exception set $\{2,12,16,18,22,24,30\}$, explicit witness $F_{1/2}(42)=8$ ($4/21 < 1/3$), honest reduction to the charging lemma with falsification of naive closing inequalities at $N=17$, $A_{\mathrm{lo}}=\{2,10,11\}$.
     * Non-abelian ($S_3, D_4, Q_8$) even-cycle survival + zero-cost two-target matching union + cylinder defect $\le |G|$.
   - Run leak scan (`rg -n '/home/|shahid|LPI-|SOP-|CS-|W2-|EXP-|Track S|AUDIT_LOG|aletheia|swarm|kaizen' <added_files>` -> 0 hits!).
   - Commit, push `feat/erdos-361-involution-d-gt-half` to `ahrazzle/solved-conjectures`, and open PR on `1337isnot1337/solved-conjectures` (`gh pr create --repo 1337isnot1337/solved-conjectures --head ahrazzle:feat/erdos-361-involution-d-gt-half --base main`) — strictly math-only `apros` body!
5. **Also check `teorth/erdosproblems` (and `google-deepmind/formal-conjectures`) for the Erdős #361 `n/3` statement typo:**
   - Check `teorth/erdosproblems` (`data/problems.yaml` or problem 361 entry) via `gh api`. If `teorth/erdosproblems` (or `formal-conjectures`) contains the `n/3` vs `n/6 + o(n)` statement typo AND has no existing open PR/issue fixing it, open a clean upstream PR or issue citing our exact verified witness $F_{1/2}(42)=8$ ($4/21 < 1/3$)!
   - Also inspect the `arXiv:2612.28414v1` authors & write a ready-to-send `apros` outreach message draft for the `arXiv:2612.28414v1` authors + `erdosproblems.com/361` comment in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/OUTREACH_ERDOS361_AUTHORS_AND_FORUM.md` (do NOT email automatically — save draft for PI!).
6. Remove `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_1337_361` cleanly after confirming PR URL(s).
7. Write compact <=25L receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/UPSTREAM_PR_1337_361_RECEIPT.md` with `1337isnot1337` PR URL, commit SHA, Lean + 3x R4 verification, `teorth/erdosproblems` check/PR/issue URL (if applicable), outreach draft path, leak scan=0, cleanup=YES.
