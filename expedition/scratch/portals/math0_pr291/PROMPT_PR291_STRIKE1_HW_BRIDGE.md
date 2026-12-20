# Task: `math0#291` Strike 1 — Machine-Bridge `HasseWeilRat.lean` to Pinned `formal-conjectures` `HasseWeil` + Warm-Cache Kernel Check

Auto-dispatched per `LPI-200` (`Foundation-0/math0` PR `#291`, head `cd2afeb9`).

## Hard Rules
- **NEVER write to or build inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/repo/.lake/`** (keep that warm 9,608-`.olean` cache strictly read-only!).
- Do NOT merge, comment on, or push to `Foundation-0/math0#291`.

## Steps
1. Read `scratch/portals/math0_pr291/pr291_repo/hasse-weil/HasseWeilRat.lean`, `bridge/WeakBSDBridge.lean`, and all files under `hasse-weil/` and `bridge/` in `pr291_repo`.
2. Fetch/read the EXACT pinned upstream `HasseWeil` statement from `google-deepmind/formal-conjectures` (check `scratch/portals/math0_pr291/fetch/` first — `task-69072` already fetched live pins! Otherwise fetch via `gh api`).
3. Perform an **exact symbol-by-symbol & definition-by-definition comparison** between:
   - `hasse-weil/HasseWeilRat.lean`'s statement (and every Mathlib / custom symbol it uses), AND
   - the pinned upstream `formal-conjectures` `HasseWeil` statement (including every definition beneath `LFunction.lean` that `HasseWeil` references!).
4. Check whether `HasseWeilRat.lean`'s conclusion is **defeq / provably equivalent** to the pinned `formal-conjectures` `HasseWeil` statement (or if there is any mismatch in `WeierstrassCurve`, `IsElliptic`, `LFunction`, completed $L$-function $\Lambda(E, s)$, sign $\varepsilon(E) \in \{\pm 1\}$, conductor $N_E$, or domain $\mathbb{C}$).
   - If a clean Lean bridge lemma `HasseWeilBridge.lean` (mirroring `bridge/WeakBSDBridge.lean`) can prove exact equivalence (`HasseWeilRat ↔ pinned formal-conjectures HasseWeil`), draft and test-compile it in an isolated scratch directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/hw_bridge_check/`!
5. Check live GitHub Actions / PR CI checks on `Foundation-0/math0#291` (`gh pr checks 291 --repo Foundation-0/math0`) AND check how many of the 1,405 Hasse–Weil modules already have precompiled `.olean`s in `scratch/portals/bsd_further_1337/repo/.lake/` (read-only inventory only!). If all 1,405 `.olean`s exist (or can be verified read-only via a temporary Lake project referencing existing `.olean`s, exactly like `task-68937` did!), run `#print axioms` + `$HOME/.local/bin/leanchecker --fresh` on the Hasse–Weil root theorem!

## Output
Write a crisp `<=30`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_PR291_STRIKE1_HW_BRIDGE.md` (and detailed comparison in `STRIKE1_HW_BRIDGE_REPORT.md`) giving:
- Exact verdict: `EXACT_MATCH` / `BRIDGEABLE_EQUIV` / `STATEMENT_MISMATCH` (with exact diff!).
- Live PR `#291` CI check status (all jobs!).
- Warm-cache `.olean` coverage of the 1,405 modules (`X / 1405`), plus `#print axioms` & `leanchecker --fresh` result if runnable without building 1,405 modules from scratch.
- Exact status of `HasseWeilBridge.lean` if drafted & compiled.
