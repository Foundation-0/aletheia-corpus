# Fast Pareto Strike M1 (`muse-ember-1.1` FREE) — `Foundation-0/bayt-al-hikma` $\sin 3^\circ$ Algebraic Correction + Multi-Org Open-PR Hygiene Sweep

## Mission (Fast Lightweight Pareto Work — Zero Frontier Quota!)
You are running on `muse-ember-1.1` (fast, lightweight, FREE Pareto peer). Execute two crisp, high-value engineering & maintenance tasks:

### Task 1 — Exact $\sin 3^\circ$ Algebraic Correction for `Foundation-0/bayt-al-hikma` (`SOP-23` Side Catch)
1. Inspect `Foundation-0/bayt-al-hikma` (both `main` and PR `#28` via `gh pr view 28 --repo Foundation-0/bayt-al-hikma --json state,headRefName,files,url`):
   - Check where `alkashi-iterative-cert/README.md` (or related file) erroneously describes $\sin 3^\circ$ as "transcendental" (when $\sin 3^\circ = \sin(\pi/60)$ is **algebraic** of degree 8 over $\mathbb{Q}$, expressible in real radicals via $\sin(18^\circ - 15^\circ) = \sin 18^\circ \cos 15^\circ - \cos 18^\circ \sin 15^\circ$, whereas al-Kāshī's famous trisection cubic targets $\sin 1^\circ$ which is ALSO algebraic — of degree 24 over $\mathbb{Q}$, not constructible by straightedge-and-compass / nested quadratic radicals, NOT transcendental!).
2. Verify in exact integer/$\mathbb{Q}$ Python (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) the exact degree-8 minimal polynomial $P_8(x) \in \mathbb{Z}[x]$ of $\sin 3^\circ$ (verify irreducibility / cyclotomic divisibility via exact Chebyshev polynomial $T_{15}$ / $U_{14}$ and exact high-precision rational interval enclosure proving $P_8(\sin 3^\circ) = 0$!).
3. Action depending on `bayt-al-hikma#28` state:
   - If `#28` is **MERGED** on `main`: shallow-clone `Foundation-0/bayt-al-hikma` into `/tmp/work_m1_bayt`, create branch `fix/sin-3deg-algebraic-minimal-poly`, fix the erroneous wording cleanly (explaining precisely: $\sin 3^\circ$ is algebraic of degree 8, constructible in quadratic radicals via $18^\circ - 15^\circ$, while $\sin 1^\circ$ is algebraic of degree 24 and non-constructible by straightedge-and-compass via cubic trisection — neither is transcendental!), add a compact exact Python verification script (`alkashi-iterative-cert/verify_sin3_algebraic.py`), apply `apros` prose (`[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: British spelling, concise, grounded, zero internal IDs/host paths/AI names), push & open a clean PR on `Foundation-0/bayt-al-hikma` (do NOT merge!). Clean `/tmp/work_m1_bayt` afterwards.
   - If `#28` is still **OPEN** (peer-owned WIP): do NOT push to the peer's branch! Instead, post ONE concise, helpful, `apros`-clean code-review comment on `Foundation-0/bayt-al-hikma#28` citing the exact algebraic correction + exact degree-8 minimal polynomial of $\sin 3^\circ$ (and degree-24 algebraic non-constructibility of $\sin 1^\circ$).

### Task 2 — Cross-Org Open-PR CI & Mergeability Triage Sweep (Read-Only)
Run a fast read-only audit (`gh pr list`) across our 6 key active repos (`Foundation-0/quantum`, `Foundation-0/hawking`, `Foundation-0/continuum`, `Foundation-0/math0`, `Foundation-0/point-charges`, `Foundation-0/spectral-inertia`, `Foundation-0/gfq-codes`, `Foundation-0/verge`, `Moissanite-Labs/siliquant`, `Moissanite-Labs/silikernels`, `Moissanite-Labs/hone`) reporting every open PR's number, branch, CI check rollup (`PASS`/`FAIL`/`NONE`), and mergeability (`MERGEABLE`/`CONFLICTING`) so any broken CI or conflict is surfaced immediately.

## Output
Write a compact `<= 30`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_MUSE_M1_BAYT_PR_HYGIENE_DEC13.md` containing:
- Exact action taken on `Foundation-0/bayt-al-hikma` (PR URL + HEAD SHA OR review comment URL) + exact verified minimal polynomial of $\sin 3^\circ$ (`3x` Python mode status);
- Compact open-PR health table across all 11 repos flagging any failing CI or merge conflicts.
