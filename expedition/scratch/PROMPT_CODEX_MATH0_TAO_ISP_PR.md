# Task: Package & Push Terence Tao ISP (`arXiv:2612.21477`) Study PR to `Foundation-0/math0`

**Scope:** Pure mathematics (`H4`-safe, ZERO ML/RL, ZERO `lake build`s). Push a clean, self-contained, verified study PR to `Foundation-0/math0` under `studies/tao-isp-fejer-riesz-companion/` so it can be publicly linked and announced immediately.

## 1. Source Artifacts (Read & Copy Only Clean Verified Files)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_21477/fejer_riesz_isp/verify_fejer_riesz_isp.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_21477/fejer_riesz_isp/FEJER_RIESZ_ISP_CERT.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_21477/fejer_riesz_isp/FEJER_RIESZ_ISP_REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_21477/verify_sop27_isp_unlocks.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_21477/SOP27_ISP_UNLOCKS_CERT.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_21477/SOP27_WHY_PEEL_ISP_Q_I_AND_FEJER_RIESZ.md`

## 2. Clone & Branch Setup (HTTPS in `$HOME/.cache/aletheia-work/`)
- Clone `https://github.com/Foundation-0/math0.git` into `$HOME/.cache/aletheia-work/math0_tao_isp_pr` (`--depth 20`).
- Inspect `studies/` layout briefly to match existing conventions in `Foundation-0/math0`.
- Create branch `studies/tao-isp-fejer-riesz-companion` off `origin/main`.
- Create directory `studies/tao-isp-fejer-riesz-companion/`.

## 3. Files to Place in `studies/tao-isp-fejer-riesz-companion/`
1. `README.md` — Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first and write in Ahraz Arifuddin's crisp, direct, conceptually dense composed-research voice (normal capitalization, British/international spelling where natural, no generic hype or stock intros, ZERO internal IDs like `SOP-*`/`LPI-*`/`Track S*`/`EXP-*`/`CS-*`/`P538`/`K-12`/`U-1`, ZERO `/home/` paths, ZERO AI/model vendor names except citing Tao's paper's own published baseline numbers accurately as "the paper's original baseline (`30,000,013` / `1,933`)" and "Tao's tightened bound (`75,902`)"). Clearly present all verified improvements on Terence Tao, *The invariant subspace problem for finite-dimensional perturbations* / cyclic-chain shielding (`arXiv:2612.21477v1`):
   - **Real-scalar obstruction ($d \ge 3$) & Constructive $\mathbb{Q}[i]$ 4-orbit:** Over $\mathbb{R}$, $\sum u_j^2 \ge 0 > -2$ blocks real-scalar shielding for all $d \ge 3$; explicit $\mathbb{Q}[i]$ 4-orbits remove FTA / `Classical.choice` (`D=170` at $d=6, q=2$ vs baseline `1,933`).
   - **Pure-$\mathbb{Q}$ Companion-Block Theorem (eliminating $\mathbb{Q}[i]$ AND real-space doubling):** Replacing $1\times 1$ scalar diagonal entries with companion blocks $C_\varepsilon(g; T) \in \mathrm{Mat}_k(\mathbb{Q}[T]/(T^d))$ gives $Y^D = 0$, $\mathrm{rank} = dD$, full shielding `(d)&(e)`, zero FTA/Choice/complexification, and $D_{\mathbb{R}} = D_{\mathbb{C}}$: at $d=6, q=2$, reaches root-disk integer optimum **`D = 38`** (`50.9x` sharper than `1,933`) and strict operator-norm **`D = 42`** ($\|Y_{\mathrm{mid}}\|_{\mathrm{op}} < 2\varepsilon = 1$, `46.0x` sharper).
   - **Exact All-$M$ KMS Quadrinomial / Blaschke Theorem for the Fejér–Riesz SDP:** Universal asymptotic constant $C_M = \lim_{\varepsilon\to 0} \varepsilon^{2M} W^*(M,\varepsilon) = 2$ for ALL $M \ge 1$; closed-form $M=2$ ($r^2+\sqrt{r^4+8r^2}$) and $M=3$ ($r^3+r+\sqrt{(r^3-r)^2+4(r+r^2)^2}$); universal subleading law $b_1 = 0, 4, 2$ for $M=1, 2, \ge 3$; single 4-term KMS quadrinomial $P_{M,t}(z) = t z^{M+2} - z^{M+1} - z + t = 0$ yields both $W^*(M,\varepsilon) = 2(U_M(x)-1)$ and exact primal atoms/Blaschke weights. At $d=6, \varepsilon=1/10$, exact discrete optimum is **`20,006`** (continuous LB `20,005.9992`, **`1,499.6x` sharper than `30,000,013`** and **`3.79x` sharper than Tao's `75,902`**).
   - **Non-Normal Companion Strict Beat BELOW $W^*(M,\varepsilon)$ for ALL $M \ge 4$:** Under the identical strict operator-norm budget $\|Y_{\mathrm{mid}}\|_{\mathrm{op}} \le 2\varepsilon$, non-normal companion blocks yield $W_{\mathrm{comp}}^{\mathrm{strict}} = 2r^M + \left(\frac{M}{M-1}\right)^2 r^{M-2} + O(r^{M-3}) < 2r^M + 2r^{M-2} = W^*(M,\varepsilon)$ iff $M \ge 4$ (at $M=4, q=4$: `131,552 < 131,591.99` with $\|Y_{\mathrm{mid}}\|_{\mathrm{op}} = 0.4997 \le 0.5$; at $M=6, q=10$: **`-56,002,656` blocks strictly below $W^*$**!).
   - **Exact Integrality & All-$M$ Schur–Cohn Odd Wall:** $D^*_{\mathrm{int}}(3,\varepsilon) = D^*_{\mathrm{int}}(4,\varepsilon) = 2 + 2\lceil\varepsilon^{-2}\rceil$ for all $\varepsilon > 0$; $D^*_{\mathrm{int}}(2M+1, \varepsilon) \ge 2M+4$ for all $M \ge 1, \varepsilon < 1$ via Schur–Cohn; $r_{\max}(n=6, d=6) = 2/\sqrt{3}$ (`n=7` parity split explicitly tagged OPEN).
   - Clear scope/honesty table & one-command replay instructions (`python3 -I -B verify_fejer_riesz_isp.py` and `python3 -I -B verify_isp_companion_unlocks.py`).
2. `FEJER_RIESZ_ISP_REPORT.md` — clean public copy (scrub any `/home/` paths, internal IDs, or model names).
3. `COMPANION_AND_KMS_ANALYSIS.md` — clean public version of `SOP27_WHY_PEEL_ISP_Q_I_AND_FEJER_RIESZ.md` scrubbed completely of ALL internal IDs (`SOP-*`, `LPI-*`, `Track S*`, `EXP-*`, `CS-*`, `K-12`, `P538`, `U-1..U-5`, `N0`/`N1` is fine or plain mathematical status, zero `/home/` paths, zero internal repo-ops jargon like `kaizen`/`swarm`/`aletheia-corpus`). Keep EVERY mathematical theorem, proof, equation, falsifier, and future research direction intact!
4. `FUTURE_BACK_UNLOCKS.md` — clean concise summary of the concrete downstream formalization & open research targets (`PureQCompanionShielding`, `BauerVertexM1`, `SchurCohnOddWall`, arbitrary-$M$ KMS quadrinomial duality, non-normal SOCP bypass for $M \ge 4$, $n=7$ parity split) so future work in `Foundation-0/math0` builds directly on them.
5. `verify_fejer_riesz_isp.py` + `FEJER_RIESZ_ISP_CERT.json` — self-contained, 0 `/home/` paths, 0 bare `assert`s.
6. `verify_isp_companion_unlocks.py` + `ISP_COMPANION_UNLOCKS_CERT.json` — copied from `verify_sop27_isp_unlocks.py` & `SOP27_ISP_UNLOCKS_CERT.json`, cleaned of any `/home/` paths or internal `SOP27` filenames/strings inside output paths (so `verify_isp_companion_unlocks.py` writes/checks locally in CWD with 0 `/home/` leaks!).
7. `SHA256SUMS` — covers all files in `studies/tao-isp-fejer-riesz-companion/` (excluding `SHA256SUMS` itself), verified with `sha256sum -c SHA256SUMS`.

## 4. Verification Gates (ALL MUST PASS)
- Run 3x `-I` parity inside `studies/tao-isp-fejer-riesz-companion/`:
  - `python3 -I -B verify_fejer_riesz_isp.py`
  - `python3 -I -O -B verify_fejer_riesz_isp.py`
  - `python3 -I -B -W error verify_fejer_riesz_isp.py`
  - `python3 -I -B verify_isp_companion_unlocks.py`
  - `python3 -I -O -B verify_isp_companion_unlocks.py`
  - `python3 -I -B -W error verify_isp_companion_unlocks.py`
- Run `sha256sum -c SHA256SUMS`.
- Run `$HOME/.local/bin/aletheia audit-check --safety-scan studies/tao-isp-fejer-riesz-companion/` (must PASS, `0` leaks, `0` bare `assert`s, `0` `/home/` paths, `0` internal IDs).
- Zero `__pycache__` left behind (`PYTHONDONTWRITEBYTECODE=1`).

## 5. Commit, Push & Open PR
- Commit cleanly on `studies/tao-isp-fejer-riesz-companion` (author Ahraz Arifuddin, NO `Co-Authored-By` trailer!).
- Push branch to `origin` (`git push -u origin studies/tao-isp-fejer-riesz-companion`).
- Open PR on `Foundation-0/math0` using `gh pr create --repo Foundation-0/math0 --base main --head studies/tao-isp-fejer-riesz-companion --title "..." --body-file - <<'EOF' ... EOF` (clean `apros` PR description, zero internal IDs).
- Post a concise `apros` note on Breakthrough Tracker `Foundation-0/math0#54` linking the PR (`gh issue comment 54 --repo Foundation-0/math0 --body-file - <<'EOF'`).
- Remove `$HOME/.cache/aletheia-work/math0_tao_isp_pr` if permitted (otherwise note `WORKTREE_CLEANED=NO`).

## 6. Receipt (Write to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_tao_isp_pr_receipt.txt`, <=18 lines)
Include: `STATUS`, `PR_URL`, `TREE_URL`, `COMMIT_SHA`, `BRANCH`, `VERIFY_3X_I`, `SHA256SUMS`, `AUDIT_CHECK`, `TRACKER_COMMENT_URL`, `WORKTREE_CLEANED`.
