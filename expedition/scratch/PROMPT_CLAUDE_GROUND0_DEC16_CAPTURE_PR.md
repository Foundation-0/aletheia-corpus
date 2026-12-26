ALETHEIA-SCOPE: systems

# Zero-Gap Theorem Capture PR to `Foundation-0/ground0` (Dec 15–16 Verified Breakthrough Wave)

Your mission is to ensure **ZERO verified breakthroughs slip through the gaps** by capturing our complete Dec 15–16 verified mathematics wave cleanly into **`Foundation-0/ground0`** via a build-in-public PR (conforming 100% to `ground0`'s existing repository schema, `theorems/` catalog, verification index, and GitHub Pages showcase if present).

## Strict Rules & Hygiene
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md` before writing ANY public prose (READMEs, theorem cards, PR body, Tracker comment).
- **PUBLIC HYGIENE (ZERO EXCEPTIONS):** **ZERO** internal IDs (`LPI-*`, `SOP-*`, `K-*`, `EXP-*`, `Track S*`, `CS-*`, `Pilot 2`, `AUDIT-*`), **ZERO** `[REDACTED_SECRET:unix_home_path]` host paths, **ZERO** AI vendor/model/API/spend mentions, **ZERO** `Co-Authored-By` trailers, **ZERO** private repo mentions (`PRIV=0`).
- **HOST GUARD:** **ZERO `lake build`s** (host RAM is tight — if adding any Pure-`Init` `.lean` source such as `FoldArithmetic.lean`, tag its compilation status honestly as `uncompiled_source` per Law 4 unless verified without `lake build`, or rely on our verified standalone Python `3× -I` exact-$\mathbb{Z}/\mathbb{Q}$ verifiers!).
- Use HTTPS clone under `$HOME/.cache/aletheia-work/ground0_dec16_wave` and `rm -rf` cleanly after pushing.

## Step 1 — Inspect `Foundation-0/ground0` & Existing Open PRs on `math0` and `ground0`
1. Clone `https://github.com/Foundation-0/ground0.git` into `$HOME/.cache/aletheia-work/ground0_dec16_wave`.
2. Inspect `ground0`'s layout, open PRs (`gh pr list -R Foundation-0/ground0 --state open`), latest commits (`git log -n 10 --oneline`), existing theorem entry schema, `README.md`, `docs/` / GitHub Pages site data files (e.g., `theorems.json` or index tables if present), and any validation scripts in `ground0`.
3. Also list open PRs on `Foundation-0/math0` (`gh pr list -R Foundation-0/math0 --state open --limit 15 --json number,title,url,headRefName`) so every `ground0` entry cross-links accurately to its canonical `Foundation-0/math0` PR/study!

## Step 2 — Collect ALL Verified Dec 15–16 Breakthroughs (Read Primary Receipts & Certs Only — Zero Guessing!)
Read the primary receipts and cert JSONs on disk (checking which ones are ALREADY finished at the moment you run so you capture the freshest verified versions, including any freshly completed Depth-2 results!):
1. **Moran–Cordella Planar Riesz & Regular $D$-Simplex Theorems (`math0#134`):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_riesz_open_strike_receipt.txt`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/riesz_autopeel_and_upgrade_receipt.txt`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sjmoran/PRIOR_ART_AND_CORDELLA_LONELYRUNNER.md` (CRITICAL Law-4 citation: explicitly cite **Kintali (1 Aug 2026)** & **Besevic v2** for Coulomb $\alpha = 1$ 3-charge triangle cusps; scope our theorem honestly to **all $\alpha > 0$** cusp count, closed-form orientation identity, incentre zero, T1 $M_2^{\mathrm{convex}}(4) \ge 3$ down to $\alpha \approx 11.354$, and T3 regular $D$-simplex $k$-face rays + 4D harmonic $\alpha = 2$ 10-companion cubic!)
2. **Tao ISP Beyond-Companion Shielding & $d = 9$ Bracket (`math0#135`):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_tao_beyond_companion_receipt.txt`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tao_autopeel_and_upgrade_receipt.txt`
   - Include: variable-link exponential shattering $(D-2)/r^M \to 2/4^M$, fixed-link $c > 2/(3M)$, $d=6$ strict norm `MIN_D=13` / strong-pair `11` (corrected Definition 14.3 `>=2`) / core `8` / closed disk `38`, odd-$d$ exact phase diagram `10/12/38/146`, $d=9$ bracket `554 <= D*(9) <= 558` at $\varepsilon=1/2$, and refutation of geometric $4^M$ growth (`576` ruled out; $W^*/4^M > 32/15$ through $M=10$).
3. **Riesz $\times$ Tao Braid: Transcendence of Simplex Folds & All-$\alpha > 0$ Convex Polygons ($N = 5, 7, 8$) (`math0#137`):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/braid_riesz_x_tao_receipt.txt`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/braid_emergence_d2_peel_receipt.txt`
   - (Also check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/allm_and_tao_asymptotic_d3_receipt.txt` if finished!)
   - Include: Gelfond–Schneider transcendence of ALL equal-weight regular-simplex interior fold thresholds $\sigma_m$ ($2 \le m < (D+1)/2$), $\beta_D$/$Q_D$ `246` interior first folds excluding denominators $\le 10{,}000$, two-class rational weight criterion, **all-$\alpha > 0$ strictly convex pentagons ($N = 5 \implies \ge 3$ minima) and $7/8$-gons ($\ge 4$ minima)** (`68` exact Krawczyk minima across `20` polygons), and exact $\alpha \to 0^+$ harmonic collapse scaling ($\lambda_{\max} \sim \alpha^2$, small eigenvalue/barrier $\alpha^5/\alpha^7$ on $N=5,6$ and $\alpha^6/\alpha^8$ on fixed $8$).
4. **All-$n$ Černý Connected-Swap Theorems (`Thm A` & `Thm B`) & Trifference Pair-LP Wall / $28/9$ Majorant:**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/aletheia_sync_1337_peel_priorart_receipt.txt`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/cerny_triff_emergence_d2_receipt.txt` (if finished!)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sync_v2_priorart_1337pr_receipt.txt` (if finished — grab the new `math0` PR URL!)
   - Include: `Thm A` exact potential $\Phi(S) = |S| - 2 + \sum(S) \implies$ reset $n(n+1)/2 - 2$ for every $n$; `Thm B` transposition graph + edge idempotent $u \mapsto w \implies$ reset $n - 2 + \mathrm{transmission}(u) \le n(n+1)/2 - 2$, equality iff path endpoint; exhaustive $n = 7$ max $26$; trifference 4th-moment sharpenings $9 \to 10/3 \to 28/9$ & $\le 3 + o(1)$ + pair-LP Delsarte uniform-slack wall $M = 1 + (3^n-1)/(2^n-1)$ (crediting `1337isnot1337/solved-conjectures` cleanly as motivating context!).
5. **Carry-Wall Prime Classification ($p=3,5,11$ vs $p=7$ Exceptions $s=4..6$) & 3D Isotropic Pyramid / Equal-Disphenoid Phase Boundary:**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/api_open_math_pilot2_receipt.txt`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pilot2_emergence_d2_receipt.txt` (if finished — grab the new `math0` PR URL!)
   - Include: Track 1A carry walls for $p = 3, 5, 11$, height-conditioned $p = 7$ exceptions $s = 4..6$ and local $m = 1$ lifts $(7, 557), (6, 1031)$; 3D isotropic pyramid $2Ht^2 + 3t = 1$ and equal-disphenoid physical phase boundary $\alpha_{\mathrm{crit}} = \max(H, 2/H - 1)$ ($H = h^2$).

## Step 3 — Package, Verify, Push & Open PR on `Foundation-0/ground0`
1. Branch `theorems/dec16-riesz-tao-cerny-trifference-wave` off `main` (or the latest default branch of `Foundation-0/ground0`).
2. Add each missing verified theorem family cleanly into `ground0`'s exact directory/catalog/index structure (including standalone exact-$\mathbb{Z}/\mathbb{Q}$ Python verifier(s) or exact certificate hashes + `SHA256SUMS`, updating `README.md` / catalog / site index JSONs if `ground0` uses them!).
3. Verify ALL new/modified Python verifiers pass `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s), `sha256sum -c SHA256SUMS`, any existing `ground0` repo tests/validators, and `$HOME/.local/bin/aletheia audit-check` across all added/edited files (`0` leaks, `0` internal IDs, `0` host paths).
4. Commit (author `Ahraz Arifuddin <shahid@askaconsult.com>`, no `Co-Authored-By`), push branch, open a clean `apros` PR on `Foundation-0/ground0` (`gh pr create --body-file - <<'EOF'`), post a concise update comment on `ground0`'s Breakthrough Tracker issue if one exists, and `rm -rf "$HOME/.cache/aletheia-work/ground0_dec16_wave"`.

## Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ground0_dec16_wave_pr_receipt.txt` (`<=30` lines) with: `PR_URL`, commit SHA, exact list of theorem families captured (with `CERT_SHA256` & `math0` cross-links), `VERIFY_3X_I=PASS`, `AUDIT_CHECK=PASS`, any remaining gaps (should be `0`!), and `CLEANUP_OK`.
