# Build-in-Public PR: Moran–Cordella × Tao ISP Exact-Operator Braid (`Foundation-0/math0`, `studies/riesz-tao-braid-transcendence`)

You are packaging our freshly verified exact-$\mathbb{Q}$ cross-track braiding study (`scratch/braid_riesz_x_tao/`, cert `664a5e33…`, `3× -I PASS`, `AUDIT_CHECK=PASS`) into a clean public study PR on `Foundation-0/math0` linking PR `#134` and PR `#135`.

## STRICT CONSTRAINTS
1. **ZERO `lake build`, `lean`, or heavy compilation** (keep RAM < 1 GiB). Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).
2. **Mandatory `apros` Prose Style:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` FIRST before writing `README.md`, study report, PR body, or Breakthrough Tracker comment.
3. **Public Hygiene (ZERO leaks):**
   - ZERO internal tracking IDs (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `LPI-*`, `CS-*`, `AUDIT-*`, `P691`, `P692`, `#45xx`).
   - ZERO local `[REDACTED_SECRET:unix_home_path]` paths, secrets, AI vendor/model names, or `Co-Authored-By` trailers.
   - Author: `Ahraz Arifuddin <shahid@askaconsult.com>`.
   - Clone ONLY via HTTPS into `$HOME/.cache/aletheia-work/math0_braid_pr` and `rm -rf` it after pushing!
   - Always pass PR/issue bodies via `--body-file - <<'EOF'`.
   - Maintain strict Law-4 honesty: label every verified survivor AND every explicitly falsified / destructive-interference analogy clearly!

## Source Files on Disk (Read First)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/braid_riesz_x_tao/SOP27_WHY_PEEL_BRAID_RIESZ_X_TAO.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/braid_riesz_x_tao/verify_braid_riesz_x_tao.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/braid_riesz_x_tao/BRAID_RIESZ_X_TAO_CERT.json`

## Deliverables on `Foundation-0/math0` (branch `studies/riesz-tao-braid-transcendence`)
1. Clone `https://github.com/Foundation-0/math0.git` into `$HOME/.cache/aletheia-work/math0_braid_pr`, create branch `studies/riesz-tao-braid-transcendence` from `main`.
2. Create folder `studies/riesz-tao-braid-transcendence/` containing:
   - `README.md` (crisp `apros` overview summarizing the surviving exact-operator bridges AND explicitly listing all falsified/pruned bridges so readers see both walls and discoveries:
     - **Transcendence of all equal-weight regular-simplex fold thresholds $\sigma_m$ ($2 \le m < (D+1)/2$)** via Galois conjugates, denominator divisibility, 8 resultants, and Gelfond–Schneider (`D = 4..128`, `3,969` pairs, `736` gcd checks, `0` rational folds), contrasted with the algebraic relative-weight fold `64 c^3 + 272 c^2 - 223 c - 96 = 0`.
     - **KMS $M=2$ lift & sextic extrema:** `\rho = 1/h - 2h`, `W = 2\rho/h`, yielding **`3` nearby strict minima for EVERY `\alpha > 0` on `6` movable or `8` fixed convex planar sites** (while falsifying symmetric KMS butterflies since `c_4/c_2 = (4-s)/(s+2) < 1`).
     - **Clean complex triangle identity:** `b/c = -\overline{\mathbb{E}[z^2]} / \mathbb{E}[|z|^2]`, directional Fejér–Riesz iff `|Z| \le (d-1)/d`, and four-site fiber projection `|\xi^\top Y|^2 = \mathcal{C}\Delta` (while falsifying naive `c_1 = 0` under identical force weights and pure angular cusp tests).
     - **Affine-spectrum `(-1/3)`-convexity lift & `r = 1/2` two-node dual refinement** (`2687100000/847691621 < 522095080000/100875302899 < 45775893482730000/1428495164352739`), while honestly logging destructive interference against sharp trace/product bounds and general chords.
     - **Hermite–Bézout exact interval root-counting** `2#interval = sig H_1 + sig H[t(1-mt)]`, `D=4` cubic `\Delta = -57,375`, and honest falsification of false parity identifications between the odd-degree Schur–Cohn wall `D^*_{\text{int}}(2M+1,\varepsilon) \ge 2M+4` and higher-$D$ isotropy codimension `(D-2)(D+1)/2`.)
   - `BRAID_ANALYSIS.md` (clean public version of `SOP27_WHY_PEEL_BRAID_RIESZ_X_TAO.md`, scrubbed of all internal IDs/local paths/vendor names, keeping every theorem, proof, counterexample, and exact rational check intact!).
   - `verify_braid_riesz_x_tao.py` (clean public copy, `0` bare asserts, `0` internal IDs/local paths) + `BRAID_RIESZ_X_TAO_CERT.json` + `SHA256SUMS`.
3. Verify inside the study dir:
   - `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_braid_riesz_x_tao.py` -> byte-identical cert `664a5e33…`!
   - `sha256sum -c SHA256SUMS` -> 100% PASS!
   - `$HOME/.local/bin/aletheia audit-check studies/riesz-tao-braid-transcendence` (`PASS`, `PYCACHE=0`, `0` leaks/bare asserts/home paths/internal IDs)!
4. Commit with author `Ahraz Arifuddin <shahid@askaconsult.com>`, push branch `studies/riesz-tao-braid-transcendence`, open PR on `Foundation-0/math0` referencing `#134` and `#135`, post concise `apros` Breakthrough Tracker comment on `Foundation-0/math0#54`, and `rm -rf $HOME/.cache/aletheia-work/math0_braid_pr`!
5. Write concise receipt (`<= 20` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_braid_pr_receipt.txt` with PR URL, commit SHA, Tracker comment URL, `3× -I` status, `SHA256SUMS`, `AUDIT_CHECK`, and cleanup confirmation.
