# Ship Receipt: 2D Frustrated Heisenberg LTI Exact-Rational World Records (`Foundation-0/physics0#40`)

- **Live PR:** https://github.com/Foundation-0/physics0/pull/40
- **Commit SHA:** `3601dc8`
- **Branch:** `feat/heisenberg-2d-frustrated-lti-bounds`
- **Directory:** `studies/heisenberg-2d-frustrated-lti-bounds/`
- **Headline Results (`N2` Improvements over Every Located Exact TL Bound as of 30 Dec 2026, $S=\sigma/2, J_1=1$):**
  - Square $J_2 = 1/4$: $e_0 \ge -184563/312500 = -0.5906016$ (improves `-0.638375` Zenodo `25774407` Remark 2 & `-0.6117029` interpolation; UB `-0.5187188`)
  - Square $J_2 = 1/2$: $e_0 \ge -159417/312500 = -0.5101344$ (improves `-0.5563` exact TL & `-0.510813` FP 10×10 SDP Wang et al. 2026; UB `-0.4690973`)
  - Square $J_2 = 11/20$: $e_0 \ge -1009067/2000000 = -0.5045335$ (improves `-0.5508` Remark 2 & `-0.504854` FP 10×10 SDP; UB `-0.4603138`)
  - Square $J_2 = 3/5$: $e_0 \ge -2521953/5000000 = -0.5043906$ (improves `-0.5453` exact TL & `-0.505984` FP 10×10 SDP; UB `-0.4520883`)
  - Square $J_2 = 1$: $e_0 \ge -7698361/10000000 = -0.7698361$ (improves `-0.7962` exact TL; UB `-0.5014150`)
  - Plus 5 honest `N0` controls (Square $J_2=0$, Kagome, Triangular, 1D Chain $J_2=0$, Majumdar–Ghosh $J_2=1/2$) & 6 exact-rational upper bounds (`20` certificates total).
- **Double-Family Audit Hardening (`F1`–`F7` ALL Applied):**
  - `verify_heisenberg_lti.py` SHA-256 `156f2262fc9e03a74889b32f94e46495925d35c90b347d4e9935d8b1fb6b21b4` (`F1` signed 64-bit `SLOT` overflow guard, `F2` duplicate JSON key rejection, `F3` strict schema/couplings, `F4` strict `is_int` rejecting `bool`, `F5` `lx > 0 and ly > 0`, `F7` spin-sector doc fix).
  - Portable zero-shared-code `independent_heisenberg_recheck.py` SHA-256 `c2d0613166979a06490994c83e8447f0521e1fb8c3dc1970ec4ee9a7323f5050` (`PASS 14 lower, 6 upper`, `3× R4` byte-identical `f712002c...`).
  - `mutate_heisenberg_lti.py`: `242/242` mutations killed, `0` survivors.
  - `check_boundaries_v2.py`: `PASS all boundary conditions` (`5` required + `25` extra rejections + positive control).
  - `torus_check.txt`: `14/14` PASS (`fddbe14c...`).
- **Fresh-Clone & `apros 0/0` Gate:** `SHA256SUMS` `100% OK`, `apros 0/0` PASS on `README.md`, `REPORT.md`, `PRIOR_ART.md`, and live PR #40 body (`0` failures / `0` warnings), `0` leaks, staging directories deleted cleanly.
