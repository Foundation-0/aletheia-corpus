# FINDINGS: Pulse-8 Braid & `ground0#50` Polish (2026-12-14, `$0` CPU/Lean)

## 1. `Foundation-0/ground0#50` (`VIBE-E46` Polish) — `8/8` CI GREEN
- PR: `https://github.com/Foundation-0/ground0/pull/50` | SHA: `2feaaf8ba5ef8535c24841806a141807069b83e8` (`SHA256SUMS`: `2c24e3de...`)
- Resolved all 4 items (`m1` `d=20,21` deg `13` vs `14`, `m2` `f_23(1)=128095.9475...`, `m3` Law-4 scope note on `PopperSurvivors.lean:2959-3003`, `N1` JSON-vs-Lean `rlin/llin/quads` check).
- Verified: `81/81` Lean 4.36.0 (`leanchecker --fresh RC=0`), `21/21` mutants killed, `verify_ground0.py` (`10502` checks, `0` findings), `8/8` CI PASS (`1` skipped `pages/deploy`).

## 2. Sub-Track 2A: `Foundation-0/ground0#51` (10D Lattice Kissing `arXiv:2612.18655`) — `8/8` CI GREEN
- PR: `https://github.com/Foundation-0/ground0/pull/51` | SHA: `3ad496a793737132b49dd0f050efd578a0b1ca67` (`study SHA256SUMS`: `f46d145f...`)
- Exact cert: $P_4^{(10)}(t)=(56t^4-24t^2+1)/33$, $G_6(4)=239/13750$, $25(166^2-34\cdot 166)=547800 < 551397 < 555275 \implies s\le 166$ ($2s\le 332<336$); $L_{336}\cong 2\Lambda_{10}$ det `786432=3*2^18`, Lemma 6.10 sum `648/11`.
- Frontier `d=3..24`: deg-4 Farkas wall `d>=10` (`d=3..9`: `12,24,42,72,126,240,594`); deg-6 even antipodal Farkas wall `d>=18` via `d^2-18d+8` (`P_4^{(17)}(1/2)=-1/512` vs `P_4^{(18)}(1/2)=+1/646`); $L/2L$ occupancy decays `8/17` (`d=8`) -> `24/4097` (`d=24`).
- Verified: **33** pure-`Init` Lean 4.36.0 thms (`5 []`, `5 [propext]`, `23 [propext, Quot.sound]`, `0 Classical.choice`, `leanchecker --fresh RC=0`), 0-shared-code `Fraction` verifier (`3x -I/-O/-W`), `16/16` mutants killed, `verify_ground0.py` (`10494`, `0` findings), `aletheia audit-check PASS`, `8/8` CI PASS.

## 3. Sub-Track 2B: `Foundation-0/math0#110` (qLDPC $\mathbb{Z}$-Torsion + CHALICE/ZenMargin Bridge) — `45/46` CI PASS (`3/3` study CI GREEN)
- PR: `https://github.com/Foundation-0/math0/pull/110` | SHA: `1b7516b2cd41b99445b2cca522c1d9c68e101cf2` (`study SHA256SUMS`: `d8c94281...`)
- qLDPC $\mathbb{Z}$-SNF (`33` catalog + `3` $D_{12}$ + `165` nulls, `100%` 0-shared-code $\mathbb{F}_p$/$\mathbb{Z}/p^e\mathbb{Z}$/`8` $\mathbb{Q}$-RREF oracle match):
  - Raw `H1` (`kd^2/n>12` vs `<=12`, $\Delta k$ `10.0` vs `60/17`): `p_MW_Holm=70352/194467185 (3.62e-4)`; `H2` odd torsion `p_MW_Holm=1`; `H3` w6 vs `k>0` `p_MW_Holm=1385/3506646 (3.95e-4)`.
  - **Deconfounded FALSIFICATION:** `H4`/`H5` w6 frontier vs `k>=8` nulls (`6.2857` vs `5.1333`; `58/105` vs `37/60`): `p_MW_Holm=1` (`k_Q>8` rare: `0/17` cat, `1/60` nulls); `H6` w8 (`45/45` nulls have 2-tor): `p_MW_Holm=1` via Augmentation-Torsion Thm ($4\mid s_{\max}$ when $k_{\mathbb{Q}}=0$).
  - Abelian $\operatorname{Tor}(H_0)\cong\operatorname{Tor}(H_1)$ proof + non-abelian double separation (`NA_F21_42_4_asym` $d_X=3\ne 4=d_Z$, same `Tor=[2,2]`; 3 $D_{12}$ codes with $H_0\ne H_1$ yet $d_X=d_Z$).
  - `arXiv:2612.10466` PFL77 `231x210` pairing complex: `206` units, `Tor=[23,23]`, free rank `2` (`dim mod p`: `2` vs `4` at `p=23`).
- `CHALICE` (`arXiv:2612.04850`) & `ZenMargin` (`arXiv:2611.39144`) $\leftrightarrow$ $\Delta_{\mathrm{margin}}$ (`Fraction`): exact coincidence (`25=25`), bidirectional tightness (`10<11<14` vs `35<260`), asymmetric $\rho=0$ trap vs symmetrized `4`, DC invariance (`0` vs `2000`), far distractor (`0` vs `16`), $\Delta=2$ retention, $\mathbb{Q}^{100}$ flip ($\mathrm{RMS}^2=1/5\times 10^7$), Lemma 1 chain `[3,4,6,8]`, $N_{\mathrm{eff}}\le 2$.
- Verified: `3x -I/-O/-W` (`0` floats/`assert`/CRLF), `20/20` mutants killed, `9/9 SHA256SUMS OK`, `aletheia audit-check PASS`, CI `45/46` GREEN (`3/3` study CI `28s/37s/40s`, `3/3` repo CI, `3/3` CodeQL; `0` failing; `1` pending = untouched root Mathlib `lean.yml`).

## 4. Honest Law-4 Caveats
- `ground0#51` is an `N0`/`N1` formalization of `arXiv:2612.18655` + exact-$\mathbb{Q}$ `d=3..24` Farkas obstruction atlas (does not resolve open `kappa*(B^d)` for `d>=11`).
- `math0#110` attributes PFL77/`CHALICE`/`ZenMargin` as `N0`; matched-null falsification & exact combinatorial $p$-values are finite-sample results on our fixed small-group 2BGA ensembles, not asymptotic claims over arbitrary LDPC families.
