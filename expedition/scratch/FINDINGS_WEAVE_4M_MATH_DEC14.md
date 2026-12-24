# FINDINGS: `WEAVE-4M-MATH` (`LPI-65`) — 4M-Context Lean 4 & Math Unification Weave

- **Run:** `opencode/subq-savant-1.4-free#low` (`ses_d8d5fd021ffepi6Io31esnTWPB`), `rc=0`, `$0.00`, `997.58s`, `steps=1`, `tool_uses=0`.
- **Tokens & Bundle:** **`3,649,815` input (`91.25%` of 4M)**, `14,368` output (`40.7 KB`), `54,771` reasoning; `461` files (`9.29 MB` chunked, `17,416` Lean decls, `28` repos/portals; `0` secrets, `WC_PRIV=0`, `polyregular=0`, `HOLD_PRIVATE_TOS=0`).
- **Full Report:** `WEAVE_4M_MATH_LEAN_DEC14.md` (`130,121 B`, `931L`, `sha256=c23fec5ba4e312f234d60fc53a04726e4501b31834e8d259cdaaee935b5296c2`).
- **Law-3 Audit (`python3 -I -B`, exact `Fraction`/`int`, 0 shared code):**
  - Paths: `41/44` `VERIFIED_EXACT`; `3` wrong repo prefixes repaired (`ground0->math0` x2 for `strassen-spectrum-dsi`, `math0->continuum` for `schur-steklov-galois`).
  - Decls: `142/149` `VERIFIED_EXACT`; `1` fabricated (`n19_integer_gap_over_every_tree` -> `cleanRoomPrimal19_integer_gap_over_every_tree`) + `6` sibling-file misattributions (`4` `bravais_*` -> `PolytopeTknnBravaisBraid.lean`; `2` `had163_*` -> `pc-wsc`).
  - Anchors `A–F`: `6/6` prose `VERIFIED_EXACT`; `5/6` scripts pass; **Anchor B L241 script FAILS (`AssertionError`)** (`tr-S[i][j]` computes $pJ-S$ vs $pI-S$; repair: `(tr if i==j else 0)-S[i][j]`).
  - Sec 1–4 math: `16/20` `VERIFIED_EXACT`; **`4` caught & repaired**: (1) L33 FL sign `B_k=SB_{k-1}+e_kI` fails on `S=[[3,1],[1,3]]` (`[[41,14],[14,41]]!=15I`) -> `B_k=e_kI-SB_{k-1}`; (2) L42 Hankel `w1=w2=1` gives `det=+1` -> `w1=1,w2=-1` (`det=-1`); (3) L133 false "`U^3` = 8th Walsh moment" refuted on bent `(-1)^{x1 x2}` (`||f||_{U^3}^8=1 != 1/64=sum|fhat|^8`) -> `E_h sum_s |hat(Delta_h f)(s)|^4`; (4) L162 `fhP0(1,1,1)` hand check `4!=16` -> `(2,2,2,0,0,0) -> (12,12,12,0,0,0)`, `12!=16` (`C2Bridge.lean:L1312`).
- **Top Verified Cross-Repo Unlocks:**
  1. **Schur/Haynsworth <-> PC-WSC <-> Kähler-PTKrein (`UnifiedSchurCayley` × `PCWSCCompositionCert` × `SingularAssociator`):** shared cleared-ring congruence `d(ax^2+2bxy+dy^2)=(ad-b^2)x^2+(bx+dy)^2` + Banachiewicz associator.
  2. **Leech 11-Design Moment Trap (`LeechDecoupling` × `ChebyshevObstruction` × `PiDichotomyUpgrade`):** exact $S^{23}$ moments $L=1{,}118{,}208$ + Type-3 `4*24^2*2=3*48*32` isolate $1<t_{\mathrm{cov}}^2\le 3/2<2$.
  3. **Char-2 Wall (`PermanentCubic` × `VpVnpMechanismCerts` × `CircCSS` × `HoloSphereCrossSpineBridges`):** `prop_E1_squarefree_factor2`, `H_X H_Z^T=2AB`, and `p49_c5` (`±4 -> 0 mod 2`) share the exact `2=0` obstruction.
- **Top 3 `$0` Stage-1 Lean/Math Strikes:**
  1. **Unconditional Leech $\pi$-Defect (`continuum`):** discharge 11-design & rational facet-circumcentre hypotheses in `leech_conditional_spherical_pi_defect` via Cramer's rule (`UnifiedSchurCayley`); kill gate: `1 < p/q <= 3/2 < 2`, `0` sorry.
  2. **Strassen Positivstellensatz Converse on `TensorProfile` (`math0`):** braid `StrassenSpectrum` + `SumOrGap` + `CoreInit/Farkas` for finite-power catalytic converse; kill gate: `7^3=343<512=8^3`, `phi(mm222)<=7`.
  3. **Unified Char-0 vs $\mathbb{F}_2$ & Exact FL/Gowers-`U^3` Cert (`math0` × `transverse-interp`):** formalize `B_k=e_kI-SB_{k-1}`, `||f||_{U^3}^8=E_h||Delta_h f||_{U^2}^4` bent separation (`1 != 1/64`), and `per=det mod 2` wall; kill gate: `leanchecker --fresh RC=0`.
