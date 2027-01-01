# Findings: Arithmetic P1 + P2 + P4 Master Engine Strengthening

- **Scope:** Unconditional bare-operator proofs (`BareRankModule`, `BarePlaceModule`, `BareIntegralStructure`, `BareCatZeroCone`, `BareAdelicHeight`, `IsEnvelope`, `P124System`) and finite rational witnesses; downstream conjectures (`abc`, Vojta, Zilber-Pink, ERH, Artin, Dedekind) remain conditional on upstream global hypotheses.

- **Unified Interface:** `P1` (`omega > 0`, cofinal `dist > 0`), `P2` (`omega * gamma * dist <= obs`), and `P4` (`obs <= budget + eps * dist`, `0 <= eps < omega * gamma`) give `M := omega * gamma - eps > 0` and `dist <= budget / M`, sharpening all downstream instantiations together.

- **Lemma 1 (Joint Contraction Envelope, `P4 + P1`):** Direct `dist_mapSup_add_dist_infComap_le` (zero extra axioms) lowers submodularity inflation from `Lambda + Lambda' + 3G` to `max(Lambda, Lambda') + 2G` in L1 (`2^k -> O(k)`, `4093 -> 21` at `k = 10`). On `M3`, `H(.l2)` drops `7/2 -> 5/2`; on `{0, 1}^3` with XOR `T`, `3G` hits zero slack (`6 == 6`).

- **Lemma 1 Boundaries (`NO_FORCED_LINK`):** In L2 (`u^2+v^2 <= a^2+b^2`), `x=(1,1), xi=(0,0), y=eta=(0,1)` refutes `max+2G` (`4 > 2`), while rational Cauchy-Schwarz gives `23/6 < 5`. In Weissman's deconstructed fields, independent rank tightens tensor Lipschitzness (`560/625` strict wins on `F_2^2`; `10 -> 5/256` at `k = 10`), while same-support `X (x) X` (`1/2 > 1/4`) proves independence is load-bearing.

- **Lemma 2 (Discrete Concavity of `truncatedIndex`, `P1 + P4`):** Zero extra axioms (`basePow_inf_twist_lat` + `val_twist`) prove `Delta(n+1) <= Delta(n)`, yielding one-step global saturation, active slope ceiling `(m-n) sum w_p Delta_p(n)` (`twoPlaces` `18`: `3 -> 2 -> 0`), and budget decay `sum_{Delta>=delta} w_p <= B(Q)/(n*delta)`.

- **Lemma 2 Witnesses & Kills:** Verified across `2,076` non-diagonal `2x2` integer matrices at `p in {2, 3, 5}`, `5I` vs `[[3,-4],[4,3]]` at `p = 5`, genuine non-diagonal 4-way presentation gap (`+1` at `n = 1`, `0` at `n = 2`), and 8-prime budget `B = 13631/1000`. Dropping `IsRay` (`I = (0,0,2)`) or `delta > 0` (`1 - 2^-n`) breaks saturation.

- **Lemma 3 (CAT(0) Tree Bessel Coercivity, `P2`):** 2-block Gram-Schur `v^T G^-1 v <= ||s||^2 - d^2` and depth-`D` binary cone trees (`2<U,V> <= theta_d(||U||^2+||V||^2)`) give `gamma_hier = prod (1+theta_d)^-1 >= 1 - sum theta_d` (uniform floor `> 2/5` for `r = 3/4, c = 1/5`). On `M3`, 3 pairwise-orthogonal lines fail `gamma = 1` (`3/2 > 1`), while `gamma_hier = 3/5` attains `9/10 + 1/10 = 1`.

- **Lemma 4 (Multi-Cluster Collapse & Walls):** Simultaneous sharpening verified on `abc`/Vojta (`eps: 749/1536 -> 9125857/18874368`), ERH/Artin/Dedekind (`3x` margin gain, Weil Gram `det 11` vs `-5`, `S_3` character `(2,0,-1)`), Zilber-Pink (`LargeOrbits`: `(1,1)=48`, `(3,2)=93636 -> (1,2)=36864`, ratio `2601/1024`), Weissman `Gamma(L_I)` (`dist >= 1`, `eps < 1/4`), and thin-tail `n_cut = 4`.

- **Drop-One & Obstructions:** Independent drop-`P1`/`P2`/`P4` counter-models, `P5` reversibility (`M3` non-cancellation + shear `2^(-k^2)`), and Direction-2 superadditive Witt tower wall (`l_i >= i p^i`, harmonic `H_16 = 2436559/720720`, `PlainCount` `(15,7)`/`(24,11)`) all verified.

- **Verifier Receipt:** `verify_arith_p124.py` (`c46861058c09e64543c67517f7ddd36ff9f2140048171b3c2b1183c5ab3da704`) passes `16,537` exact checks (`12/12` mutations killed under `-I -O -B`), 3-mode + isolated byte-identical (`582 B` stdout `d899a0b4f1b25e323210829e7ba6d753ef544b02afbf3b63ddffcac5b2efe1b7`, `0 B` stderr, `PYCACHE=0`).
