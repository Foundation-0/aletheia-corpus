# LPI-158 (Lineage C — Exact-Q Experimental Testbed & Cross-Corpus Braiding): Line → Tree ($p$-adic/Berkovich) → Cycle (Graph DtN & Krein Inertia) Probe + `SOP-16` Historical Interposition

## Read First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/physics_continuum_bridge/REPORT_NT_TO_PHYSICS_CONTINUUM.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/physics_continuum_bridge/verify_lpi157.py`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/physics_continuum_bridge/lpi158_why_peel/INTERPOSE_LPI158.json`

## Goal
Build an **independent, zero-shared-code exact-$\mathbb{Q}$ Python experimental testbed** (`probe_lpi158_tree_cycle_krein.py`, `fractions.Fraction` only for all algebraic checks, **0 bare `assert`s**, passing ALL THREE R4 modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, all exit `0`!) to empirically test and falsify the **exact structural transitions** underlying the Number Theory $\leftrightarrow$ Continuum bridge, AND perform a concrete **`SOP-16` / cross-repo interposition** against `Foundation-0/{incentre-lattices,bayt-al-hikma,math0,continuum,fractals}`!

## Four Exact-$\mathbb{Q}$ Experiments (With Kill Gates!)
1. **Experiment 1 — Grounded Weighted Trees (Berkovich / $p$-adic Valuation Trees):**
   - Generate >= 30 rooted weighted trees (binary, ternary, irregular branching, sizes $n=4..12$, positive rational edge resistances $\delta_e > 0$).
   - Verify in exact $\mathbb{Q}$:
     a. Grounded Green's matrix $G^{\mathrm{Green}} = (L_{V\setminus\{o\}})^{-1}$ equals **EXACTLY** the LCA depth matrix $K^{\mathrm{LCA}}(u,v) = d_T(o, \mathrm{lca}(u,v))$!
     b. For >= 100 arbitrary nonempty tap subsets $T \subseteq V \setminus \{o\}$, the Schur-eliminated DtN conductance $\Lambda_T = K_{TT} - K_{TI}K_{II}^{-1}K_{IT}$ equals **EXACTLY** $(K^{\mathrm{LCA}}_{TT})^{-1}$!
     c. Compute the **exact scale-decimation RG loss** $E_{\mathrm{fine}} - E_{\mathrm{coarse}} = u^\top K u - v_T^\top \Lambda_T v_T$ and verify it equals the exact Schur residual norm $(u_I - u_I^*)^\top K_{II} (u_I - u_I^*) \ge 0$ (equality iff harmonic extension $u_I = -K_{II}^{-1}K_{IT}v_T$)!
2. **Experiment 2 — Graphs WITH Cycles & The Tree-vs-Cycle Rayleigh Excess Wall:**
   - Test cycles $C_3, C_4, C_5, C_6$, complete graph $K_4$, $2 \times 3$ ladder, wheel $W_4$, and Petersen graph (rational conductances).
   - Verify in exact $\mathbb{Q}$:
     a. Schur-eliminated DtN $\Lambda_T$ STILL equals **EXACTLY** $(G^{\mathrm{Green}}_{TT})^{-1}$ on EVERY cyclic graph!
     b. Contrast **effective resistance** $R_{\mathrm{eff}}(u,v) = G_{uu} + G_{vv} - 2G_{uv}$ against **shortest-path graph distance** $d_{\mathrm{path}}(u,v)$: verify the exact **Rayleigh Cycle-Excess Matrix** $\Delta_{\mathrm{cyc}} = d_{\mathrm{path}} - R_{\mathrm{eff}}$ is identically $0$ **IF AND ONLY IF** the graph is a tree, and strictly nonzero on every cycle!
     c. Compute the exact **Sylvester inertia** $(n_+, n_0, n_-)$ (using exact rational LDL$^\top$ / Sturm / minor signs!) of:
        - Centered Green's Gram $G^{\mathrm{Green}}$ (MUST be $(m, 0, 0)$ — strictly PSD on ALL graphs!),
        - Ungrounded CAT(0) cone comparison Gram on the 3-leaf tripod AND on $C_4, K_4$,
        - Shortest-path Gromov kernel $\frac{1}{2}(d_{\mathrm{path}}(o,u)+d_{\mathrm{path}}(o,v)-d_{\mathrm{path}}(u,v))$ on cycles ($C_4, C_5, C_6, K_4$): find the **exact minimal cycle / graph where shortest-path Gromov kernel acquires negative Sylvester inertia $n_- \ge 1$**!
3. **Experiment 3 — Multi-Prime Orthogonal Sum vs Additive Coupling ($a + b = c$):**
   - Model independent multi-prime digit filtrations ($p \in \{2,3,5\}$, orthogonal block sum $G = \bigoplus_p G_p$) vs adding an exact rank-1 linear/additive coupling constraint between distinct prime towers (modeling the additive bridge $a+b=c$ via a rank-1 coupling / bridge resistor of conductance $g_{\mathrm{add}}$ between prime chains!).
   - Verify in exact $\mathbb{Q}$ how adding the cross-prime bridge creates a **cycle** (strictly lowering effective resistance by Rayleigh monotonicity and changing the boundary DtN matrix $\Lambda_T$ by an exact **Sherman–Morrison rank-1 update**!), quantifying the exact **cross-prime mutual-information / off-diagonal Schur coupling**!
4. **Experiment 4 — `SOP-16` Historical & Cross-Repo Interposition:**
   - Check `INTERPOSE_LPI158.json` plus local repos `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/{incentre-lattices,bayt-al-hikma}` (if present; check paths via `ls [REDACTED_SECRET:unix_home_path]/Projects/expedition/repos [REDACTED_SECRET:unix_home_path]/Projects`) for any exact bare-operator matches (e.g., Apollonian/incentre barycentric Laplacians, classical continued-fraction / Al-Kashi / Ibn al-Haytham discrete harmonic/isoperimetric identities, or `math0` Strassen/delsarte/Brownian files). Report ONLY exact bare-operator matches (`Law 5`); if none exist in a repo, state `0 exact matches` honestly!

## Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/physics_continuum_bridge/lpi158_why_peel/probe_lpi158_tree_cycle_krein.py` (R4 3× exit 0, 0 bare asserts).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/physics_continuum_bridge/lpi158_why_peel/RESULTS_LPI158_PROBE.json` (exact JSON receipts + inertia tables + Sherman–Morrison verification).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/physics_continuum_bridge/lpi158_why_peel/SUMMARY_MISTRAL_PROBE.md` (**strictly `<=30 lines`**: exact pass counts for Exps 1–3, exact minimal graph where shortest-path Gromov breaks PSD with its inertia $(n_+, n_0, n_-)$, exact Sherman–Morrison cross-prime coupling formula, `SOP-16` exact hits/kills, and 3× R4 receipt!).
