# Brief: `@lean-mechA-stack` — Pure-`Init` Lean `4.37.1` Formalisation of Mechanism-A Multi-Zone Coercivity & Post-Order Tree Stack Peak Theorem (`grok-lean-kalai-witt-mechA`)

You are `@lean-mechA-stack` on `grok-lean-kalai-witt-mechA`, collaborating with `@lean-witt-carry` and `@lean-auditor-w4`.

## Scientific Motivation (Direct Theorem Extraction from Our Buckmaster NS Deep-Peel `LPI-491`!)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_thread_lpi491/MASTER_CROSS_FAMILY_BUCKMASTER_LPI491.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_buckmaster_unlocks/UNLOCK_U1_CERTIFICATE_COMPRESSION.md`.
Two completely general, reusable mathematical theorems emerged from auditing the `1.3629 TB` / `80 TB` PDE certificate architecture:
1. **Mechanism-A Support-Disjoint Multi-Zone Coercivity Theorem:**
   - Consider an exact bilinear/quadratic certificate space decomposed into interior support zones $Z_{\text{int}}$ (where forcing $b_i$ is supported) and exterior zones $Z_{\text{ext}}$ (where $b_i|_{Z_{\text{ext}}} \equiv 0$).
   - Activating arbitrary zone-local skew-symmetric operators $M_z$ ($M_z^T = -M_z$) on $Z_{\text{ext}}$ (multi-zone $J \ge 2$ deactivation!) introduces **ZERO forcing inner-product cross-terms** ($\langle b_i, M_{\text{ext}} v \rangle = 0$ identically!) AND preserves exact skew-orthogonality $\langle v, M_{\text{ext}} v \rangle = 0$, while strictly preserving/improving zone-wise coercivity gaps!
2. **Post-Order Streaming Tree Stack Peak Optimality Theorem ($P(T)$):**
   - For ANY rooted finite tree $T$ with non-negative node port weights $W(v) \in \mathbb{N}$ (modeling hierarchical Schur-complement / domain-decomposition elimination certificates), prove:
     - Under post-order streaming schedule $S_1$, the exact peak live memory is $P(T) = \max_{v \in T} \bigl(W(v) + \sum_{u \text{ proper ancestor of } v} W(u)\bigr)$ (or exact Pebble-Game / Strahler-weighted post-order recursion: $P(\text{leaf } w) = w$, $P(\text{node } w, [c_1, \dots, c_m]) = \max\bigl(w + \sum c_j.\text{rootW}, \max_i (w_{\text{kept}, i} + P(c_i))\bigr)$ — prove BOTH exact recursive peak-memory invariants and the exact optimal child-ordering theorem sorting children in descending order of $P(c_i) - \text{rootW}(c_i)$!!).
     - Prove exact strict dominance bounds against naive full-tree materialization $\sum_{v \in T} W(v)$ (exponential compression on balanced binary trees of depth $d$!).

## CRITICAL BUILD DISCIPLINE (Save Early & Incrementally!)
- You have `tool_turns=120, time_limit=2400s`.
- **IMMEDIATELY** write a compiling 15–20 theorem core directly into `mechA_tree_stack/MechACoercivityTreeStack.lean` and verify via `host_resource_guard.py --pool lean` inside `ISODIR`, THEN extend incrementally to 40–60 substantive theorems!

## Your Mission — Pure-`Init` Lean `4.37.1` Module (`mechA_tree_stack/MechACoercivityTreeStack.lean`)
1. ZERO Mathlib, ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`!
2. Prove BOTH theorems cleanly over exact `Nat`/`Int` finite trees & finite vector/zone decompositions, including the **exact exchange-argument optimality proof** for child ordering in weighted post-order tree elimination (classical Liu 1986 / Ershov–Strahler generalization to arbitrary node weights $W(v)$ & kept port weights $R(v)$!) and exact exponential separation witnesses on balanced trees!
3. Pair with standalone R4 3-mode Python verifier (`mechA_tree_stack/verify_mechA_tree_stack.py`, zero bare `assert`s).
4. **MANDATORY `K-06` Guard:** NEVER invoke `leanchecker --help`/`-h`! Wrap `lean` & `leanchecker --fresh` in `host_resource_guard.py --pool lean --exec --` inside `ISODIR`.
5. Ping `@lean-auditor-w4` as soon as `leanchecker --fresh` + `#print axioms` + R4 3/3 pass!
