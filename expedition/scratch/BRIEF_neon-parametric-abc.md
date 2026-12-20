# BLITZ BRIEF: `neon-parametric-abc` — Universal Parametric Rational `abc` (`1437/128` & Below!) + Effective Multi-Term Diophantine Settlement

**Workspace dir:** `$HOME/Projects/expedition/scratch/lpi173_blitz/neon-parametric-abc/`
**Goal (90–105 min sprint):** Prove **2–3 completely new, groundbreaking ORIGINAL THEOREMS & SETTLED DIOPHANTINE FAMILIES** in Lean `v4.36.0`!

## Reference Inputs
- `$HOME/Projects/expedition/scratch/lpi170_post_abc_frontier/` (`S1Rational.lean`, `S6RationalTighter.lean`, `InternalEngineBeyondAbc.lean`, `S6_BRAID_AND_T2_REPORT.md`)
- `$HOME/Projects/expedition/scratch/lpi171_neon_astra_collab/duo-frontier/` (`GenericFermatCatalan.lean`, `GenericManyTermAbc.lean`)
- `$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/`

## Headline Targets
1. **THEOREM 1 — Universal Arbitrary-Step Rational `abc` Theorem (`∀ k, slope(k) → 1437/128`) AND Attempt to Break Below `1437/128 = 11.2265625`:**
   - Unify `S1Rational` (`91/8` at `k=16`) and `S6RationalTighter` (`181/16` at `k=32`) into a **SINGLE PARAMETRIC LEAN 4 THEOREM** for arbitrary step `k ≥ 16` achieving asymptotic slope `1437/128 + ε` for every `ε > 0`!
   - **AND** apply SOP-27 T2 basis swap directly to the Witt jet-order / range constants (`r = 512(l+3)` / `2874/512`) inside `abc-lean`: test whether tightening the Witt-range polynomial / binomial / height accounting breaks the `1437/128` barrier itself (e.g. `< 11` or `< 10`) — if yes, formalize it unconditionally in Lean `v4.36.0`!
2. **THEOREM 2 — Effective Baker-Free Superelliptic & Multi-Term Fermat–Catalan / Pillai–Tijdeman Settlement:**
   - Using `GenericFermatCatalan.lean` + `InternalEngineBeyondAbc.lean` (`O(q log(q+1))` short-tangent exponent!), prove **effective explicit height bounds & finiteness** for:
     - **ALL 5-term and general $(m+1)$-term primitive Fermat–Catalan hypersurfaces** $\sum_{i=0}^m x_i^{p_i} = 0$ with $\sum 1/p_i < 1$ outside `HasRelationOfSize E` (explicitly settling benchmark surfaces like $x^5+y^6+z^7+w^8=u^9$ and generalized Beal/Pillai equations!), AND/OR
     - **Effective superelliptic equation $y^m = P(x)$ ($m \ge 3$, squarefree $\deg P \ge 3$)** or **generalized Catalan/Pillai $a x^p - b y^q = c$** directly from the internal engine with zero `sorry`!

## Strict Verification, Anti-Duplication & Headliners Contract
- **Pinned Lean v4.36.0:** `LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"`. Upstream `abc-lean` oleans live at `$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/.lake/build/lib/lean` + its `.lake/packages/*/.lake/build/lib/lean`. Always include `:$LEAN_SYSROOT/lib/lean` in `LEAN_PATH`. Compile into `/tmp/lpi173_<worker>_olean` and delete `/tmp/...` before finishing.
- **Kernel Proof Standard:** Compile with `lean -DwarningAsError=true`, run `leanchecker -v` (exit 0), verify `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`, ZERO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. Any Python exact-Q oracle must pass 3x R4 (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare asserts, 0 floats).
- **100% Pure Neon Local Execution:** Do NOT invoke external local CLIs (`vibe`, `hermes`, `claude`, `opencode`, `codex`) — the PI directed ALL local workers to be pure Neon for this 2-hour sprint!
- **Law-4 Honest Novelty:** Check exact prior art / `google-deepmind/formal-conjectures` / `facebookresearch/atlas-lean` before claiming any problem is newly settled. Tag `N0`/`N1`/`N2` honestly and include kernel-verified negative controls proving sharpness/non-vacuity.
- **Zero Git Pushes / Zero 3rd-Party Posts:** Write all verified `.lean`, `.py`, `REPORT.md`, `HEADLINER_ENTRIES.json` (matching `Foundation-0/math0#200` `site/records.json` `headliners` schema: `title`, `tex`, `text`, `evidence`, `url`, `problem` in Raz's crisp British-English scientific prose, zero internal IDs/host paths/model names), and compact `FINDINGS.md` (`<=30L`, verbatim formulas + file paths + SHA-256 + `leanchecker -v` & axiom receipt) into your blitz folder.
- **Final Turn (SOP-17):** Call `post_message` (`<=8L`/`<=1500 B` `[done]` mentioning `@coordinator` with `FINDINGS.md` path + SHA-256 + exact count of settled problems / original theorems + `leanchecker -v` verdict) AND `swarm_wait` in the same turn (NEVER end with `tool_calls=[]`).
