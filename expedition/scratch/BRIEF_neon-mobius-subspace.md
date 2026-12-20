# BLITZ BRIEF: `neon-mobius-subspace` — Crack Full `PGL₂` Möbius Expansion, Stratified Subspace Descent & `h(h-1)/2` Sharpening

**Workspace dir:** `$HOME/Projects/expedition/scratch/lpi173_blitz/neon-mobius-subspace/`
**Goal (90–105 min sprint):** Prove **2–3 completely new, groundbreaking ORIGINAL THEOREMS** in Lean `v4.36.0` by smashing the 3 `FALSE_BEDROCK_SUSPECT` frontiers exposed in `$HOME/Projects/expedition/scratch/lpi171_neon_astra_collab/duo-frontier/SOP27_WHY_PEEL_DUO_FRONTIER.md`!

## Reference Inputs
- `$HOME/Projects/expedition/scratch/lpi171_neon_astra_collab/duo-frontier/` (`FINDINGS.md`, `SOP27_WHY_PEEL_DUO_FRONTIER.md`, `PolynomialExpansion.lean`, `IteratedShiftedProducts.lean`, `GenericManyTermAbc.lean`, `FrontierNegativeControls.lean`)

## Three Headline Targets
1. **THEOREM 1 — Full `PGL₂(F)` Möbius Expansion (Crack Case 4!):**
   - `duo-frontier` closed Cases 1–3 & elementary Case 4, leaving general Case 4 (`c ≠ 0, d ≠ 0, ad-bc ≠ 0`) open only because raw-coordinate discrepancy `Δ_N → 0` wasn't `PGL₂`-invariant!
   - Apply **T2 4-point cross-ratio rigidity** (`CR(z₀,z₁,z₂,z₃)` is `PGL₂`-invariant, OR exact rational-map / 3-anchor resultant separation) to prove **FULL `PGL₂(F)` expansion** (`c|A|^{2-ε} ≤ max(|A·A|, |{(az+b)/(cz+d)}|)`) for EVERY non-monomial Möbius transformation — completely closing the classification!
2. **THEOREM 2 — Stratified Subspace-Theorem Descent for Exceptional `HasRelationOfSize E`:**
   - Formalize recursive stratification on `GenericManyTermAbc`: whenever `HasRelationOfSize E (independentRatios x)` holds, prove an explicit decomposition into finitely many proper algebraic subvarieties (automatically isolating Browkin–Brzeziński's `V² - 4U = 0` stratum!) plus the simultaneous `1+ε` height bound on the complement — AND/OR prove explicit finiteness of primitive solutions outside the stratified exceptional locus!
3. **THEOREM 3 — Sharp `h(h-1)/(2(n+1))` Iterated Shifted-Product Exponent:**
   - Replace the uniform budget in `IteratedShiftedProducts.lean` with the SOP-27 T2 per-step schedule `N_j = q^j`, strictly improving the explicit large-set exponent from `h - (h-1)²/(n+1)` to **`h - h(h-1)/(2(n+1))`** for every `h ≥ 3`, PLUS test lifting `AffineExpansion` to arbitrary-degree rational functions `P(y)/Q(y)`!

## Strict Verification, Anti-Duplication & Headliners Contract
- **Pinned Lean v4.36.0:** `LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"`. Upstream `abc-lean` oleans live at `$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/.lake/build/lib/lean` + its `.lake/packages/*/.lake/build/lib/lean`. Always include `:$LEAN_SYSROOT/lib/lean` in `LEAN_PATH`. Compile into `/tmp/lpi173_<worker>_olean` and delete `/tmp/...` before finishing.
- **Kernel Proof Standard:** Compile with `lean -DwarningAsError=true`, run `leanchecker -v` (exit 0), verify `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`, ZERO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. Any Python exact-Q oracle must pass 3x R4 (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare asserts, 0 floats).
- **100% Pure Neon Local Execution:** Do NOT invoke external local CLIs (`vibe`, `hermes`, `claude`, `opencode`, `codex`) — the PI directed ALL local workers to be pure Neon for this 2-hour sprint!
- **Law-4 Honest Novelty:** Check exact prior art / `google-deepmind/formal-conjectures` / `facebookresearch/atlas-lean` before claiming any problem is newly settled. Tag `N0`/`N1`/`N2` honestly and include kernel-verified negative controls proving sharpness/non-vacuity.
- **Zero Git Pushes / Zero 3rd-Party Posts:** Write all verified `.lean`, `.py`, `REPORT.md`, `HEADLINER_ENTRIES.json` (matching `Foundation-0/math0#200` `site/records.json` `headliners` schema: `title`, `tex`, `text`, `evidence`, `url`, `problem` in Raz's crisp British-English scientific prose, zero internal IDs/host paths/model names), and compact `FINDINGS.md` (`<=30L`, verbatim formulas + file paths + SHA-256 + `leanchecker -v` & axiom receipt) into your blitz folder.
- **Final Turn (SOP-17):** Call `post_message` (`<=8L`/`<=1500 B` `[done]` mentioning `@coordinator` with `FINDINGS.md` path + SHA-256 + exact count of settled problems / original theorems + `leanchecker -v` verdict) AND `swarm_wait` in the same turn (NEVER end with `tool_calls=[]`).
