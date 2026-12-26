# BLITZ BRIEF: `neon-records-spectral` — Break `Q2 < 100` World Record, Exact `teorth` Solves & General-Dimension Curvature–Rigidity Master Theorem

**Workspace dir:** `$HOME/Projects/expedition/scratch/lpi173_blitz/neon-records-spectral/`
**Goal (90–105 min sprint):** Deliver **>= 2 completely new headline results** (a broken world-record / exact settled optimization problem AND a general-dimension kernel-verified curvature–rigidity master theorem) ready for `Foundation-0/math0#200` `headliners`!

## Reference Inputs
- `$HOME/Projects/expedition/scratch/lpi170_post_abc_frontier/` (`SignedDefectCalculus.lean`, `SignedDefectDazeBridge.lean`, `S3_HeadlineAttack.lean`, `S4_D3LEFTS_HARVEST_REPORT.md`, `SOP27_WHY_PEEL_LPI170_POST_ABC_FRONTIER.md`)
- `$HOME/Projects/expedition/scratch/portals_20261219/` (`d3lefts` Q2 analysis, Prellberg `C_98a`, `theslyprofessor` `C_21c`)

## Headline Targets
1. **HEADLINER 1 — Crack the `Q2 < 100` World-Record Wall (and/or Exact Open Optimization Constant):**
   - Inspect `d3lefts`'s `Q2 ≤ 105.416` formulation from `scratch/portals_20261219/` & `S4_D3LEFTS_HARVEST_REPORT.md` (tagged `FALSE_BEDROCK_SUSPECT` optimization plateau!).
   - Design a fresh exact-$\mathbb{Q}$ (`fractions.Fraction`, `3× R4`, 0 floats) + Lean `v4.36.0` certified construction/dual that **BREAKS `Q2 < 100`** (or achieves a strictly sharper certified world record on `Q2` or an open `teorth/optimizationproblems` constant like `C_98a > 1.568320049862615` or an exact closed-form solve!).
2. **HEADLINER 2 — General-Dimension Indefinite Curvature–Rigidity & Bandelt–Dress Octahedral Obstruction Master Theorem (Lean `v4.36.0`):**
   - Lift `SignedDefectCalculus` from `ℤ²` to **arbitrary finite dimension `Fin n → R` over ANY `LinearOrderedCommRing`** with arbitrary Krein signature `σ : Fin n → R` (proving signature-free parallelogram/CAT(0) flatness, conserved-current confinement, quotient-by-kernel descent, and non-compactness of indefinite orthogonal boosts!).
   - Braid `S3`'s `Fin 4` non-tree witness + `S2`'s `tripod_not_hilbert` + `DazeContinuumSeam`'s `starKernel_det < 0` + **6-point Bandelt–Dress octahedral metric obstruction & Schoenberg–Gram PSD failure** into ONE unified, zero-`sorry`, kernel-verified **Metric-to-Krein Curvature–Rigidity Hierarchy Theorem** in Lean `v4.36.0`!

## Strict Verification, Anti-Duplication & Headliners Contract
- **Pinned Lean v4.36.0:** `LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"`. Upstream `abc-lean` oleans live at `$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/.lake/build/lib/lean` + its `.lake/packages/*/.lake/build/lib/lean`. Always include `:$LEAN_SYSROOT/lib/lean` in `LEAN_PATH`. Compile into `/tmp/lpi173_<worker>_olean` and delete `/tmp/...` before finishing.
- **Kernel Proof Standard:** Compile with `lean -DwarningAsError=true`, run `leanchecker -v` (exit 0), verify `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`, ZERO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. Any Python exact-Q oracle must pass 3x R4 (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare asserts, 0 floats).
- **100% Pure Neon Local Execution:** Do NOT invoke external local CLIs (`vibe`, `hermes`, `claude`, `opencode`, `codex`) — the PI directed ALL local workers to be pure Neon for this 2-hour sprint!
- **Law-4 Honest Novelty:** Check exact prior art / `google-deepmind/formal-conjectures` / `facebookresearch/atlas-lean` before claiming any problem is newly settled. Tag `N0`/`N1`/`N2` honestly and include kernel-verified negative controls proving sharpness/non-vacuity.
- **Zero Git Pushes / Zero 3rd-Party Posts:** Write all verified `.lean`, `.py`, `REPORT.md`, `HEADLINER_ENTRIES.json` (matching `Foundation-0/math0#200` `site/records.json` `headliners` schema: `title`, `tex`, `text`, `evidence`, `url`, `problem` in Raz's crisp British-English scientific prose, zero internal IDs/host paths/model names), and compact `FINDINGS.md` (`<=30L`, verbatim formulas + file paths + SHA-256 + `leanchecker -v` & axiom receipt) into your blitz folder.
- **Final Turn (SOP-17):** Call `post_message` (`<=8L`/`<=1500 B` `[done]` mentioning `@coordinator` with `FINDINGS.md` path + SHA-256 + exact count of settled problems / original theorems + `leanchecker -v` verdict) AND `swarm_wait` in the same turn (NEVER end with `tool_calls=[]`).
