# BLITZ BRIEF: `neon-erdos-open` — Settle Completely New Open Erdős Problems via Post-abc & Expansion Machinery

**Workspace dir:** `$HOME/Projects/expedition/scratch/lpi173_blitz/neon-erdos-open/`
**Goal (90–105 min sprint):** COMPLETELY SETTLE **>= 2–3 genuinely OPEN Erdős problems** (kernel-verified in Lean `v4.36.0`) using our brand-new `duo-frontier` + `abc-lean` machinery — ready for `Foundation-0/math0` PR `#200`'s Settled Problems headliners!

## Unfair Weapons Already Verified On Disk
- `$HOME/Projects/expedition/scratch/lpi171_neon_astra_collab/duo-frontier/` (`AffineExpansion.lean`, `PolynomialExpansion.lean`, `IteratedShiftedProducts.lean`, `GenericHyperplaneJacobian.lean`, `GenericManyTermAbc.lean`, `GenericFermatCatalan.lean`)
- `$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/` (full `abc-lean` + `PowerSum` + `PolynomialMaps` + `Skolem` + `New.Vojta.Inequality.LogJacobianBound`)
- `$HOME/Projects/expedition/scratch/lpi170_post_abc_frontier/` (`InternalEngineBeyondAbc.lean`, `S1Rational.lean`, `S6RationalTighter.lean`)

## Strict Anti-Duplication
DO NOT repeat `#364`, `#367`, `#393`, `#935`, `#936`, `#977`, `#1082`, `#1088`, `#1100`, `#1095`, `#142`, `#28`, `#311`, `#151` or any problem already proved in `google-deepmind/formal-conjectures` or `facebookresearch/atlas-lean`! Check local caches/clones (`$HOME/Projects/expedition/scratch/` or `gh`/public files) to verify every candidate is genuinely OPEN!

## High-Yield Attack Vectors (Pick Best 2–4 & Fully Close Them!)
1. **Sum-Product / Shifted-Product / Polynomial-Image Erdős Problems:** Scan open Erdős statements (e.g. `#52`, `#53`, `#202`, `#468`, `#530`, `#646`, `#676`, `#783`, `#881`, `#910`, `#1051`, or nearby open additive/multiplicative expansion statements) where `AffineExpansion`, `PolynomialExpansion`, or `IteratedShiftedProducts` (`c|A|^{h-ε} ≤ max(|A^h|, |(A+t)^h|)`) closes the conjecture or settles a sharp canonical variant unconditionally!
2. **4+-Term / Powerful / Factorial / Binomial / S-Unit / Power-Sum Erdős Problems:** Scan open Erdős statements (e.g. `#365`, `#366`, `#368`, `#370`, `#397`, `#400`, `#401`, `#402`, `#686`, `#934`, `#945`, `#976`, `#978`, `#1052`, `#1053`) where classical 3-term `abc` stalled, but our direct $(m+1)$-term `GenericManyTermAbc`, `GenericFermatCatalan`, or `PowerSum`/`Skolem` engine settles them cleanly!
3. Match exact canonical problem statements (documenting exact equivalence/caveats honestly under Law 4). Include kernel-verified negative controls proving non-vacuity!

## Strict Verification, Anti-Duplication & Headliners Contract
- **Pinned Lean v4.36.0:** `LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"`. Upstream `abc-lean` oleans live at `$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/.lake/build/lib/lean` + its `.lake/packages/*/.lake/build/lib/lean`. Always include `:$LEAN_SYSROOT/lib/lean` in `LEAN_PATH`. Compile into `/tmp/lpi173_<worker>_olean` and delete `/tmp/...` before finishing.
- **Kernel Proof Standard:** Compile with `lean -DwarningAsError=true`, run `leanchecker -v` (exit 0), verify `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`, ZERO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. Any Python exact-Q oracle must pass 3x R4 (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare asserts, 0 floats).
- **100% Pure Neon Local Execution:** Do NOT invoke external local CLIs (`vibe`, `hermes`, `claude`, `opencode`, `codex`) — the PI directed ALL local workers to be pure Neon for this 2-hour sprint!
- **Law-4 Honest Novelty:** Check exact prior art / `google-deepmind/formal-conjectures` / `facebookresearch/atlas-lean` before claiming any problem is newly settled. Tag `N0`/`N1`/`N2` honestly and include kernel-verified negative controls proving sharpness/non-vacuity.
- **Zero Git Pushes / Zero 3rd-Party Posts:** Write all verified `.lean`, `.py`, `REPORT.md`, `HEADLINER_ENTRIES.json` (matching `Foundation-0/math0#200` `site/records.json` `headliners` schema: `title`, `tex`, `text`, `evidence`, `url`, `problem` in Raz's crisp British-English scientific prose, zero internal IDs/host paths/model names), and compact `FINDINGS.md` (`<=30L`, verbatim formulas + file paths + SHA-256 + `leanchecker -v` & axiom receipt) into your blitz folder.
- **Final Turn (SOP-17):** Call `post_message` (`<=8L`/`<=1500 B` `[done]` mentioning `@coordinator` with `FINDINGS.md` path + SHA-256 + exact count of settled problems / original theorems + `leanchecker -v` verdict) AND `swarm_wait` in the same turn (NEVER end with `tool_calls=[]`).
