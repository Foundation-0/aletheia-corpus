# SOP-22 Unlock Horizon Scout: What `formal-conjectures` & `atlas-lean` Statements Fall from `math0#291`'s 1,405-Module Modularity + Analytic Continuation + Reflection Core?

Read-only reconnaissance (no pushes, no PRs, no repo edits).

## Context
`Foundation-0/math0#291` (`T3_VERDICT=SOUND_GENUINE`, 5/5 CI GREEN) extracts 1,405 modules of `1337isnot1337/bsd-further` (`1446e4a`) supplying:
1. Closed modularity of every elliptic curve `E : WeierstrassCurve ℚ` with `[E.IsElliptic]` (`R/LT/Coda.lean:9-11`),
2. Entire analytic continuation AND reflection/functional equation (`OAI.NumberTheory.RankCircuits.XL.Classic.Cadence.fe`, `Energy/Analytic.lean:196-220`) — with `#print axioms = [propext, Classical.choice, Quot.sound]`,
3. Exact Euler-product / point-count equality with Mathlib `E.LSeries` at all good and bad primes (`B/BSD/AtlasEuler.lean:78-89`, `HasseWeilRat.lean:46-76`).

## Exact Read-Only Checks
1. Check `google-deepmind/formal-conjectures` (via local clone if present under `$HOME/Projects/expedition/scratch/` or via `gh api` read-only):
   - Read the FULL `HasseWeil.lean` (every theorem, exact statements, tags `research solved`/`open`, `sorry` count). Does it have a functional equation theorem, an analytic rank / order-of-vanishing theorem, or anything else beyond `exists_hasAnalyticContinuation_rat`?
   - Search `formal-conjectures` for all files mentioning `WeierstrassCurve`, `LSeries`, `IsElliptic`, `Modularity`, `Taniyama`, `Shimura`, `Fermat`, `SatoTate`, `Birch`, `Swinnerton`, `Artin`, `Hecke`, `ModularForm`. List every matching theorem name, file path, and exact Lean statement (compact).
2. Check `facebookresearch/atlas-lean` (read-only via `gh api` or local cache if present) for matching open/wanted elliptic-curve, modularity, Hasse–Weil, L-function, or FLT files/PRs.
3. Check the EXACT Lean type signature of `OAI.NumberTheory.RankCircuits.XL.Classic.Cadence.fe` and `OAI.NumberTheory.RankCircuits.LT.Coda` inside `$HOME/Projects/expedition/scratch/portals/bsd_further_1337/repo/` (READ-ONLY — NEVER write to `.lake/` or modify anything in `bsd_further_1337/repo`!).
4. Classify each discovered upstream statement against the `math0#291` 1,405-module core:
   - **`DIRECT_BRIDGE`**: provable directly from the existing 1,405-module closure (`XL.Modularity` + `Cadence.fe` + `AtlasEuler`),
   - **`NEAR_BRIDGE`**: needs a small adapter (specify exact missing lemma, e.g., exact conductor exponent vs level `N`, sign `w ∈ {-1, 1}`, or Ribet level lowering),
   - **`BLOCKED`**: requires genuinely missing theory (e.g., weak BSD rank, Sato–Tate equidistribution, higher number fields).

5. Write a concise `<=30` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_PR291_UNLOCK_SCOUT.md` (with full details in `PR291_UNLOCK_HORIZON.md` if needed).
