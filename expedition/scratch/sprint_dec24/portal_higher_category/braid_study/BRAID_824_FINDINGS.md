# Frontier Braid Findings: Portal 824 (`higher-category-formalization`) x `LPI-376` x `[REDACTED_SECRET:private_org_ref]`

**Verifier:** `verify_directed_replay_braid.py` (CPU-only pure stdlib, `0` GPU/`lake build`, **strict clean-room: `0` code copied from unlicensed `rzk-lean-core`/`higher-topos-theory`**, **`0` Python floats**, `0` bare asserts, `3x R4` stdout `23d68e17ffe1`, payload `ad6410772fc7`).

## 1. Bare Mathematical Structure Extracted (`Stage A -> B`)
- **Directed Zero-Search Replay (`RzkCore/AdaptReplay.lean` — math idea only):** Structural coercion trees (`same | cast | forget | restrict(TopeCert) | pi(contra arg, cov res) | shape(TopeCert) | sigma`) transport terms without proof search by separating contravariant input guards (`C => A`) from covariant codomain enclosures (`B => D`).
- **MIT/Apache-2.0 `lean-formalizations`:** `EilenbergZilberMinimalModels.lean` (Cisinski Thm 5.1.7 double-Zorn retraction + `mem_iff_boundary` cell-attachment pullback) and `LocalizedBatchInversion.lean` (`rectify` + `eq_of_equal_restrictions`: equal strict boundary restrictions + weakly invertible double attachment imply localized Hom equality without homotopy-class search).
- **MIT `adversarial-review.md` Two-Axis Card:** Independently judges **`Local correctness`** (theorem follows under stated assumptions) vs **`Source applicability`** (caller's inputs actually satisfy those hypotheses + explicit first unresolved premise).

## 2. Exact-$\mathbb{Q}$ $O(L)$ Compositional Replay Results (`verify_directed_replay_braid.py`)
- **Pipeline 1 (Cross-Silicon Neural Stack — `H_64 -> TFP6 -> ANE Q15.16 Peel2 -> GMN Cone`):**
  - `P1A`: All `4` stages + `4` directed seam `GuardCert`s pass in **`13` ops** (`Local=True, Source=True`).
  - `P1B`: Unpeeled `Dory L6` (`38448.5 > 32767`) rejected (`Local=False`, `ObligationFailed`).
  - `P1C`: `INT4` (`eta=917/5000 > 1/10`) demonstrates two-axis split (**`Local=True, Source=False`**, `SeamGuardViolated` at seam 2).
  - `P1D` ($O(L)$ scaling): `L in {4, 16, 64, 256}` contractive `GMN` layers replay in exact **`3L+1 = {13, 49, 193, 769}`** ops (zero search).
- **Pipeline 2 (`[REDACTED_SECRET:private_org_ref]`):** `P2A` certifies `AdelicSlope.lean` `truncatedIndex <= 8` (`w=3/2`, `7` ops); `P2B` certifies Steklov discrete->continuum nesting (`N=200` `[2026/10000, 2027/10000]` into `N=100` `[2026/10000, 2028/10000]`) via contravariant `PiAdapt`; `P2C` certifies `BatchLocalizedEq` (`eps_loc=1/10000, anchor_drift=0`).
- **10/10 Adversarial Forgery & HTT-Class Suite (`100%` rejected):** Catches all `5` Lurie HTT gap classes (`ATK1` finiteness `1.1.5.9`, `ATK2` carrier closure `1.2.5.4`, `ATK3` unpinned homotopy `2.1.2.11`, `ATK4` variance flip `2.4.7.10`, `ATK5` missing preservation `3.1.3.5`) + `5` replay forgeries (`ATK6` two-axis drift, `ATK7` tightened interval, `ATK8` dead-branch claim, `ATK9` zero weight, `ATK10` broken chain).
- **Honest Obstructions (`Law-4`):** (`O-A`) Decoupled per-stage box transport on residual skip `y = x - (1/2)x` blows up by exact **`6,561x` (`3^8`: `6561/128` vs `1/128`)** over `k=8` layers unless affine/`DiffEdge` correlations are fused across skip seams; (`O-B`) missing minimal retraction (`retraction_valid=False`) fails closed (`PreconditionViolated`).

## 3. Top-5 Refuted Lurie HTT Items (`higher-topos-theory/docs/ledger.csv`, T1 Metadata Only)
1. **`1.1.5.9` (Hub #781):** Unrestricted chains fail for infinite chains; only **finite endpoint chains** match coherent realization homs (*unstated finiteness*).
2. **`1.2.5.4` (Hub #3443):** Ordinary subspace of units need not be compactly generated; needs CGWH refinement (*carrier closure failure*).
3. **`2.1.2.11` (Hub #722):** Fiberwise homotopy can move the section; needs **fixed-section equation** throughout interval (*unpinned deformation*).
4. **`2.4.7.10` (Hub #1869):** Bifibration lands in **`D x C`**, NOT printed `C x D` (variance flip), AND greedy simplex attachment fails for `n>=2` (*orientation + proof-order gap*).
5. **`3.1.3.5` (Hub #2209):** Fiberwise isomorphism need not preserve **Cartesian edges** (unless Kan base / right fibration) (*omitted morphism-preservation tag*).
