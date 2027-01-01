# Issue `#26` comparator wiring spec

Local specification only. Nothing in this directory is applied to
`buckmaster_thread_lpi491/repos/navier-stokes/`, and this is not a GitHub pull request.
`exterior_census_mech_a.py` re-reads the mirror and checks every line and header cited here.
Lean was not elaborated: textual header agreement is not a substitute for `lake` and the comparator.

## What the mirror contains

`lean/scripts/PrintAxioms.lean` names 27 theorems (`#print axioms`, lines 4–29).
The six `lean/comparator*.json` files name 19, with no overlap between files.
Eight PrintAxioms names are in no comparator.

| Comparator | `challenge_module` | Count |
|---|---|---:|
| `comparator.json` | `Challenge` | 3 |
| `comparator-fractional.json` | `FractionalChallenge` | 2 |
| `comparator-fractional-certificate.json` | `FractionalCertificateChallenge` | 1 |
| `comparator-fractional-cell-system.json` | `FractionalCellSystemChallenge` | 1 |
| `comparator-certificate.json` | `ExtendedCoerciveChallenge` | 9 |
| `comparator-cell-layer.json` | `CellLayerTheorems` | 3 |

`lakefile.toml` builds both `CellLayerChallenge` and `CellLayerTheorems`. The README says each `comparator*.json` pairs a statement file with `Solution.lean`.

Import closure of `ExtendedCoerciveChallenge.lean`:

`ExtendedCoerciveChallenge` → `ExtendedCertificateChallenge` → `CoerciveChallenge` → `CertificateChallenge` → `Challenge`.

The shipped `comparator-certificate.json` already names `Breakdown.certificate_orbit` and `Breakdown.extended_certificate_orbit`, which are declared in the imported files, not in `ExtendedCoerciveChallenge.lean` itself. Adding a name that already exists in that closure follows the same pattern.

`FractionalCertificateChallenge` is a separate import tree (`FractionalChallenge`). It is not visible from `ExtendedCoerciveChallenge`.

## The eight missing names

### Already declared on both sides (header text matches)

1. `Breakdown.isExtendedCertificate_withUnitWeight`
   - Challenge: `ExtendedCertificateChallenge.lean:257`
   - Solution: `Solution.lean:217`
   - `theorem isExtendedCertificate_withUnitWeight {k : ℕ} {d : ExtendedCertificateData k} (hd : IsExtendedCertificate d) : IsExtendedCertificate d.withUnitWeight`

2. `Breakdown.isExtendedCertificate_atProfile`
   - Challenge: `ExtendedCertificateChallenge.lean:261`
   - Solution: `Solution.lean:221`
   - `theorem isExtendedCertificate_atProfile {k : ℕ} {d : ExtendedCertificateData k} (hd : IsExtendedCertificate d) : IsExtendedCertificate d.atProfile`

3. `Breakdown.CoerciveWeak.IsWeakSecondDerivState.secondDeriv_symm`
   - Challenge: `ExtendedCoerciveChallenge.lean:210` (namespace `Breakdown.CoerciveWeak`; the later `section Extended` is not a namespace)
   - Solution: `Solution.lean:241`
   - `theorem IsWeakSecondDerivState.secondDeriv_symm {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {D : ℝ} (hW : IsWeakSecondDerivState W HW D) (σ : ℝ) : ∀ᵐ y, ∀ a b : Space, HW σ y a b = HW σ y b a`

4. `Breakdown.CoerciveWeak.vortGradMap_secondDerivField`
   - Challenge: `ExtendedCoerciveChallenge.lean:229`
   - Solution: `Solution.lean:246`
   - `theorem vortGradMap_secondDerivField (W : ℝ → Space → Space) (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (σ : ℝ) (y : Space) : vortGradMap (secondDerivField W σ y) = fderiv ℝ (fun x => curlVec (fderiv ℝ (W σ) x)) y`

5. `Breakdown.CoerciveWeak.pieceMultiplierDensityWeak`
   - Challenge: `ExtendedCoerciveChallenge.lean:367` (`theorem pieceMultiplierDensityWeak : PieceMultiplierDensityWeakHolds`)
   - Solution: `Solution.lean:251`
   - `ExtendedCoerciveChallenge.lean:484` is the different declaration `pieceMultiplierDensityWeak_of_nodes`.

### Declared only in `Solution.lean`

A comparator entry for these three is a false wiring until a challenge module declares the same signature. No top-level `theorem` of these names exists outside `Solution.lean`.

6. `Breakdown.certificate_breakdown_on_space` — `Solution.lean:295`
   - `theorem certificate_breakdown_on_space (h : CertificateHypothesis) : BreakdownOnSpace`
   - Proved by `breakdown_on_space_of_weak (certificate_orbit h)`.

7. `Breakdown.extended_certificate_breakdown_on_space` — `Solution.lean:298`
   - `theorem extended_certificate_breakdown_on_space (h : ExtendedCertificateHypothesis) : BreakdownOnSpace`
   - Proved by `breakdown_on_space_of_weak (extended_certificate_orbit h)`.

8. `Breakdown.fractional_certificate_breakdown` — `Solution.lean:301`
   - `theorem fractional_certificate_breakdown (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4) (h : SteadyCert.FracCertificateHypothesis α) : FractionalBreakdownOnSpace α ∧ FractionalBreakdownOnTorus α`
   - Sits in namespace `Breakdown`, after `end SteadyCert`. It is not `Breakdown.SteadyCert.fractional_certificate_breakdown`.

## `CellLayerTheorems` versus `CellLayerChallenge`

`comparator-cell-layer.json:2` sets `"challenge_module": "CellLayerTheorems"`.

| File | Lines | Role | Theorem lines |
|---|---:|---|---|
| `CellLayerTheorems.lean` | 35 | `import Breakdown.CertCell.StatementDefs`, three `sorry`s | 12, 18, 24 |
| `CellLayerChallenge.lean` | 7086 | the statement file the README names | 7048, 7069, 7075 |
| `Solution.lean` | the proofs | `spaceBreakdown_of_cell_system_condition` and its torus siblings | 338, 344, 350 |

The three headers are textually the same in all three files, including

`theorem breakdownOnSpace_of_cell_system_condition {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM) (R : CellCalculus.CellCalculusEntry D) (T : TreeEntry D R) (Y : CellLayerEntries D R T) (N : CoerciveNumbers) (B : ReductionEntries k) (h : CellSystemCondition D X R T Y N B) : BreakdownOnSpace`

and the torus and conjunction siblings. Each challenge copy ends in `sorry` (3 in `CellLayerChallenge.lean`, 3 in `CellLayerTheorems.lean`). The comparator therefore checks the 35-line file and never opens the 7,086-line statement file. That is the wiring hole. It is not, by itself, a difference of theorem text.

## Local patch

The patched files are `issue26_local_patch/`. `exterior_census_mech_a.py` checks that, overlaid on the six mirror comparators, the theorem-name set is exactly the 27 PrintAxioms names, once each, and that every file still has `"solution_module": "Solution"`.

### 1. Retarget the cell-layer comparator

`issue26_local_patch/comparator-cell-layer.json` changes one field:

```json
"challenge_module": "CellLayerChallenge"
```

`solution_module`, `theorem_names`, and `permitted_axioms` stay as in the mirror. Copy this file over `lean/comparator-cell-layer.json` only in a local tree.

### 2. List the five existing declarations, plus two stubs, on the certificate comparator

`issue26_local_patch/comparator-certificate.json` keeps `challenge_module` = `ExtendedCoerciveChallenge` and appends, in PrintAxioms order:

- `Breakdown.isExtendedCertificate_withUnitWeight`
- `Breakdown.isExtendedCertificate_atProfile`
- `Breakdown.CoerciveWeak.IsWeakSecondDerivState.secondDeriv_symm`
- `Breakdown.CoerciveWeak.vortGradMap_secondDerivField`
- `Breakdown.CoerciveWeak.pieceMultiplierDensityWeak`
- `Breakdown.certificate_breakdown_on_space`
- `Breakdown.extended_certificate_breakdown_on_space`

The first five already elaborate as part of the import closure. The last two do not, until the stubs below are inserted in a local tree.

### 3. Challenge-side stubs for the three solution-only corollaries

Insert the fragment, `sorry` included, at the stated site. Do not copy the Solution proof into the challenge file.

`issue26_local_patch/stubs/CertificateChallenge.lean`, immediately before `end Breakdown` (`CertificateChallenge.lean:222`). Line 221 is blank. `theorem certificate_orbit` is line 219 and its `sorry` is line 220. Do not insert on the blank line as if it were the closer:

```lean
theorem certificate_breakdown_on_space (h : CertificateHypothesis) : BreakdownOnSpace := by
  sorry
```

`issue26_local_patch/stubs/ExtendedCertificateChallenge.lean`, immediately before `end Breakdown` (`ExtendedCertificateChallenge.lean:269`):

```lean
theorem extended_certificate_breakdown_on_space (h : ExtendedCertificateHypothesis) : BreakdownOnSpace := by
  sorry
```

`issue26_local_patch/stubs/FractionalCertificateChallenge.lean`, after `end SteadyCert` and before `end Breakdown` (`FractionalCertificateChallenge.lean:339–341`):

```lean
theorem fractional_certificate_breakdown (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4)
    (h : SteadyCert.FracCertificateHypothesis α) :
    FractionalBreakdownOnSpace α ∧ FractionalBreakdownOnTorus α := by
  sorry
```

### 4. Point the fractional comparator at that stub

`issue26_local_patch/comparator-fractional-certificate.json` appends `Breakdown.fractional_certificate_breakdown` to the existing `Breakdown.SteadyCert.fracCertificate_profile` entry. It does not go on `comparator-certificate.json`, because `FractionalCertificateChallenge` is not imported by `ExtendedCoerciveChallenge`.

## After the local overlay

| File | Names |
|---|---:|
| `comparator.json` | 3 |
| `comparator-fractional.json` | 2 |
| `comparator-fractional-certificate.json` | 2 |
| `comparator-fractional-cell-system.json` | 1 |
| `comparator-certificate.json` | 16 |
| `comparator-cell-layer.json` | 3 |
| Total | 27 |

Covered set equals the PrintAxioms set. `comparator-cell-layer.json` reads `CellLayerChallenge`.

## Not done

- No edit under `repos/navier-stokes/`.
- No `lake build`, no comparator executable, no check that the challenge and solution types are definitionally equal after elaboration.
- The three stubs are challenge-side `sorry`s. They do not prove the corollaries.
- `#27`, `#28`, and `#29` are outside this spec.
