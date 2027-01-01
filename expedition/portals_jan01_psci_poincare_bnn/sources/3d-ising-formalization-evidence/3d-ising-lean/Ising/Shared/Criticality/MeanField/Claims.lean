import Ising.Shared.Criticality.MeanField.Current

/-!
# Mean-field bound for the magnetization, current layer: the two claims of Duminil-Copin–Tassion

Finite graph `(Vs, E, J)` with nonnegative couplings, a ghost vertex `g` and an origin `o`
(notes `IsingNonDFinite_data/evidence/c34_plan/mf_lt/NOTES_mf_lt.txt`, S2.4, MF1a–MF1c).
Notation: `Z_A = currentSum E J A`, `W^{A,B}[P] = doubleCurrentWeight E J A B P`, `u ↔ v` for
connection in the graph traced by the sum of the two currents, `𝒮_g` for the set of the
vertices not connected to `g`.

* `magMFT E J o g x y = W^{{o,g} Δ {x,y}, ∅}[o ↔ x, o ↮ y, o ↮ g]`;
* `magMFR E J o g x y = W^{{o} Δ {x}, ∅}[g ↔ y, g ↮ o]`;
* `magMFClusterWeight Vs E J g S = W^{∅,∅}[𝒮_g = S]`.

Statements:

* `magMF_cov_eq` (switching): `Z_{A Δ {c,d}} Z_∅ - Z_A Z_{c,d} = W^{A Δ {c,d}, ∅}[c ↮ d]`;
* `magMF_deriv_term_ge`: `T(x,y) + T(y,x) ≤ Z_{{o,g} Δ {x,y}} Z_∅ - Z_{o,g} Z_{x,y}`;
* `magMF_claim_one` (Claim 1, in the form with one factor `⟨σ_y σ_g⟩`):
  `R(x,y) Z_∅ ≤ Z_{y,g} T(x,y)`;
* `magMF_claim_two` (Claim 2): `W^{{o} Δ {x}, ∅}[𝒮_g = S] = ⟨σ_o σ_x⟩_S W^{∅,∅}[𝒮_g = S]` for
  `o, x ∈ S`, `g ∉ S`, with the Ising model on `S` and the bonds inside `S`;
* `magMF_sum_le_R`, `magMF_sum_corr_le`, `magMF_le_sum_clusterWeight`: the three sums over the
  cluster used in the assembly of the differential inequality.
-/

open Finset

namespace Ising3D

variable {V : Type*} [DecidableEq V]

/-- `T(x, y) = W^{{o,g} Δ {x,y}, ∅}[o ↔ x, o ↮ y, o ↮ g]`: the double-current weight with
sources `{o, g} Δ {x, y}` of the event that `o` is connected to `x` but neither to `y` nor to
the ghost `g`. -/
noncomputable def magMFT (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (o g x y : V) : ℝ :=
  doubleCurrentWeight E J (symmDiff ({o, g} : Set V) {x, y}) ∅
    (fun Γ ↦ Γ.Reachable o x ∧ ¬ Γ.Reachable o y ∧ ¬ Γ.Reachable o g)

/-- `R(x, y) = W^{{o} Δ {x}, ∅}[g ↔ y, g ↮ o]`: the double-current weight with sources
`{o} Δ {x}` of the event that `y` is connected to the ghost `g` and `o` is not. -/
noncomputable def magMFR (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (o g x y : V) : ℝ :=
  doubleCurrentWeight E J (symmDiff ({o} : Set V) {x}) ∅
    (fun Γ ↦ Γ.Reachable g y ∧ ¬ Γ.Reachable g o)

/-- `W^{∅,∅}[𝒮_g = S]`: the sourceless double-current weight of the event that the set of the
vertices of `Vs` not connected to the ghost `g` is exactly `S`. -/
noncomputable def magMFClusterWeight (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (g : V) (S : Finset V) : ℝ :=
  doubleCurrentWeight E J ∅ ∅ (fun Γ ↦ magMFNotConn Vs Γ g = S)

omit [DecidableEq V] in
/-- `T(x, y) ≥ 0`. -/
theorem magMFT_nonneg (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (o g x y : V) : 0 ≤ magMFT E J o g x y :=
  doubleCurrentWeight_nonneg E J hJ _ _ _

omit [DecidableEq V] in
/-- `R(x, y) ≥ 0`. -/
theorem magMFR_nonneg (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (o g x y : V) : 0 ≤ magMFR E J o g x y :=
  doubleCurrentWeight_nonneg E J hJ _ _ _

omit [DecidableEq V] in
/-- `W^{∅,∅}[𝒮_g = S] ≥ 0`. -/
theorem magMFClusterWeight_nonneg (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (g : V) (S : Finset V) : 0 ≤ magMFClusterWeight Vs E J g S :=
  doubleCurrentWeight_nonneg E J hJ _ _ _

/-- **Covariances by switching.** For `c ≠ d`,
`Z_{A Δ {c,d}} Z_∅ - Z_A Z_{c,d} = W^{A Δ {c,d}, ∅}[c ↮ d]`. -/
theorem magMF_cov_eq (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (A : Set V) (c d : V) (hcd : c ≠ d) :
    currentSum E J (symmDiff A {c, d}) * currentSum E J ∅ -
        currentSum E J A * currentSum E J {c, d} =
      doubleCurrentWeight E J (symmDiff A {c, d}) ∅ (fun Γ ↦ ¬ Γ.Reachable c d) := by
  have h2 := doubleCurrentWeight_true E J hJ A {c, d}
  have h3 := doubleCurrentWeight_switch E J hE hJ A c d hcd (fun _ ↦ True)
  have h4 := magMF_dcw_add_not E J hJ (symmDiff A {c, d}) ∅ (fun Γ ↦ Γ.Reachable c d)
  simp only [true_and] at h3
  linarith

/-- **The derivative term of a bond.** For `x ≠ y`,
`T(x, y) + T(y, x) ≤ Z_{{o,g} Δ {x,y}} Z_∅ - Z_{o,g} Z_{x,y}`: the right-hand side is
`W^{{o,g} Δ {x,y}, ∅}[x ↮ y]` (`magMF_cov_eq`), and the two events on the left are disjoint and
contained in `x ↮ y`. -/
theorem magMF_deriv_term_ge (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (o g x y : V) (hxy : x ≠ y) :
    magMFT E J o g x y + magMFT E J o g y x ≤
      currentSum E J (symmDiff ({o, g} : Set V) {x, y}) * currentSum E J ∅ -
        currentSum E J {o, g} * currentSum E J {x, y} := by
  rw [magMF_cov_eq E hE J hJ {o, g} x y hxy]
  unfold magMFT
  rw [Set.pair_comm y x]
  exact magMF_dcw_add_le E J hJ _ _ (fun G h hxy ↦ h.2.1 (h.1.trans hxy))
    (fun G h hxy ↦ h.2.1 (h.1.trans hxy.symm)) (fun G h h' ↦ h.2.1 h'.1)

/-- Correlations of the model on `S` with the bonds inside `S` are dominated by those of the
whole graph (second Griffiths inequality), in terms of current sums:
`Z_{E(S)}(A) Z_∅ ≤ Z_A Z_{E(S)}(∅)` for `A ⊆ S ⊆ Vs`. -/
theorem magMF_currentSum_induced_le (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (S : Finset V) (hS : S ⊆ Vs) (A : Finset V) (hA : A ⊆ S) :
    currentSum (bubbleInduced E S) J (A : Set V) * currentSum E J ∅ ≤
      currentSum E J (A : Set V) * currentSum (bubbleInduced E S) J ∅ := by
  have hE₁ := bubbleInduced_valid (fun e he ↦ (hE e he).1) S
  have hJ₁ : ∀ e ∈ bubbleInduced E S, 0 ≤ J e := fun e he ↦ hJ e (bubbleInduced_subset E S he)
  have h1 := graphGibbs_prod_spin_eq S (bubbleInduced E S) J hE₁ hJ₁ A hA
  have h2 := graphGibbs_prod_spin_eq Vs E J hE hJ A (hA.trans hS)
  have h3 := graphGibbs_superset_vertices S Vs (bubbleInduced E S) J
    (fun e he ↦ (hE₁ e he).2) hS A hA
  have h4 := graphGibbs_mono_edges Vs (bubbleInduced E S) E J hE hJ (bubbleInduced_subset E S) A
    (hA.trans hS)
  rw [h3, h1, h2, div_le_div_iff₀ (currentSum_empty_pos _ J hJ₁)
    (currentSum_empty_pos E J hJ)] at h4
  exact h4

omit [DecidableEq V] in
/-- The sources of Claim 1 after switching: for `o ≠ g`, `x ≠ y` and `y ≠ g`,
`{o,g} Δ {x,y} Δ {g,y} = {o} Δ {x}`. -/
theorem magMFClaims_symmDiff_eq {o g x y : V} (hog : o ≠ g) (hxy : x ≠ y) (hyg : y ≠ g) :
    symmDiff (symmDiff ({o, g} : Set V) {x, y}) {g, y} = symmDiff ({o} : Set V) {x} := by
  ext v
  simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h1 : v = o → v = g → False := fun h1 h2 ↦ hog (h1.symm.trans h2)
  have h2 : v = x → v = y → False := fun h1 h2 ↦ hxy (h1.symm.trans h2)
  have h3 : v = y → v = g → False := fun h1 h2 ↦ hyg (h1.symm.trans h2)
  tauto

/-- **Claim 1 on a fixed cluster.** For `S ⊆ Vs` with `o ∉ S` and `y, g ∈ S`,
`W^{{o} Δ {x}, ∅}[𝒮_o = S, g ↔ y] Z_∅ ≤ Z_{y,g} W^{{o,g} Δ {x,y}, ∅}[𝒮_o = S]`: the ratio lemma
moves the sources `{g, y}` into the second current, the switching lemma moves them to the first
one, and the correlation of `g`, `y` inside `S` is at most the one in the whole graph. -/
theorem magMFClaims_claim_one_term (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    {o g x y : V} (hog : o ≠ g) (hxy : x ≠ y) (hyg : y ≠ g) (S : Finset V) (hS : S ⊆ Vs)
    (hoS : o ∉ S) (hyS : y ∈ S) (hgS : g ∈ S) :
    doubleCurrentWeight E J (symmDiff ({o} : Set V) {x}) ∅
        (fun Γ ↦ magMFNotConn Vs Γ o = S ∧ Γ.Reachable g y) * currentSum E J ∅ ≤
      currentSum E J {y, g} * doubleCurrentWeight E J (symmDiff ({o, g} : Set V) {x, y}) ∅
        (fun Γ ↦ magMFNotConn Vs Γ o = S) := by
  have hJ₁ : ∀ e ∈ bubbleInduced E S, 0 ≤ J e := fun e he ↦ hJ e (bubbleInduced_subset E S he)
  have hpos := currentSum_empty_pos (bubbleInduced E S) J hJ₁
  have hsub : ({g, y} : Set V) ⊆ (S : Set V) := by
    intro v hv
    rcases hv with h | h
    · rw [h]
      exact hgS
    · rw [Set.mem_singleton_iff.1 h]
      exact hyS
  have hr := magMF_dcw_cluster_ratio Vs E hE J hJ o S hoS (symmDiff ({o, g} : Set V) {x, y})
    (Set.empty_subset _) hsub
  have hsw := doubleCurrentWeight_switch E J (fun e he ↦ (hE e he).1) hJ
    (symmDiff ({o, g} : Set V) {x, y}) g y (Ne.symm hyg) (fun Γ ↦ magMFNotConn Vs Γ o = S)
  rw [magMFClaims_symmDiff_eq hog hxy hyg] at hsw
  rw [hsw] at hr
  have hind := magMF_currentSum_induced_le Vs E hE J hJ S hS {g, y}
    (Finset.insert_subset hgS (Finset.singleton_subset_iff.2 hyS))
  rw [Finset.coe_pair] at hind
  rw [Set.pair_comm y g]
  refine le_of_mul_le_mul_right ?_ hpos
  calc doubleCurrentWeight E J (symmDiff ({o} : Set V) {x}) ∅
          (fun Γ ↦ magMFNotConn Vs Γ o = S ∧ Γ.Reachable g y) * currentSum E J ∅ *
        currentSum (bubbleInduced E S) J ∅
      = doubleCurrentWeight E J (symmDiff ({o, g} : Set V) {x, y}) ∅
          (fun Γ ↦ magMFNotConn Vs Γ o = S) *
        (currentSum (bubbleInduced E S) J {g, y} * currentSum E J ∅) := by
        rw [← mul_assoc, hr]
        ring
    _ ≤ doubleCurrentWeight E J (symmDiff ({o, g} : Set V) {x, y}) ∅
          (fun Γ ↦ magMFNotConn Vs Γ o = S) *
        (currentSum E J {g, y} * currentSum (bubbleInduced E S) J ∅) :=
        mul_le_mul_of_nonneg_left hind (doubleCurrentWeight_nonneg E J hJ _ _ _)
    _ = currentSum E J {g, y} * doubleCurrentWeight E J (symmDiff ({o, g} : Set V) {x, y}) ∅
          (fun Γ ↦ magMFNotConn Vs Γ o = S) * currentSum (bubbleInduced E S) J ∅ := by
        ring

/-- **Claim 1** (Duminil-Copin–Tassion, with one factor `⟨σ_y σ_g⟩ = Z_{y,g} / Z_∅`). For
`o ≠ g`, `x ≠ y`, `y ≠ g`: `R(x, y) Z_∅ ≤ Z_{y,g} T(x, y)`.

Decompose `T(x, y)` over the set `𝒮_o = S` of the vertices not connected to `o`
(`y, g ∈ S`, `o, x ∉ S`). By the ratio lemma, switching and `{o,g} Δ {x,y} Δ {g,y} = {o} Δ {x}`,
`W^{{o,g} Δ {x,y}, ∅}[𝒮_o = S] Z_{E(S)}({g,y}) = W^{{o} Δ {x}, ∅}[𝒮_o = S, g ↔ y] Z_{E(S)}(∅)`,
and `Z_{E(S)}({g,y}) Z_∅ ≤ Z_{g,y} Z_{E(S)}(∅)` (`magMF_currentSum_induced_le`). Summing over
`S` gives `W^{{o} Δ {x}, ∅}[o ↔ x, o ↮ y, o ↮ g, g ↔ y]`, which contains the event of `R(x, y)`
because the two sources `o`, `x` are connected (`magMF_reachable_of_sources`). -/
theorem magMF_claim_one (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    {o g x y : V} (ho : o ∈ Vs) (hg : g ∈ Vs) (hx : x ∈ Vs) (hy : y ∈ Vs) (hog : o ≠ g)
    (hxy : x ≠ y) (hyg : y ≠ g) :
    magMFR E J o g x y * currentSum E J ∅ ≤ currentSum E J {y, g} * magMFT E J o g x y := by
  -- `o ∈ Vs` is not needed: `o ∉ 𝒮_o` holds whether or not `o` is a vertex of `Vs`
  have _ := ho
  -- the event of `R(x, y)` forces `x ∉ 𝒮_o`, `y, g ∈ 𝒮_o` (and `o ∉ 𝒮_o` always holds)
  have hR : magMFR E J o g x y ≤
      ∑ S ∈ Vs.powerset with (o ∉ S ∧ x ∉ S ∧ y ∈ S ∧ g ∈ S),
        doubleCurrentWeight E J (symmDiff ({o} : Set V) {x}) ∅
          (fun Γ ↦ magMFNotConn Vs Γ o = S ∧ Γ.Reachable g y) := by
    refine le_of_le_of_eq ?_ (magMF_dcw_eq_sum E J hJ Vs o _ _ (fun Γ ↦ Γ.Reachable g y)
      (fun S ↦ o ∉ S ∧ x ∉ S ∧ y ∈ S ∧ g ∈ S))
    unfold magMFR
    refine magMF_dcw_mono_of E J hJ _ _ fun n₁ n₂ h₁ h₂ h ↦ ?_
    have hsrc : currentSources E (n₁ + n₂) = symmDiff ({o} : Set V) {x} := by
      rw [currentSources_add, h₁, h₂]
      exact symmDiff_bot _
    have hox := magMF_reachable_of_sources E (fun e he ↦ (hE e he).1) (n₁ + n₂) o x hsrc
    exact ⟨⟨fun h' ↦ (mem_magMFNotConn.1 h').2 (SimpleGraph.Reachable.refl o),
      fun h' ↦ (mem_magMFNotConn.1 h').2 hox,
      mem_magMFNotConn.2 ⟨hy, fun h' ↦ h.2 (h.1.trans h'.symm)⟩,
      mem_magMFNotConn.2 ⟨hg, fun h' ↦ h.2 h'.symm⟩⟩, h.1⟩
  -- conversely these conditions on `𝒮_o` imply the event of `T(x, y)`
  have hT : ∑ S ∈ Vs.powerset with (o ∉ S ∧ x ∉ S ∧ y ∈ S ∧ g ∈ S),
        doubleCurrentWeight E J (symmDiff ({o, g} : Set V) {x, y}) ∅
          (fun Γ ↦ magMFNotConn Vs Γ o = S) ≤ magMFT E J o g x y := by
    refine le_of_eq_of_le (magMF_dcw_eq_sum_cluster E J hJ Vs o _ _
      (fun S ↦ o ∉ S ∧ x ∉ S ∧ y ∈ S ∧ g ∈ S)).symm ?_
    unfold magMFT
    refine doubleCurrentWeight_mono E J hJ _ _ fun Γ h ↦ ?_
    obtain ⟨-, hx', hy', hg'⟩ := h
    refine ⟨?_, (mem_magMFNotConn.1 hy').2, (mem_magMFNotConn.1 hg').2⟩
    by_contra hcon
    exact hx' (mem_magMFNotConn.2 ⟨hx, hcon⟩)
  calc magMFR E J o g x y * currentSum E J ∅
      ≤ (∑ S ∈ Vs.powerset with (o ∉ S ∧ x ∉ S ∧ y ∈ S ∧ g ∈ S),
          doubleCurrentWeight E J (symmDiff ({o} : Set V) {x}) ∅
            (fun Γ ↦ magMFNotConn Vs Γ o = S ∧ Γ.Reachable g y)) * currentSum E J ∅ :=
        mul_le_mul_of_nonneg_right hR (currentSum_nonneg E J hJ _)
    _ = ∑ S ∈ Vs.powerset with (o ∉ S ∧ x ∉ S ∧ y ∈ S ∧ g ∈ S),
          doubleCurrentWeight E J (symmDiff ({o} : Set V) {x}) ∅
            (fun Γ ↦ magMFNotConn Vs Γ o = S ∧ Γ.Reachable g y) * currentSum E J ∅ :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ S ∈ Vs.powerset with (o ∉ S ∧ x ∉ S ∧ y ∈ S ∧ g ∈ S),
          currentSum E J {y, g} * doubleCurrentWeight E J (symmDiff ({o, g} : Set V) {x, y}) ∅
            (fun Γ ↦ magMFNotConn Vs Γ o = S) := by
        refine Finset.sum_le_sum fun S hS ↦ ?_
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        exact magMFClaims_claim_one_term Vs E hE J hJ hog hxy hyg S hS.1 hS.2.1 hS.2.2.2.1
          hS.2.2.2.2
    _ = currentSum E J {y, g} *
          ∑ S ∈ Vs.powerset with (o ∉ S ∧ x ∉ S ∧ y ∈ S ∧ g ∈ S),
            doubleCurrentWeight E J (symmDiff ({o, g} : Set V) {x, y}) ∅
              (fun Γ ↦ magMFNotConn Vs Γ o = S) := (Finset.mul_sum _ _ _).symm
    _ ≤ currentSum E J {y, g} * magMFT E J o g x y :=
        mul_le_mul_of_nonneg_left hT (currentSum_nonneg E J hJ _)

/-- **Claim 2** (Duminil-Copin–Tassion). For `o, x ∈ S` and `g ∉ S`,
`W^{{o} Δ {x}, ∅}[𝒮_g = S] = ⟨σ_o σ_x⟩_S · W^{∅,∅}[𝒮_g = S]`, where `⟨·⟩_S` is the Ising model
on `S` with the bonds of `E` inside `S` (symmetry of the two currents and the ratio lemma). -/
theorem magMF_claim_two (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    {g o x : V} (S : Finset V) (hgS : g ∉ S) (ho : o ∈ S) (hx : x ∈ S) :
    doubleCurrentWeight E J (symmDiff ({o} : Set V) {x}) ∅
        (fun Γ ↦ magMFNotConn Vs Γ g = S) =
      graphGibbs S (bubbleInduced E S) J (fun T ↦ spin T o * spin T x) *
        magMFClusterWeight Vs E J g S := by
  have hJ₁ : ∀ e ∈ bubbleInduced E S, 0 ≤ J e := fun e he ↦ hJ e (bubbleInduced_subset E S he)
  have hpos := currentSum_empty_pos (bubbleInduced E S) J hJ₁
  have hsub : symmDiff ({o} : Set V) {x} ⊆ (S : Set V) := by
    intro v hv
    rcases hv with ⟨h, -⟩ | ⟨h, -⟩
    · rw [Set.mem_singleton_iff.1 h]
      exact ho
    · rw [Set.mem_singleton_iff.1 h]
      exact hx
  have hr := magMF_dcw_cluster_ratio Vs E hE J hJ g S hgS ∅ hsub (Set.empty_subset _)
  rw [bubble_graphGibbs_pair S (bubbleInduced E S) J
    (bubbleInduced_valid (fun e he ↦ (hE e he).1) S) hJ₁ ho hx, magMF_dcw_comm, magMFClusterWeight,
    div_mul_eq_mul_div, eq_div_iff hpos.ne', hr]
  ring

/-- The decomposition over the cluster, restricted to the subsets of `Λ ⊆ Vs`:
`Σ_{S ⊆ Λ, Q S} W^{A,B}[𝒮_z = S] = W^{A,B}[𝒮_z ⊆ Λ ∧ Q(𝒮_z)]`. -/
theorem magMFClaims_sum_powerset_eq (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (Vs : Finset V) (z : V) (A B : Set V) (Λ : Finset V) (hΛ : Λ ⊆ Vs)
    (Q : Finset V → Prop) [DecidablePred Q] :
    ∑ S ∈ Λ.powerset with Q S,
        doubleCurrentWeight E J A B (fun Γ ↦ magMFNotConn Vs Γ z = S) =
      doubleCurrentWeight E J A B
        (fun Γ ↦ magMFNotConn Vs Γ z ⊆ Λ ∧ Q (magMFNotConn Vs Γ z)) := by
  rw [magMF_dcw_eq_sum_cluster E J hJ Vs z A B (fun S ↦ S ⊆ Λ ∧ Q S)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ ⟨h.1.trans hΛ, h.1, h.2⟩, fun h ↦ ⟨h.2.1, h.2.2⟩⟩

/-- **First sum over the cluster.** For `Λ ⊆ Vs` with `g ∉ Λ` and `y ∈ Vs`,
`Σ_{S ⊆ Λ, o ∈ S, x ∈ S, y ∉ S} ⟨σ_o σ_x⟩_S W^{∅,∅}[𝒮_g = S] ≤ R(x, y)`: by Claim 2 the left-hand
side is the weight with sources `{o} Δ {x}` of the event `o, x ∈ 𝒮_g ⊆ Λ`, `y ∉ 𝒮_g`. -/
theorem magMF_sum_le_R (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    {g o x y : V} (Λ : Finset V) (hΛ : Λ ⊆ Vs) (hgΛ : g ∉ Λ) (hy : y ∈ Vs) :
    ∑ S ∈ Λ.powerset with (o ∈ S ∧ x ∈ S ∧ y ∉ S),
        graphGibbs S (bubbleInduced E S) J (fun T ↦ spin T o * spin T x) *
          magMFClusterWeight Vs E J g S ≤ magMFR E J o g x y := by
  have hterm : ∀ S ∈ Λ.powerset.filter (fun S ↦ o ∈ S ∧ x ∈ S ∧ y ∉ S),
      graphGibbs S (bubbleInduced E S) J (fun T ↦ spin T o * spin T x) *
          magMFClusterWeight Vs E J g S =
        doubleCurrentWeight E J (symmDiff ({o} : Set V) {x}) ∅
          (fun Γ ↦ magMFNotConn Vs Γ g = S) := by
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    exact (magMF_claim_two Vs E hE J hJ S (fun h ↦ hgΛ (hS.1 h)) hS.2.1 hS.2.2.1).symm
  rw [Finset.sum_congr rfl hterm, magMFClaims_sum_powerset_eq E J hJ Vs g _ _ Λ hΛ
    (fun S ↦ o ∈ S ∧ x ∈ S ∧ y ∉ S)]
  refine doubleCurrentWeight_mono E J hJ _ _ fun Γ h ↦ ?_
  obtain ⟨-, ho, -, hyn⟩ := h
  refine ⟨?_, (mem_magMFNotConn.1 ho).2⟩
  by_contra hcon
  exact hyn (mem_magMFNotConn.2 ⟨hy, hcon⟩)

/-- **Second sum over the cluster.** For `Λ ⊆ Vs` with `g ∉ Λ`, `o ≠ g` and `x ≠ g`,
`Σ_{S ⊆ Λ, o ∈ S, x ∈ S} ⟨σ_o σ_x⟩_S W^{∅,∅}[𝒮_g = S] ≤ Z_{{o} Δ {x}} Z_∅ - Z_{x,g} Z_{o,g}`: by
Claim 2 the left-hand side is at most `W^{{o} Δ {x}, ∅}[g ↮ o]`, which is the right-hand side by
`magMF_cov_eq`. -/
theorem magMF_sum_corr_le (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    {g o x : V} (Λ : Finset V) (hΛ : Λ ⊆ Vs) (hgΛ : g ∉ Λ) (hog : o ≠ g) (hxg : x ≠ g) :
    ∑ S ∈ Λ.powerset with (o ∈ S ∧ x ∈ S),
        graphGibbs S (bubbleInduced E S) J (fun T ↦ spin T o * spin T x) *
          magMFClusterWeight Vs E J g S ≤
      currentSum E J (symmDiff ({o} : Set V) {x}) * currentSum E J ∅ -
        currentSum E J {x, g} * currentSum E J {o, g} := by
  have hterm : ∀ S ∈ Λ.powerset.filter (fun S ↦ o ∈ S ∧ x ∈ S),
      graphGibbs S (bubbleInduced E S) J (fun T ↦ spin T o * spin T x) *
          magMFClusterWeight Vs E J g S =
        doubleCurrentWeight E J (symmDiff ({o} : Set V) {x}) ∅
          (fun Γ ↦ magMFNotConn Vs Γ g = S) := by
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    exact (magMF_claim_two Vs E hE J hJ S (fun h ↦ hgΛ (hS.1 h)) hS.2.1 hS.2.2).symm
  have hset : symmDiff ({x, g} : Set V) {g, o} = symmDiff ({o} : Set V) {x} := by
    ext v
    simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    have h1 : v = o → v = g → False := fun h1 h2 ↦ hog (h1.symm.trans h2)
    have h2 : v = x → v = g → False := fun h1 h2 ↦ hxg (h1.symm.trans h2)
    tauto
  have hcov := magMF_cov_eq E (fun e he ↦ (hE e he).1) J hJ {x, g} g o hog.symm
  rw [hset, Set.pair_comm g o] at hcov
  rw [hcov, Finset.sum_congr rfl hterm, magMFClaims_sum_powerset_eq E J hJ Vs g _ _ Λ hΛ
    (fun S ↦ o ∈ S ∧ x ∈ S)]
  exact doubleCurrentWeight_mono E J hJ _ _ fun Γ h ↦ (mem_magMFNotConn.1 h.2.1).2

/-- **Third sum over the cluster.** If `Λ ⊆ Vs ⊆ insert g Λ`, `o ∈ Vs` and `o ≠ g`, then
`Z_∅² - Z_{o,g}² ≤ Σ_{S ⊆ Λ, o ∈ S} W^{∅,∅}[𝒮_g = S]`: the left-hand side is `W^{∅,∅}[g ↮ o]`
(`magMF_cov_eq`), and when `g ↮ o` the cluster `𝒮_g` contains `o` and lies in `Λ`. -/
theorem magMF_le_sum_clusterWeight (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    {g o : V} (Λ : Finset V) (hΛ : Λ ⊆ Vs) (hVs : Vs ⊆ insert g Λ) (ho : o ∈ Vs)
    (hog : o ≠ g) :
    currentSum E J ∅ * currentSum E J ∅ - currentSum E J {o, g} * currentSum E J {o, g} ≤
      ∑ S ∈ Λ.powerset with o ∈ S, magMFClusterWeight Vs E J g S := by
  have hcov := magMF_cov_eq E (fun e he ↦ (hE e he).1) J hJ {o, g} g o hog.symm
  rw [Set.pair_comm g o, symmDiff_self, Set.bot_eq_empty] at hcov
  unfold magMFClusterWeight
  rw [hcov, magMFClaims_sum_powerset_eq E J hJ Vs g _ _ Λ hΛ (fun S ↦ o ∈ S)]
  refine doubleCurrentWeight_mono E J hJ _ _ fun Γ h ↦ ⟨fun v hv ↦ ?_, mem_magMFNotConn.2 ⟨ho, h⟩⟩
  rw [mem_magMFNotConn] at hv
  rcases Finset.mem_insert.1 (hVs hv.1) with rfl | hvΛ
  · exact absurd (SimpleGraph.Reachable.refl v) hv.2
  · exact hvΛ

end Ising3D
