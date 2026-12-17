/- Reading edition
Uses ladder compactness to quantify over homogeneous families definably, and proves
uniform definability of Jacobian nonvanishing and smoothness data.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.D.DefinableExpansionClosureLemmas

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.E
open MvPolynomial Complexes Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2.Vojta.DefinabilityApi
attribute [local irreducible] HasBoundedIdealRepresentation jacobianMinor CoordinateFamily IsDefinablePolynomialFamily AdmissibleSubspaceSequence IsFormula Datum2 IsPrimrecBoundedIndex HomogeneousSelfMap

theorem LadderCompactness.forall_homogeneous_definable (K : GaloisBasis) (hCoeffLaws2 : CoefficientLaws) {Γ : EncodedContext} {J : Γ.α → Type} [∀ a, NatCoded (J a)] [∀ a, Fintype (J a)] (t : IsPrimrecBoundedIndex Γ J) {N b : Γ.α → ℕ} (hN : bigN Γ N) (hb : bigN Γ b)
    (Φ : ∀ a, (J a → Poly2 (N a) ℂ) → Prop) (h : ∀ Δ σ (q : ∀ z, J (σ z) → Poly2 (N (σ z)) ℂ), HomogeneousSelfMap Γ Δ σ → HasScaledHomogeneousFamily Δ q → IsFormula Δ fun z => Φ (σ z) (q z)) :
    IsFormula Γ fun a => ∀ g : J a → Poly2 (N a) ℂ, (∀ l, (g l).IsHomogeneous (b a)) → Φ a g := by
  have s := hCoeffLaws2.2.2 Γ J t N b (fun a q => (∀ l, (q l).IsHomogeneous (b a)) ∧ ¬ Φ a q) hN hb fun Δ σ q m hq =>
    isFormula_and2 K (hActive K (hOrth3 K m t) (Φ := fun z l => (q z l).IsHomogeneous (b (σ z))) fun Θ τ m' l hl =>
      ((hCoeffLaws2.1 Θ (fun z => Fin (N (σ (τ z)))) (sort_fin2 K (is_nat_comp K (computable_comp3 K m m') hN) :)).2 (fun _ => Set.univ) (fun z => q (τ z) (l z)) (fun z => b (σ (τ z))) (LadderCompactness.unit_univ_has_local_expansion K Θ)
        (LadderCompactness.hasExpansion_comp_of_homogeneousSelfMap K m' (G := q) hq hl :) (is_nat_comp K (computable_comp3 K m m') hb :)).2.2.1) (isFormula_not2 K (h Δ σ q m hq))
  exact isFormula_congr (isFormula_not2 K s) fun a => ⟨fun H ⟨q, _, u, v⟩ => v (H q u), fun H g u => by_contra fun v => H ⟨g, fun l => (u l).totalDegree_le, u, v⟩⟩

section
variable (K : GaloisBasis) (hCoeffLaws2 : CoefficientLaws) (pf : PolynomialClosureLaws) {Γ : EncodedContext} {J : Γ.α → Type} [∀ a, NatCoded (J a)] [∀ a, Fintype (J a)] (t : IsPrimrecBoundedIndex Γ J) {N c d e : Γ.α → ℕ}
  {G : ∀ a, J a → Poly2 (N a) ℂ} (hN : bigN Γ N) (hG : HasScaledHomogeneousFamily Γ G)
include K t hN hG
include hCoeffLaws2 in
theorem LadderCompactness.isMember_univ_definable {J' : Γ.α → Type} [∀ a, NatCoded (J' a)] [∀ a, Fintype (J' a)] (t' : IsPrimrecBoundedIndex Γ J') (H : ∀ a, J' a → Poly2 (N a) ℂ) (hH : HasScaledHomogeneousFamily Γ H) (he : bigN Γ e) :
    IsFormula Γ fun a => ∀ j, HasBoundedIdealRepresentation Set.univ (e a) (H a) (G a j) := by
  have m := index_projection_morphism K Γ J
  have a1 := hCoeffLaws2.2.1 (Γ.finiteIndex J) (fun z => J' z.1) (hOrth3 K m t') (fun z => N z.1) (fun z => H z.1) (is_nat_comp K m hN) (LadderCompactness.hPointwise6 K m (G := H) hH :) (fun _ => Set.univ) (fun z => e z.1)
    (fun z => G z.1 z.2) (LadderCompactness.unit_univ_has_local_expansion K _) (is_nat_comp K m he) hG
  exact (isFormula_forall_index3 K t a1 :)
include hCoeffLaws2 pf in
theorem LadderCompactness.isFormula_minor_ne_zero_and_representation (hc : bigN Γ c) (hd : bigN Γ d) (he : bigN Γ e) {x : ∀ a, Fin (N a) → ℂ} {ι : ∀ a, Fin (c a) → J a} {κ : ∀ a, Fin (c a) → Fin (N a)} (hx : Vec2 Γ x) (hι : Datum2 Γ ι)
    (hκ : Datum2 Γ κ) : IsFormula Γ fun a => eval (x a) (jacobianMinor (G a) (ι a) (κ a)) ≠ 0 ∧ ∀ j, HasBoundedIdealRepresentation Set.univ (e a + d a)
      (Sum.elim (G a ∘ ι a) fun w : Fin (e a) → Fin (N a) => ∏ i, (X (w i) - C (x a (w i)))) (G a j) := by
  have y := sort_fin2 K hN
  have d1 := LadderCompactness.definable_sum_inr K (J := J) (hCofWeight K hι hκ)
  have p1 := LadderCompactness.expansion_eval_definable_index K (G := fun a => withJacobianMinors (c a) (G a)) ((pf.2 Γ J t N G hN hG).2 c hc) d1
  have p2 := isFormula_ne_zero K (definable_eval K (x := x) y p1 hx)
  have s1 : HasScaledHomogeneousFamily Γ fun a => G a ∘ ι a := (LadderCompactness.hasExpansion_comp_index K (G := G) hG hι :)
  have s2 : HasScaledHomogeneousFamily Γ fun a (w : Fin (e a) → Fin (N a)) => (∏ i, (X (w i) - C (x a (w i))) : Poly2 (N a) ℂ) := (LadderCompactness.hasExpansion_prod_translates K (x := x) he hx :)
  have a1 := (pf.1 Γ (fun a => Fin (N a)) y).2.2.2.2 (fun a => Fin (c a)) (fun a => G a ∘ ι a) (sort_fin2 K hc) s1
  have a2 := a1.2.2.2 (fun a => Fin (e a) → Fin (N a)) (fun a (w : Fin (e a) → Fin (N a)) => (∏ i, (X (w i) - C (x a (w i))) : Poly2 (N a) ℂ)) s2
  have y2 := is_index_sum K (sort_fin2 K hc) (isType_fin_arrow K y he)
  have a3 := LadderCompactness.isMember_univ_definable K hCoeffLaws2 t hN hG y2 (fun a => Sum.elim (G a ∘ ι a) fun w : Fin (e a) → Fin (N a) => ∏ i, (X (w i) - C (x a (w i)))) a2 (isNat_add2 K he hd)
  exact isFormula_congr (isFormula_and2 K p2 a3) fun a => and_congr (by rw [withJacobianMinors, Sum.elim_inr]) Iff.rfl
include hCoeffLaws2 pf in
theorem LadderCompactness.isFormula_jacobianMinorLocalGeneration (hc : bigN Γ c) (hd : bigN Γ d) (he : bigN Γ e) : IsFormula Γ fun z => JacobianMinorLocalGeneration (c z) (d z) (e z) (G z) := by
  have y := sort_fin2 K hN
  refine LadderCompactness.isFormula_forall_mem_of_pointwise K y (S := fun a => {x | CoordinateFamily (G a) x}) (pf.2 Γ J t N G hN hG).1 (Φ := fun a x => ∃ (ι : Fin (c a) → J a) (κ : Fin (c a) → Fin (N a)), eval x (jacobianMinor (G a) ι κ) ≠ 0 ∧ ∀ j, HasBoundedIdealRepresentation Set.univ (e a + d a)
    (Sum.elim (G a ∘ ι) fun w : Fin (e a) → Fin (N a) => ∏ i, (X (w i) - C (x (w i)))) (G a j)) fun Δ σ m x hx => ?_
  refine LadderCompactness.isFormula_exists_of_pullbacks K (hOrth3 K m (isType_fin_arrow K t hc)) fun Θ τ m₁ ι hι => LadderCompactness.isFormula_exists_of_pullbacks K (hOrth3 K (computable_comp3 K m m₁) (isType_fin_arrow K y hc)) fun Ξ ρ m₂ κ hκ => ?_
  have M := computable_comp3 K (computable_comp3 K m m₁) m₂
  have hPullbackX := isVector_pullback K (x := x) (computable_comp3 K m₁ m₂) hx
  have hPullbackIdx := hSizeBound17 K m₂ hι
  have g2 := LadderCompactness.hPointwise6 K M (G := G) hG
  exact (LadderCompactness.isFormula_minor_ne_zero_and_representation K hCoeffLaws2 pf (hOrth3 K M t) (G := fun z => G (σ (τ (ρ z)))) (is_nat_comp K M hN) g2 (is_nat_comp K M hc) (is_nat_comp K M hd) (is_nat_comp K M he) (x := fun z => x (τ (ρ z))) hPullbackX hPullbackIdx hκ :)
include hCoeffLaws2 pf in
theorem LadderCompactness.isFormula_linearlyNormalAndGenerated (hd : bigN Γ d) (he : bigN Γ e) : IsFormula Γ fun z => LinearlyNormalAndGenerated (d z) (e z) (G z) := by
  have y := sort_fin2 K hN
  have s := (pf.2 Γ J t N G hN hG).1
  have a1 := LadderCompactness.forall_homogeneous_definable K hCoeffLaws2 y hN (isNat_add2 K he (constants6 1)) (fun a g => (∀ x, CoordinateFamily (G a) x → ∀ l l', x l' ^ e a * eval x (g l) = x l ^ e a * eval x (g l')) →
    ∃ f : Fin (N a) → ℂ, ∀ x, CoordinateFamily (G a) x → ∀ l, eval x (g l) = x l ^ e a * ∑ i, f i * x i) fun Δ σ q m hq =>
      (LadderCompactness.isFormula_exists_linear_form_of_proportional K (S := fun z => {x | CoordinateFamily (G (σ z)) x}) (hOrth3 K m y) (pS K m (S := fun a => {x | CoordinateFamily (G a) x}) s) (is_nat_comp K m he) (g := q) hq :)
  have a2 := LadderCompactness.forall_homogeneous_definable K hCoeffLaws2 (embed4 K Γ) hN hd (fun a g => (∀ x, CoordinateFamily (G a) x → eval x (g ()) = 0) → HasBoundedIdealRepresentation Set.univ 0 (G a) (g ())) fun Δ σ q m hq => by
    have q0 := LadderCompactness.expansion_eval_definable_index K (G := q) hq (index_const Δ ())
    have hCompact := LadderCompactness.vanishing_characterization K (S := fun z => {x | CoordinateFamily (G (σ z)) x}) (hOrth3 K m y) (pS K m (S := fun a => {x | CoordinateFamily (G a) x}) s) q0
    have hApply := hCoeffLaws2.2.1 Δ (fun z => J (σ z)) (hOrth3 K m t) (fun z => N (σ z)) (fun z => G (σ z)) (is_nat_comp K m hN) (LadderCompactness.hPointwise6 K m (G := G) hG :) (fun _ => Set.univ) (fun _ => 0)
      (fun z => q z ()) (LadderCompactness.unit_univ_has_local_expansion K Δ) (constants6 0) q0
    exact (isFormula_imp K hCompact hApply :)
  have a0 := LadderCompactness.isFormula_linear_form_vanishing_eq_zero K y (S := fun a => {x | CoordinateFamily (G a) x}) s
  exact isFormula_congr (isFormula_and2 K a0 (isFormula_and2 K a1 a2)) fun a => and_congr Iff.rfl (and_congr Iff.rfl ⟨fun H g u => H (g ()) (u ()), fun H g u => H (fun _ => g) fun _ => u⟩)
end

theorem smoothness_laws_hold : DefinabilityToolkit → CoefficientLaws → PolynomialClosureLaws → SmoothnessDataDefinable := fun f hCoeffLaws2 pf _ _ _ _ t _ _ hN hG _ _ _ hc hd he =>
  ⟨LadderCompactness.isFormula_jacobianMinorLocalGeneration f.toGaloisBasis hCoeffLaws2 pf t hN hG hc hd he, LadderCompactness.isFormula_linearlyNormalAndGenerated f.toGaloisBasis hCoeffLaws2 pf t hN hG hd he⟩

end ProjectiveVarieties2.E
