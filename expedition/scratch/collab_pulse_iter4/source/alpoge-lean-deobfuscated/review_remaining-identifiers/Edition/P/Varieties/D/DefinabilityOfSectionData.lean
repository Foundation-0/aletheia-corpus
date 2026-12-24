/- Reading edition
Proves that degree-limited primality and separating section data are expressible by
formulas over definable families of polynomial systems.
-/

import P.Varieties.E.EffectiveBoundsRoadmap
import P.Varieties.D.DefinableTangentIndependenceConditions

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.C
open MvPolynomial Complexes Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2.Vojta.DefinabilityApi ProjectiveVarieties2.E
attribute [local irreducible] jacobianMinor CoordinateFamily IsDefinablePolynomialFamily AdmissibleSubspaceSequence IsFormula Datum2 IsPrimrecBoundedIndex HomogeneousSelfMap

theorem section_definability : SearchFoundations → SectionDefinability := by
  intro o Γ J _ _ t N G hN hG n d m e hn hd hm he
  have K : GaloisBasis := o.toDefinabilityToolkit.toGaloisBasis
  have y := sort_fin2 K hN
  obtain ⟨s, sg⟩ := o.searchAux.2 Γ J t N G hN hG
  constructor
  · have a1 := is_formula_exists_vector K y (Φ := fun a x => x ∈ {x | CoordinateFamily (G a) x}) fun Δ σ c x hx => mem_hom_iff_intertwines K (hOrth3 K c y) (S := fun b => {x | CoordinateFamily (G (σ b)) x}) (pS K c s) hx
    have a2 := o.searchInput.2.2 Γ (fun _ => Fin 2) (isType_fin_two K Γ) N e (fun a q => ¬ ((∀ x ∈ {x | CoordinateFamily (G a) x}, eval x (q 0 * q 1) = 0) →
      (∀ x ∈ {x | CoordinateFamily (G a) x}, eval x (q 0) = 0) ∨ ∀ x ∈ {x | CoordinateFamily (G a) x}, eval x (q 1) = 0)) hN he fun Δ σ q c hq => by
        have q0 := LadderCompactness.expansion_eval_definable_index K (G := q) hq (index_const Δ (0 : Fin 2))
        have hType := LadderCompactness.expansion_eval_definable_index K (G := q) hq (index_const Δ (1 : Fin 2))
        have v := fun f hf => LadderCompactness.vanishing_characterization K (hOrth3 K c y) (S := fun b => {x | CoordinateFamily (G (σ b)) x}) (pS K c s) (f := f) hf
        exact isFormula_not2 K (isFormula_imp K (v _ (isPolynomial_mul K q0 hType)) (isFormula_or2 K (v _ q0) (v _ hType)))
    exact isFormula_congr (isFormula_and2 K a1 (isFormula_not2 K a2)) fun a => and_congr Iff.rfl ⟨fun H ⟨q, u, v⟩ => v (H (q 0) (q 1) (u 0) (u 1)),
      fun H p q u v => by_contra fun w => H ⟨![p, q], Fin.forall_fin_two.2 ⟨u, v⟩, w⟩⟩
  have n1 : bigN Γ fun a => n a + 1 := isNat_add2 K hn (constants6 1)
  have hc : bigN Γ fun a => N a - (n a + 1) := isNat_sub K hN n1
  have hb : bigN Γ fun a => e a + m a * ((N a - (n a + 1)) * (d a - 1)) := isNat_add2 K he (isNat_mul2 K hm (isNat_mul2 K hc (isNat_sub K hd (constants6 1))))
  have hE : bigN Γ fun a => e a + m a * (n a + 1) := isNat_add2 K he (isNat_mul2 K hm n1)
  have hTypeT := isType_fin_arrow K t hc
  have hTypeY := isType_fin_arrow K y hc
  have hTypeProd := lift6 K y hTypeT
  have hFiltration := sort_fin2 K n1
  have hM := FermionicMatrices.hasExpansion_family_of_pointwise K (Γ := Γ) (G := fun a (u : (Fin (N a - (n a + 1)) → J a) × (Fin (N a - (n a + 1)) → Fin (N a))) => jacobianMinor (G a) u.1 u.2)
    fun _ σ c _ hu => (LadderCompactness.hasExpansion_comp_of_homogeneousSelfMap K c (G := fun a => withJacobianMinors (N a - (n a + 1)) (G a)) (sg _ hc) (LadderCompactness.definable_sum_inr K (J := fun b => J (σ b)) hu :) :)
  have a := o.searchInput.2.2 Γ _ (lift6 K hFiltration hTypeProd) N _ (fun a q => (∀ r, (q r).IsHomogeneous (e a + m a * ((N a - (n a + 1)) * (d a - 1))) ∧
      ∀ v : (Fin (N a) × (Fin (N a - (n a + 1)) → J a)) × (Fin (N a - (n a + 1)) → Fin (N a)), ∀ x ∈ {x | CoordinateFamily (G a) x},
        x v.1.1 ^ (e a + m a * (n a + 1)) * eval x (q (r.1, r.2)) * eval x (jacobianMinor (G a) v.1.2 v.2) ^ m a =
          x r.2.1 ^ (e a + m a * (n a + 1)) * eval x (q (r.1, v.1)) * eval x (jacobianMinor (G a) r.2.2 v.2) ^ m a) ∧
      ∃ (x : Fin (N a) → ℂ) (u : _) (w : Fin (n a) → Fin (N a) → ℂ), x ∈ {x | CoordinateFamily (G a) x} ∧ (∀ b j, ∑ i, eval x (pderiv i (G a j)) * w b i = 0) ∧
        ∀ c : Fin (n a + 1) → ℂ, ∑ i, c i * eval x (q (i, u)) = 0 → (∀ b, ∑ i, c i * ∑ j, eval x (pderiv j (q (i, u))) * w b j = 0) → c = 0)
    hN hb fun Δ σ q c hq => by
      refine isFormula_and2 K (hActive K (hOrth3 K c (lift6 K hFiltration hTypeProd)) fun Θ τ c' r hr => ?_) (Weighted3.ex K (hOrth3 K c y) (hOrth3 K c hFiltration) (hOrth3 K c (sort_fin2 K hn)) (hOrth3 K c t)
        (g := fun b => G (σ b)) (LadderCompactness.hPointwise6 K c (G := G) hG) (S := fun b => {x | CoordinateFamily (G (σ b)) x}) (pS K c s) (hOrth3 K c hTypeProd) (h := q) hq)
      have k := computable_comp3 K c c'
      have p := FermionicMatrices.hasExpansion_family_of_pointwise K (Γ := Θ) (G := fun z u => q (τ z) ((r z).1, u)) fun _ _ l _ hu =>
        (LadderCompactness.hasExpansion_comp_of_homogeneousSelfMap K (computable_comp3 K c' l) (G := q) hq (hCofWeight K (hSizeBound17 K l (isIndex_prod_components K hr).1 :) hu :) :)
      exact isFormula_and2 K ((o.searchInput.1 Θ _ (hOrth3 K k y)).2 (fun _ => Set.univ) (fun z => q (τ z) (r z)) _ (LadderCompactness.unit_univ_has_local_expansion K Θ) (LadderCompactness.hasExpansion_comp_of_homogeneousSelfMap K c' (G := q) hq hr :) (is_nat_comp K k hb :)).2.2.1
        (Weighted3.cross_term_eq_of_localExpansion K (hOrth3 K k y) (hOrth3 K k hTypeT) (hOrth3 K k hTypeY) (S := fun b => {x | CoordinateFamily (G (σ (τ b))) x}) (pS K k s) (h := fun z u => q (τ z) ((r z).1, u))
          (M := fun z u => jacobianMinor (G (σ (τ z))) u.1 u.2) p (LadderCompactness.hPointwise6 K k (G := fun a u => jacobianMinor (G a) (Prod.fst u) (Prod.snd u)) hM :) (is_nat_comp K k hE :) (is_nat_comp K k hm :)
          (isIndex_prod_components K hr).2)
  have g : ∀ a (h : Fin (N a) × (Fin (N a - (n a + 1)) → J a) → Poly2 (N a) ℂ) u u' κ x, eval x (crossMinorDifference (n a) (m a) (e a) (G a) h u u' κ) = 0 ↔
      x u'.1 ^ (e a + m a * (n a + 1)) * eval x (h u) * eval x (jacobianMinor (G a) u'.2 κ) ^ m a =
        x u.1 ^ (e a + m a * (n a + 1)) * eval x (h u') * eval x (jacobianMinor (G a) u.2 κ) ^ m a := fun a h u u' κ x => by
    simp only [crossMinorDifference, map_sub, map_mul, map_pow, eval_X, sub_eq_zero]
  refine isFormula_congr a fun a => ⟨?_, ?_⟩
  · rintro ⟨h, u, v⟩
    exact ⟨fun r => h r.1 r.2, fun r => (u r.1 r.2).1.totalDegree_le, fun r => ⟨(u r.1 r.2).1, fun w x p =>
      (g a (h r.1) r.2 w.1 w.2 x).1 ((u r.1 r.2).2 w.1 w.2 x p)⟩, v⟩
  · rintro ⟨q, -, u, v⟩
    exact ⟨fun i r => q (i, r), fun i r => ⟨(u (i, r)).1, fun r' κ x p => (g a (fun r => q (i, r)) r r' κ x).2 ((u (i, r)).2 (r', κ) x p)⟩, v⟩
end ProjectiveVarieties2.C
