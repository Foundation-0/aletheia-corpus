/- Reading edition
Shows that ideal membership, support, homogeneity and local chart relations for polynomial
families are uniformly definable, assembling these into local chart definability laws.
-/

import P.Varieties.D.DefinablePolynomialFamilyClosure
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ProjectiveVarieties2.E
open MvPolynomial Complexes.FirstOrder3 SmoothHypersurfaces2.Vojta.Definable2
namespace operatorChain

structure LocalChartData (Γ : EncodedContext) (J : Γ.α → Type) [∀ a, NatCoded (J a)] (N : Γ.α → ℕ) (G : ∀ a, J a → Poly2 (N a) ℂ) (Z : Γ.α → Set ℂ) (e : Γ.α → ℕ) : Prop where
  t : IsPrimrecBoundedIndex Γ J
  hN : bigN Γ N
  hG : HasScaledHomogeneousFamily Γ G
  hDataZ : IsSizeBounded2 Γ Z
  he : bigN Γ e
def BoundedPowerCertificate {N c : ℕ} {J : Type} [Fintype J] (Z : Set ℂ) (e : ℕ) (G : J → Poly2 N ℂ) (l : Fin N) (h : (Fin c → J) × (Fin c → Fin N) → Poly2 N ℂ) : Prop :=
  (∀ u, HasBoundedDegreeCoeffsIn Z e (h u) ∧ ∀ j, HasBoundedIdealRepresentation Z e (G ∘ u.1) (h u * G j)) ∧ ∃ k ≤ e, HasBoundedIdealRepresentation Z e G (X l ^ k - ∑ u, h u * jacobianMinor G u.1 u.2)

variable {Γ Δ : EncodedContext} {σ : Δ.α → Γ.α} {J : Γ.α → Type} [∀ a, NatCoded (J a)] [∀ a, Fintype (J a)] {N e c n u b e' : Γ.α → ℕ} {G : ∀ a, J a → Poly2 (N a) ℂ} {Z : Γ.α → Set ℂ}
  {f : ∀ a, Poly2 (N a) ℂ} {l : ∀ a, Fin (N a)} (K : GaloisBasis) (P : PolynomialClosureLaws) (M : CoefficientLaws) (D : LocalChartData Γ J N G Z e)
include K D in
theorem localChartData_comp (μ : HomogeneousSelfMap Γ Δ σ) : LocalChartData Δ (fun z => J (σ z)) (fun z => N (σ z)) (fun z => G (σ z)) (fun z => Z (σ z)) fun z => e (σ z) :=
  ⟨(is_index_comp K μ D.t :), (is_nat_comp K μ D.hN :), (hasScaledFamily_comp_selfMap K μ D.hG :), (sizeAtMost_pullback K μ D.hDataZ :), (is_nat_comp K μ D.he :)⟩
include M D in
theorem hF1SubF (hf : IsDefinablePolynomialFamily Γ f) : IsFormula Γ fun a => HasBoundedIdealRepresentation (Z a) (e a) (G a) (f a) := M.2.1 Γ J D.t N G D.hN D.hG Z e f D.hDataZ D.he hf
include K P M D
theorem supportedOn_definable (hf : IsDefinablePolynomialFamily Γ f) : IsFormula Γ fun a => HasBoundedDegreeCoeffsIn (Z a) (e a) (f a) := ((M.1 Γ _ (isType_fin K D.hN)).2 Z f e D.hDataZ hf D.he).2.1
theorem hLeading2 (hf : IsDefinablePolynomialFamily Γ f) (hb : bigN Γ b) : IsFormula Γ fun a => (f a).IsHomogeneous (b a) := ((M.1 Γ _ (isType_fin K D.hN)).2 Z f b D.hDataZ hf hb).2.2.1
theorem power_membership_definable (hl : Datum2 Γ l) {Φ : ∀ a, Poly2 (N a) ℂ → Poly2 (N a) ℂ}
    (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ q : ∀ z, Poly2 (N (σ z)) ℂ, IsDefinablePolynomialFamily Δ q → IsDefinablePolynomialFamily Δ fun z => Φ (σ z) (q z)) :
    IsFormula Γ fun a => ∃ k ≤ e a, HasBoundedIdealRepresentation (Z a) (e a) (G a) (Φ a (X (l a) ^ k)) :=
  is_formula_exists_nat_le K D.he (Φ := fun a k => HasBoundedIdealRepresentation (Z a) (e a) (G a) (Φ a (X (l a) ^ k))) fun Δ σ μ k hk => by
    have D' := localChartData_comp K D μ
    have t := isType_fin K D'.hN
    have l' := isIndex_comp K μ hl
    have x := poly_pow P t (poly_X2 P t l') hk
    have y := h Δ σ μ _ x
    have a := hF1SubF M D' y
    exact a
theorem localChart_definable_of_family (hc : bigN Γ c) (hl : Datum2 Γ l) {h : ∀ a, (Fin (c a) → J a) × (Fin (c a) → Fin (N a)) → Poly2 (N a) ℂ} (hh : HasScaledHomogeneousFamily Γ h) :
    IsFormula Γ fun a => BoundedPowerCertificate (Z a) (e a) (G a) (l a) (h a) := by
  have t := isType_fin K D.hN
  have y := isType_prod K (isType_fin_arrow2 K D.t hc) (isType_fin_arrow2 K t hc)
  have a1 : IsFormula Γ fun a => ∀ v, HasBoundedDegreeCoeffsIn (Z a) (e a) (h a v) ∧ ∀ j, HasBoundedIdealRepresentation (Z a) (e a) (G a ∘ v.1) (h a v * G a j) :=
    isFormula_forall_index K y (Φ := fun a v => HasBoundedDegreeCoeffsIn (Z a) (e a) (h a v) ∧ ∀ j, HasBoundedIdealRepresentation (Z a) (e a) (G a ∘ v.1) (h a v * G a j)) fun Δ σ μ v hWitness => by
      have D' := localChartData_comp K D μ
      have d := (isIndex_prod_iff K).1 hWitness
      have h₁ := hasExpansion_apply_of_family K μ hh hWitness
      have c₁ := is_nat_comp K μ hc
      have g₁ := hasScaledFamily_comp K D'.hG d.1
      have E : LocalChartData Δ (fun z => Fin (c (σ z))) (fun z => N (σ z)) (fun z => G (σ z) ∘ (v z).1) (fun z => Z (σ z)) fun z => e (σ z) :=
        ⟨(isType_fin K c₁ :), D'.hN, (g₁ :), D'.hDataZ, D'.he⟩
      have hAnalytic50 := supportedOn_definable K P M D' h₁
      have hFormula10 : IsFormula Δ fun z => ∀ j, HasBoundedIdealRepresentation (Z (σ z)) (e (σ z)) (G (σ z) ∘ (v z).1) (h (σ z) (v z) * G (σ z) j) :=
        isFormula_forall_index K D'.t (Φ := fun z j => HasBoundedIdealRepresentation (Z (σ z)) (e (σ z)) (G (σ z) ∘ (v z).1) (h (σ z) (v z) * G (σ z) j)) fun Θ θ μ' j hj => by
          have E' := localChartData_comp K E μ'
          have t₂ := isType_fin K E'.hN
          have h₂ := is_polynomial_comp K μ' h₁
          have g₂ := hasExpansion_apply_of_family K μ' D'.hG hj
          have m := poly_mul P t₂ h₂ g₂
          have a := hF1SubF M E' m
          exact a
      have a := isFormula_and2 K hAnalytic50 hFormula10
      exact a
  have sg : HasScaledHomogeneousFamily Γ fun a => withJacobianMinors (c a) (G a) := (P.2 Γ J D.t N G D.hN D.hG).2 c hc
  have A : HasScaledHomogeneousFamily Γ fun a (v : (Fin (c a) → J a) × (Fin (c a) → Fin (N a))) => h a v * jacobianMinor (G a) v.1 v.2 :=
    hasScaledFamily_of_pointwise K (G := fun a (v : (Fin (c a) → J a) × (Fin (c a) → Fin (N a))) => h a v * jacobianMinor (G a) v.1 v.2) fun Δ σ μ v hWitness => by
      have t₂ := is_index_comp K μ t
      have h₁ := hasExpansion_apply_of_family K μ hh hWitness
      have i := index_inr_definable K (J' := fun z => J (σ z)) hWitness
      have s := hasExpansion_apply_of_family K μ sg i
      have a := poly_mul P t₂ h₁ s
      exact a
  have s := poly_sum P t y A
  have a2 := power_membership_definable K P M D hl (Φ := fun a q => q - ∑ v, h a v * jacobianMinor (G a) v.1 v.2) fun Δ σ μ q hq => by
    have t₂ := is_index_comp K μ t
    have s₂ := is_polynomial_comp K μ s
    have a := poly_sub P t₂ hq s₂
    exact a
  have a := isFormula_and2 K a1 a2
  exact a
theorem exists_localChart_definable (hc : bigN Γ c) (hl : Datum2 Γ l) : IsFormula Γ fun a => ∃ h : (Fin (c a) → J a) × (Fin (c a) → Fin (N a)) → Poly2 (N a) ℂ, BoundedPowerCertificate (Z a) (e a) (G a) (l a) h := by
  have y := isType_prod K (isType_fin_arrow2 K D.t hc) (isType_fin_arrow2 K (isType_fin K D.hN) hc)
  have a := M.2.2 Γ _ y N e (fun a h => BoundedPowerCertificate (Z a) (e a) (G a) (l a) h) D.hN D.he fun Δ σ q μ hq => by
    have D' := localChartData_comp K D μ
    have c' := is_nat_comp K μ hc
    have l' := isIndex_comp K μ hl
    have a := localChart_definable_of_family K P M D' c' l' hq
    exact a
  exact isFormula_congr a fun _ => exists_congr fun _ => ⟨fun h => h.2, fun h => ⟨fun v => (h.1 v).1.1, h⟩⟩

variable (hn : bigN Γ n) (hu : bigN Γ u) (hExpPrimrec : bigN Γ e') {γ : ∀ a, Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a)) → Poly2 (N a) ℂ} (hγ : HasScaledHomogeneousFamily Γ γ)
include hn hu hExpPrimrec hγ
theorem relation_membership_definable (hc : bigN Γ c) (hl : Datum2 Γ l) : IsFormula Γ fun a => ∀ (ι : Fin (c a) → J a) κ ν l₁ l₂ S S', ∃ k ≤ e a,
    HasBoundedIdealRepresentation (Z a) (e a) (G a) (X (l a) ^ k * rel (e' a) (fun l S => γ a (l, S)) (G a ∘ ι) κ ν l₁ l₂ S S') := by
  have t := isType_fin K D.hN
  have y₁ := isType_prod K (isType_fin_arrow2 K D.t hc) (isType_fin_arrow2 K t hc)
  have y₂ := isType_fin_arrow2 K t (isNat_succ hn)
  have y₃ := isType_prod K t (isType_fin_arrow2 K y₂ hu)
  have y := isType_prod K (isType_prod K y₁ y₂) (isType_prod K y₃ y₃)
  have a := isFormula_forall_index K y (Φ := fun a q => ∃ k ≤ e a, HasBoundedIdealRepresentation (Z a) (e a) (G a)
      (X (l a) ^ k * rel (e' a) (fun l S => γ a (l, S)) (G a ∘ q.1.1.1) q.1.1.2 q.1.2 q.2.1.1 q.2.2.1 q.2.1.2 q.2.2.2)) fun Δ σ μ q hq => by
    have D' := localChartData_comp K D μ
    have d := (isIndex_prod_iff K).1 hq
    have d₁ := (isIndex_prod_iff K).1 d.1
    have d₂ := (isIndex_prod_iff K).1 d.2
    have d₃ := (isIndex_prod_iff K).1 d₁.1
    have t' := is_index_comp K μ t
    have c' := is_nat_comp K μ hc
    have n' := is_nat_comp K μ hn
    have u' := is_nat_comp K μ hu
    have e₁ := is_nat_comp K μ hExpPrimrec
    have l' := isIndex_comp K μ hl
    have γ' := hasScaledFamily_comp_selfMap K μ hγ
    have g := hasScaledFamily_comp K D'.hG d₃.1
    have r := poly_rel K P D'.hN c' g d₃.2 n' u' e₁ γ' d₁.2 d₂.1 d₂.2
    have a := power_membership_definable K P M D' l' (Φ := fun z p => p * rel (e' (σ z)) (fun l S => γ (σ z) (l, S)) (G (σ z) ∘ (q z).1.1.1) (q z).1.1.2 (q z).1.2
      (q z).2.1.1 (q z).2.2.1 (q z).2.1.2 (q z).2.2.2) fun Θ θ μ' p hp => by
      have t₂ := is_index_comp K μ' t'
      have r₂ := is_polynomial_comp K μ' r
      have a := poly_mul P t₂ hp r₂
      exact a
    exact a
  exact isFormula_congr a fun _ => ⟨fun h ι κ ν l₁ l₂ S S' => h (((ι, κ), ν), (l₁, S), (l₂, S')), fun h q => h _ _ _ _ _ _ _⟩
theorem chart_relations_definable (hb : bigN Γ b) : IsFormula Γ fun a => IsEffectiveCanonicalCertificate (Z a) (n a) (u a) (b a) (e a) (e' a) (G a) fun l S => γ a (l, S) := by
  have t := isType_fin K D.hN
  have y := isType_prod K t (isType_fin_arrow2 K (isType_fin_arrow2 K t (isNat_succ hn)) hu)
  have hc := bound_nat_sub K D.hN (isNat_succ hn)
  have hd := isNat_add K (isNat_add K hExpPrimrec (isNat_mul K hu (isNat_succ hn))) hb
  have a1 : IsFormula Γ fun a => ∀ v, (γ a v).IsHomogeneous (e' a + u a * (n a + 1) + b a) ∧ HasBoundedDegreeCoeffsIn (Z a) (e a) (γ a v) :=
    isFormula_forall_index K y (Φ := fun a v => (γ a v).IsHomogeneous (e' a + u a * (n a + 1) + b a) ∧ HasBoundedDegreeCoeffsIn (Z a) (e a) (γ a v)) fun Δ σ μ v hWitness => by
      have D' := localChartData_comp K D μ
      have g := hasExpansion_apply_of_family K μ hγ hWitness
      have d := is_nat_comp K μ hd
      have a := isFormula_and2 K (hLeading2 K P M D' g d) (supportedOn_definable K P M D' g)
      exact a
  have el := family_sum_elim P t D.t D.hG hγ
  have E : LocalChartData Γ (fun a => J a ⊕ Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a))) N (fun a => Sum.elim (G a) (γ a)) Z e :=
    ⟨(scaleChain K D.t y :), D.hN, (el :), D.hDataZ, D.he⟩
  have a2 := isFormula_forall_index K t (Φ := fun a l => (∃ h : (Fin (N a - (n a + 1)) → J a) × (Fin (N a - (n a + 1)) → Fin (N a)) → Poly2 (N a) ℂ, BoundedPowerCertificate (Z a) (e a) (G a) l h) ∧
      (∃ k ≤ e a, HasBoundedIdealRepresentation (Z a) (e a) (Sum.elim (G a) (γ a)) (X l ^ k)) ∧ ∀ (ι : Fin (N a - (n a + 1)) → J a) κ ν l₁ l₂ S S', ∃ k ≤ e a,
        HasBoundedIdealRepresentation (Z a) (e a) (G a) (X l ^ k * rel (e' a) (fun l S => γ a (l, S)) (G a ∘ ι) κ ν l₁ l₂ S S')) fun Δ σ μ l hl => by
    have D' := localChartData_comp K D μ
    have E' := localChartData_comp K E μ
    have c' := is_nat_comp K μ hc
    have n' := is_nat_comp K μ hn
    have u' := is_nat_comp K μ hu
    have e₁ := is_nat_comp K μ hExpPrimrec
    have γ' := hasScaledFamily_comp_selfMap K μ hγ
    have hAnalytic50 := exists_localChart_definable K P M D' c' hl
    have hFormula10 := power_membership_definable K P M E' hl (Φ := fun _ p => p) fun _ _ _ _ hp => hp
    have hBase := relation_membership_definable K P M D' n' u' e₁ γ' c' hl
    have a := isFormula_and2 K hAnalytic50 (isFormula_and2 K hFormula10 hBase)
    exact a
  exact isFormula_congr (isFormula_and2 K a1 a2) fun _ => and_congr Prod.forall Iff.rfl
end operatorChain
open operatorChain

theorem local_chart_laws_hold : DefinabilityToolkit → CoefficientLaws → PolynomialClosureLaws → LocalChartDefinable := by
  intro f M P Γ J _ _ t N G hN hG Z n u b e e' hDataZ hn hu hb he hExpPrimrec
  have K := f.toGaloisBasis
  have D : LocalChartData Γ J N G Z e := ⟨t, hN, hG, hDataZ, he⟩
  have y := isType_prod K (isType_fin K hN) (isType_fin_arrow2 K (isType_fin_arrow2 K (isType_fin K hN) (isNat_succ hn)) hu)
  have a := M.2.2 Γ _ y N e (fun a γ => IsEffectiveCanonicalCertificate (Z a) (n a) (u a) (b a) (e a) (e' a) (G a) fun l S => γ (l, S)) hN he fun Δ σ q μ hq => by
    have D' := localChartData_comp K D μ
    have n' := is_nat_comp K μ hn
    have u' := is_nat_comp K μ hu
    have b' := is_nat_comp K μ hb
    have e₁ := is_nat_comp K μ hExpPrimrec
    have a := chart_relations_definable K P M D' n' u' e₁ hq b'
    exact a
  exact isFormula_congr a fun _ => ⟨fun ⟨_, h⟩ => ⟨_, h.2⟩, fun ⟨γ, h⟩ => ⟨fun v => γ v.1 v.2, fun v => (h.1 v.1 v.2).2.1, h⟩⟩

end ProjectiveVarieties2.E
