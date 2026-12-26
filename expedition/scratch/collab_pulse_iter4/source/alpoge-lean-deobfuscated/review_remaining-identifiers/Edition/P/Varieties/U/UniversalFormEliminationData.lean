/- Reading edition
Builds universal multihomogeneous forms over integer coefficient rings, proves
specialization compatibility of equations and Jacobian minors, and establishes polynomial
growth bounds on specialized expressions.
-/

import P.Varieties.E.EquationAndFormLawImplications

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties2.Specialization14

variable {s N d c : ℕ}

abbrev U (s N d : ℕ) : Type := MvPolynomial (multiDegreeSupport s N d) ℤ

def toFamily2 {A : Type} [CommRing A] (F : MultiForm s N A) : U s N d →+* A :=
  eval₂Hom (Int.castRingHom A) fun α => F.coeff α.1

def universalForm2 (s N d : ℕ) : MultiForm s N (U s N d) := ofCoeffs2 (d := d) (X : multiDegreeSupport s N d → U s N d)

abbrev J (s N c d : ℕ) : Type := multiDegreeIndex s N d ⊕ ((Fin c → multiDegreeIndex s N d) × (Fin c → Fin N))

def jacobianMinorSystem {A : Type} [CommRing A] (c d : ℕ) (F : MultiForm s N A) : J s N c d → Poly2 N A :=
  Sum.elim (components3 d F) fun p : (Fin c → multiDegreeIndex s N d) × (Fin c → Fin N) => jacobianMinor (components3 d F) p.1 p.2

theorem map_ofCoeffs {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : multiDegreeSupport s N d → A) :
    map f (ofCoeffs2 x) = ofCoeffs2 (f ∘ x) := by
  simp only [ofCoeffs2, map_sum, map_monomial, Function.comp]

theorem eval_X_eq_coeff {A : Type} [CommRing A] (F : MultiForm s N A) (α : multiDegreeSupport s N d) : toFamily2 F (X α) = F.coeff α.1 := by
  simp [toFamily2]

theorem minorPolynomial_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : MultiForm s N A) :
    toFamily2 (d := d) (map f F) = f.comp (toFamily2 F) := by
  apply MvPolynomial.ringHom_ext <;> intro <;> simp [toFamily2, coeff_map]

theorem map_specialize_universalForm (k : FormLaws) {A : Type} [CommRing A] (F : MultiForm s N A) (hF : IsMultihomogeneous d F) :
    map (toFamily2 F) (universalForm2 s N d) = F := by
  rw [universalForm2, map_ofCoeffs]
  have : (toFamily2 (d := d) F) ∘ (X : multiDegreeSupport s N d → U s N d) = fun α => F.coeff α.1 := funext fun α => eval_X_eq_coeff F α
  rw [this]
  exact ((k.linearSubst4 s N A F).2.2.2.1 d hF).2.2.2

theorem universalForm_isMultihomogeneous (k : FormLaws) : IsMultihomogeneous d (universalForm2 s N d) :=
  ((k.linearSubst4 s N (U s N d) 0).2.2.2.2.1 d (X : multiDegreeSupport s N d → U s N d)).1

theorem representative_map (k : FormLaws) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : MultiForm s N A)
    (β : multiDegreeIndex s N d) : components3 d (map f F) β = map f (components3 d F β) := by
  obtain ⟨e, -, he⟩ := (k.components3 s N d).1
  ext α
  rw [he, coeff_map, coeff_map, he]

theorem mapFamily_equations_comm (k : FormLaws) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : MultiForm s N A) :
    quarterMin f (jacobianMinorSystem c d F) = jacobianMinorSystem c d (map f F) := by
  have ht : components3 d (map f F) = quarterMin f (components3 d F) := funext fun β => representative_map k f F β
  funext j
  rcases j with β | p
  · exact (representative_map k f F β).symm
  · show map f (jacobianMinor (components3 d F) p.1 p.2) = jacobianMinor (components3 d (map f F)) p.1 p.2
    rw [ht, ((k.gen N A (multiDegreeIndex s N d) (components3 d F)).2.2.2 B f).2.1 c p.1 p.2]

theorem jacobianMinorSystem_eq_specialize_universal (k : FormLaws) {A : Type} [CommRing A] (F : MultiForm s N A) (hF : IsMultihomogeneous d F) :
    jacobianMinorSystem c d F = quarterMin (toFamily2 F) (jacobianMinorSystem c d (universalForm2 s N d)) := by
  rw [mapFamily_equations_comm k, map_specialize_universalForm k F hF]

theorem on_equations_iff (k : FormLaws) {A K : Type} [CommRing A] [Field K] (φ : A →+* K) (F : MultiForm s N A) (x : Fin N → K) :
    On2 (gen (jacobianMinorSystem c d F)) φ x ↔ On2 (gen (components3 d F)) φ x ∧ ∀ (ι : Fin c → multiDegreeIndex s N d) (κ : Fin c → Fin N), eval₂ φ x (jacobianMinor (components3 d F) ι κ) = 0 := by
  rw [((k.gen N A (J s N c d) (jacobianMinorSystem c d F)).1 K φ x).1, ((k.gen N A (multiDegreeIndex s N d) (components3 d F)).1 K φ x).1]
  simp only [jacobianMinorSystem, Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, and_assoc]

theorem universal_on_iff (k : FormLaws) {A K : Type} [CommRing A] [Field K] (φ : A →+* K) (F : MultiForm s N A) (hF : IsMultihomogeneous d F)
    (x : Fin N → K) : On2 (gen (jacobianMinorSystem c d (universalForm2 s N d))) (φ.comp (toFamily2 F)) x ↔ On2 (gen (jacobianMinorSystem c d F)) φ x := by
  rw [((k.gen N (U s N d) (J s N c d) (jacobianMinorSystem c d (universalForm2 s N d))).1 K (φ.comp (toFamily2 F)) x).1,
    ((k.gen N A (J s N c d) (jacobianMinorSystem c d F)).1 K φ x).1, jacobianMinorSystem_eq_specialize_universal k F hF]
  simp only [quarterMin, eval₂_map]

theorem specialize_jacobian_det (k : FormLaws) {A : Type} [CommRing A] (F : MultiForm s N A) (hF : IsMultihomogeneous d F)
    (I : Fin N × Fin N → CoordIndex s N →₀ ℕ) : toFamily2 F (jacobianCoeffMatrix I (universalForm2 s N d)).det = (jacobianCoeffMatrix I F).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply,
    ← ((k.linearSubst4 s N (U s N d) (universalForm2 s N d)).2.2.2.2.2.1 A (toFamily2 F)).2.2.1 I, map_specialize_universalForm k F hF]

theorem coeffEval_rename {A : Type} [CommRing A] (F : MultiForm s N A) (w : U s N d) :
    coeffEval F (rename Subtype.val w) = toFamily2 F w := by
  simp only [coeffEval, toFamily2, coe_eval₂Hom, eval₂_rename]
  rfl

def nonsaturatingScalars (s N c d : ℕ) : Set (U s N d) :=
  {u | u ≠ 0 ∧ ∃ e : ℕ, ∀ l : Fin N, (C u : Poly2 N (U s N d)) * X l ^ e ∈ gen (jacobianMinorSystem c d (universalForm2 s N d))}

theorem mem_chartDenominators_iff {u : U s N d} : u ∈ nonsaturatingScalars s N c d ↔
    u ≠ 0 ∧ ∃ e : ℕ, ∀ l : Fin N, (C u : Poly2 N (U s N d)) * X l ^ e ∈ gen (jacobianMinorSystem c d (universalForm2 s N d)) := Iff.rfl

def universalMinorDets (s N d : ℕ) : Set (U s N d) := {u | ∃ I, (jacobianCoeffMatrix I (universalForm2 s N d)).det = u}

theorem mem_minorDets_iff {u : U s N d} : u ∈ universalMinorDets s N d ↔ ∃ I, (jacobianCoeffMatrix I (universalForm2 s N d)).det = u := Iff.rfl

theorem exists_finset_span_eq (S : Set (U s N d)) : ∃ T : Finset (U s N d), ↑T ⊆ S ∧ Ideal.span S = Ideal.span (T : Set _) := by
  obtain ⟨T, hT, h⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1
    (IsNoetherian.noetherian (Submodule.span (U s N d) S))
  exact ⟨T, hT, h⟩

theorem exists_mem_span_ne_zero {A K : Type} [CommRing A] [Field K] (ρ : A →+* K) {S : Set A} {T : Finset A}
    (h : Ideal.span S = Ideal.span (T : Set A)) {u : A} (hu : u ∈ S) (hρ : ρ u ≠ 0) : ∃ t ∈ T, ρ t ≠ 0 := by
  by_contra hc
  push Not at hc
  have hle : Ideal.span (T : Set A) ≤ RingHom.ker ρ := Ideal.span_le.2 fun t ht => RingHom.mem_ker.2 (hc t ht)
  have hu' : u ∈ Ideal.span (T : Set A) := by rw [← h]; exact Ideal.subset_span hu
  exact hρ (RingHom.mem_ker.1 (hle hu'))

abbrev ChartTangentPair (leftSet3 rightSet3 : Finset (U s N d)) : Type := {x // x ∈ leftSet3} × {x // x ∈ rightSet3}

def HasPolynomialGrowth4 (s N : ℕ) (f : MultiForm s N ℂ → (Fin N → ℂ) → ℂ) : Prop :=
  ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ (F : MultiForm s N ℂ) (R : ℝ) (x : Fin N → ℂ), 1 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) →
    (∀ i, ‖x i‖ ≤ 1) → ‖f F x‖ ≤ C * R ^ D

theorem HasPolynomialGrowth4.mono {C C' R : ℝ} {D D' : ℕ} (hR : 1 ≤ R) (hC : 0 ≤ C) (hC' : C ≤ C') (hD : D ≤ D') :
    C * R ^ D ≤ C' * R ^ D' :=
  mul_le_mul hC' (pow_le_pow_right₀ hR hD) (pow_nonneg (zero_le_one.trans hR) _) (hC.trans hC')

theorem HasPolynomialGrowth4.add {f g : MultiForm s N ℂ → (Fin N → ℂ) → ℂ} (hf : HasPolynomialGrowth4 s N f) (hg : HasPolynomialGrowth4 s N g) :
    HasPolynomialGrowth4 s N fun F x => f F x + g F x := by
  obtain ⟨C, D, hC, h⟩ := hf
  obtain ⟨C', D', hC', h'⟩ := hg
  refine ⟨C + C', D + D', add_nonneg hC hC', fun F R x hR hF hx => ?_⟩
  calc ‖f F x + g F x‖ ≤ ‖f F x‖ + ‖g F x‖ := norm_add_le _ _
    _ ≤ C * R ^ D + C' * R ^ D' := add_le_add (h F R x hR hF hx) (h' F R x hR hF hx)
    _ ≤ C * R ^ (D + D') + C' * R ^ (D + D') :=
      add_le_add (HasPolynomialGrowth4.mono hR hC le_rfl (Nat.le_add_right _ _)) (HasPolynomialGrowth4.mono hR hC' le_rfl (Nat.le_add_left _ _))
    _ = (C + C') * R ^ (D + D') := by ring

theorem HasPolynomialGrowth4.mul {f g : MultiForm s N ℂ → (Fin N → ℂ) → ℂ} (hf : HasPolynomialGrowth4 s N f) (hg : HasPolynomialGrowth4 s N g) :
    HasPolynomialGrowth4 s N fun F x => f F x * g F x := by
  obtain ⟨C, D, hC, h⟩ := hf
  obtain ⟨C', D', hC', h'⟩ := hg
  refine ⟨C * C', D + D', mul_nonneg hC hC', fun F R x hR hF hx => ?_⟩
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h F R x hR hF hx) (h' F R x hR hF hx) (norm_nonneg _)
    (mul_nonneg hC (pow_nonneg (zero_le_one.trans hR) _))

theorem HasPolynomialGrowth4.const (a : ℂ) : HasPolynomialGrowth4 s N fun _ _ => a := ⟨‖a‖, 0, norm_nonneg _, fun F R x _ _ _ => by simp⟩

theorem HasPolynomialGrowth4.coeff (α : CoordIndex s N →₀ ℕ) : HasPolynomialGrowth4 s N fun F _ => F.coeff α :=
  ⟨1, 1, zero_le_one, fun F R x _ hF _ => by simpa using hF α⟩

theorem HasPolynomialGrowth4.coordinate11 (i : Fin N) : HasPolynomialGrowth4 s N fun _ x => x i := ⟨1, 0, zero_le_one, fun F R x _ _ hx => by simpa using hx i⟩

theorem HasPolynomialGrowth4.spec (w : U s N d) : HasPolynomialGrowth4 s N fun F _ => toFamily2 F w := by
  induction w using MvPolynomial.induction_on
  next a => simpa [toFamily2] using HasPolynomialGrowth4.const (s := s) (N := N) (a : ℂ)
  next p q hp hq => simpa only [map_add] using hp.add hq
  next p α hp => simpa only [map_mul, eval_X_eq_coeff] using hp.mul (HasPolynomialGrowth4.coeff α.1)

theorem HasPolynomialGrowth4.ev (q : Poly2 N (U s N d)) : HasPolynomialGrowth4 s N fun F x => eval x (map (Specialization14.toFamily2 F) q) := by
  induction q using MvPolynomial.induction_on
  next a => simpa only [map_C, eval_C] using HasPolynomialGrowth4.spec a
  next p q hp hq => simpa only [map_add] using hp.add hq
  next p i hp => simpa only [map_mul, map_X, eval_X] using hp.mul (HasPolynomialGrowth4.coordinate11 i)

theorem HasPolynomialGrowth4.uniform_of_finite {ι : Type} [Fintype ι] (f : ι → MultiForm s N ℂ → (Fin N → ℂ) → ℂ) (h : ∀ i, HasPolynomialGrowth4 s N (f i)) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ i F R x, 1 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) → (∀ j, ‖x j‖ ≤ 1) →
      ‖f i F x‖ ≤ C * R ^ D := by
  choose C D hC h using h
  refine ⟨∑ i, C i, ∑ i, D i, Finset.sum_nonneg fun i _ => hC i, fun i F R x hR hF hx =>
    (h i F R x hR hF hx).trans (HasPolynomialGrowth4.mono hR (hC i) (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))
      (Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ i)))⟩

end ProjectiveVarieties2.Specialization14

namespace ProjectiveVarieties2

open Specialization14

theorem elimination_exists : FormLaws → EliminationExists := by
  intro k s N c d
  obtain ⟨leftSet3, hFinA, hChartSpec5⟩ := exists_finset_span_eq (nonsaturatingScalars s N c d)
  obtain ⟨rightSet3, hFinB, residueClass2⟩ := exists_finset_span_eq (universalMinorDets s N d)
  have good : ∀ (L : Type) [Field L] (O : ValuationSubring L) (F : MultiForm s N L), IsMultihomogeneous d F →
      (GoodReduction3 c d O F ↔ (∀ α, F.coeff α ∈ O) ∧ ∃ p : ChartTangentPair leftSet3 rightSet3, O.valuation (toFamily2 F (p.1.1 * p.2.1)) = 1) := by
    intro L _ O F hF
    constructor
    · rintro ⟨F₀, rfl, hR, I, hI⟩
      have h₀ : IsMultihomogeneous d F₀ := by
        have := hF
        rwa [IsMultihomogeneous, support_map_of_injective F₀ (f := O.subtype) fun a b h => Subtype.ext h] at this
      refine ⟨fun α => by rw [coeff_map]; exact (F₀.coeff α).2, ?_⟩
      have hd : ∀ j, (jacobianMinorSystem c d (universalForm2 s N d) j).IsHomogeneous
          (Sum.elim (fun _ => d) (fun _ => c * (d - 1)) j : ℕ) := by
        rintro (β | ⟨ι, κ⟩)
        · exact ((k.components3 s N d).2 (U s N d) (universalForm2 s N d) (universalForm_isMultihomogeneous k)).1 β
        · exact (k.gen N (U s N d) (multiDegreeIndex s N d) (components3 d (universalForm2 s N d))).2.2.1 d c
            ((k.components3 s N d).2 (U s N d) (universalForm2 s N d) (universalForm_isMultihomogeneous k)).1 ι κ
      obtain ⟨u, m, hu, hm⟩ := k.hSolutions N (U s N d) (J s N c d) (IsLocalRing.ResidueField O)
        (jacobianMinorSystem c d (universalForm2 s N d)) (Sum.elim (fun _ => d) (fun _ => c * (d - 1)))
        ((IsLocalRing.residue O).comp (toFamily2 F₀)) hd (by
          intro K _ ψ x hx
          have hx' := (on_equations_iff k _ F₀ x).1 ((universal_on_iff k (ψ.comp (IsLocalRing.residue O)) F₀ h₀ x).1 hx)
          obtain ⟨ι, κ, hRProp⟩ := hR K _ x hx'.1
          exact hRProp (hx'.2 ι κ))
      obtain ⟨ta, hta, hTaProp⟩ := exists_mem_span_ne_zero ((IsLocalRing.residue O).comp (toFamily2 F₀)) hChartSpec5
        (mem_chartDenominators_iff.2 ⟨by rintro rfl; exact hu (map_zero _), m, hm⟩) hu
      obtain ⟨tb, htb2, htb'⟩ := exists_mem_span_ne_zero ((IsLocalRing.residue O).comp (toFamily2 F₀)) residueClass2 (mem_minorDets_iff.2 ⟨I, rfl⟩) (by
        rw [RingHom.comp_apply, specialize_jacobian_det k F₀ h₀, IsLocalRing.residue_ne_zero_iff_isUnit]
        exact hI)
      refine ⟨(⟨ta, hta⟩, ⟨tb, htb2⟩), ?_⟩
      show O.valuation (toFamily2 (map O.subtype F₀) (ta * tb)) = 1
      rw [minorPolynomial_map, RingHom.comp_apply]
      refine (O.valuation_eq_one_iff (toFamily2 F₀ (ta * tb))).1 ?_
      rw [map_mul]
      exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 hTaProp).mul
        ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 htb')
    · rintro ⟨hO, ⟨⟨ta, hta⟩, ⟨tb, htb2⟩⟩, hRest⟩
      have hv' : O.valuation (toFamily2 F (ta * tb)) = 1 := hRest
      obtain ⟨-, m, hm⟩ := mem_chartDenominators_iff.1 (hFinA hta)
      obtain ⟨I, rfl⟩ := mem_minorDets_iff.1 (hFinB htb2)
      obtain ⟨F₀, hF₀, h₀⟩ : ∃ F₀ : MultiForm s N O, map O.subtype F₀ = F ∧ IsMultihomogeneous d F₀ :=
        ⟨ofCoeffs2 (d := d) fun α => ⟨F.coeff α.1, hO α.1⟩, by
          rw [map_ofCoeffs]
          exact ((k.linearSubst4 s N L F).2.2.2.1 d hF).2.2.2, ((k.linearSubst4 s N O 0).2.2.2.2.1 d _).1⟩
      subst hF₀
      rw [minorPolynomial_map, RingHom.comp_apply] at hv'
      have hu := (O.valuation_eq_one_iff (toFamily2 F₀ (ta * (jacobianCoeffMatrix I (universalForm2 s N d)).det))).2 hv'
      rw [map_mul] at hu
      unfold GoodReduction3 MinorsNonvanishing
      refine ⟨F₀, rfl, fun K _ φ x hx => ?_, I, ?_⟩
      · by_contra hc
        push Not at hc
        have hMem := (universal_on_iff k φ F₀ h₀ x).2 ((on_equations_iff k φ F₀ x).2 ⟨hx, hc⟩)
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.1
        have h1 := hMem.2 _ (hm i)
        simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, RingHom.comp_apply] at h1
        exact mul_ne_zero ((isUnit_of_mul_isUnit_left hu).map φ).ne_zero (pow_ne_zero m hi) h1
      · rw [← specialize_jacobian_det k F₀ h₀]
        exact isUnit_of_mul_isUnit_right hu
  have arch : ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ (p : ChartTangentPair leftSet3 rightSet3) (F : MultiForm s N ℂ) (R : ℝ), IsMultihomogeneous d F → 1 ≤ R →
      (∀ α, ‖F.coeff α‖ ≤ R) → ∀ x ∈ vanishingLocus2 (components3 d F), ‖x‖ = 1 → ∃ (ι : Fin c → multiDegreeIndex s N d) (κ : Fin c → Fin N),
        ‖toFamily2 F (p.1.1 * p.2.1)‖ ≤ B * R ^ e * ‖eval x (jacobianMinor (components3 d F) ι κ)‖ := by
    have hPProp : ∀ p : ChartTangentPair leftSet3 rightSet3, p.1.1 ≠ 0 ∧ ∃ m, ∀ l : Fin N,
        (C p.1.1 : Poly2 N (U s N d)) * X l ^ m ∈ gen (jacobianMinorSystem c d (universalForm2 s N d)) := fun p => mem_chartDenominators_iff.1 (hFinA p.1.2)
    choose hRProp m hm using hPProp
    choose q hq using fun (p : ChartTangentPair leftSet3 rightSet3) (i : Fin N) => Ideal.mem_span_range_iff_exists_fun.1 (hm p i)
    obtain ⟨C₁, D₁, hC₁, h₁⟩ := HasPolynomialGrowth4.uniform_of_finite (ι := ChartTangentPair leftSet3 rightSet3 × Fin N × J s N c d)
      (fun t F x => eval x (map (toFamily2 F) (q t.1 t.2.1 t.2.2))) fun t => HasPolynomialGrowth4.ev (q t.1 t.2.1 t.2.2)
    obtain ⟨C₂, D₂, hC₂, h₂⟩ := HasPolynomialGrowth4.uniform_of_finite (ι := ChartTangentPair leftSet3 rightSet3) (fun p F _ => toFamily2 F p.2.1) fun p => HasPolynomialGrowth4.spec p.2.1
    have hK : 0 ≤ (Fintype.card (J s N c d) : ℝ) * C₁ * C₂ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₁) hC₂
    refine ⟨Fintype.card (J s N c d) * C₁ * C₂ + 1, D₁ + D₂, by linarith, fun p F R hF hR hc x hx hx1 => ?_⟩
    have hRNonneg : 0 ≤ R := zero_le_one.trans hR
    have hx' : ∀ j, ‖x j‖ ≤ 1 := fun j => (norm_le_pi_norm x j).trans hx1.le
    obtain ⟨i, hi⟩ : ∃ i, 1 ≤ ‖x i‖ := by
      by_contra h
      push Not at h
      exact absurd hx1 (ne_of_lt ((pi_norm_lt_iff zero_lt_one).2 h))
    have key : toFamily2 F p.1.1 * x i ^ m p = ∑ j, eval x (map (toFamily2 F) (q p i j)) * eval x (jacobianMinorSystem c d F j) := by
      have := congrArg (fun w => eval x (map (toFamily2 F) w)) (hq p i)
      simp only [map_sum, map_mul, map_C, map_pow, map_X, eval_C, eval_X] at this
      rw [← this, jacobianMinorSystem_eq_specialize_universal k F hF]
      rfl
    rcases isEmpty_or_nonempty ((Fin c → multiDegreeIndex s N d) × (Fin c → Fin N)) with hE | hE
    · exfalso
      have : IsEmpty (J s N c d) :=
        ⟨fun j => j.elim (fun β => hE.false (fun _ => β, fun _ => i)) hE.false⟩
      have h0 := hq p i
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0
      rw [C_mul_X_pow_eq_monomial] at h0
      exact hRProp p (monomial_eq_zero.1 h0.symm)
    · obtain ⟨π, hπ⟩ := Finite.exists_max
        fun π : (Fin c → multiDegreeIndex s N d) × (Fin c → Fin N) => ‖eval x (jacobianMinor (components3 d F) π.1 π.2)‖
      refine ⟨π.1, π.2, ?_⟩
      have hG : ∀ j, ‖eval x (jacobianMinorSystem c d F j)‖ ≤ ‖eval x (jacobianMinor (components3 d F) π.1 π.2)‖ := by
        rintro (β | π')
        · have h0 : eval x (jacobianMinorSystem c d F (Sum.inl β)) = 0 := hx.2 β
          rw [h0, norm_zero]
          exact norm_nonneg _
        · exact hπ π'
      have ha : ‖toFamily2 F p.1.1‖ ≤ Fintype.card (J s N c d) * C₁ * R ^ D₁ *
          ‖eval x (jacobianMinor (components3 d F) π.1 π.2)‖ := by
        calc ‖toFamily2 F p.1.1‖ ≤ ‖toFamily2 F p.1.1‖ * ‖x i‖ ^ m p := le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hi)
          _ = ‖∑ j, eval x (map (toFamily2 F) (q p i j)) * eval x (jacobianMinorSystem c d F j)‖ := by rw [← key, norm_mul, norm_pow]
          _ ≤ ∑ j, ‖eval x (map (toFamily2 F) (q p i j))‖ * ‖eval x (jacobianMinorSystem c d F j)‖ :=
            (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
          _ ≤ ∑ _j : J s N c d, C₁ * R ^ D₁ * ‖eval x (jacobianMinor (components3 d F) π.1 π.2)‖ :=
            Finset.sum_le_sum fun j _ => mul_le_mul (h₁ (p, i, j) F R x hR hc hx') (hG j) (norm_nonneg _)
              (mul_nonneg hC₁ (pow_nonneg hRNonneg _))
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      have hb := h₂ p F R x hR hc hx'
      rw [map_mul, norm_mul]
      calc ‖toFamily2 F p.1.1‖ * ‖toFamily2 F p.2.1‖ ≤ (Fintype.card (J s N c d) * C₁ * R ^ D₁ *
            ‖eval x (jacobianMinor (components3 d F) π.1 π.2)‖) * (C₂ * R ^ D₂) :=
            mul_le_mul ha hb (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₁)
              (pow_nonneg hRNonneg _)) (norm_nonneg _))
        _ = Fintype.card (J s N c d) * C₁ * C₂ * R ^ (D₁ + D₂) * ‖eval x (jacobianMinor (components3 d F) π.1 π.2)‖ := by ring
        _ ≤ (Fintype.card (J s N c d) * C₁ * C₂ + 1) * R ^ (D₁ + D₂) * ‖eval x (jacobianMinor (components3 d F) π.1 π.2)‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hRNonneg _))
              (norm_nonneg _)
  refine ⟨⟨Fintype.card (ChartTangentPair leftSet3 rightSet3),
    fun l => rename Subtype.val (((Fintype.equivFin _).symm l).1.1 * ((Fintype.equivFin _).symm l).2.1),
    fun L _ O F hF => ?_, ?_⟩⟩
  · rw [good L O F hF]
    simp only [coeffEval_rename]
    refine and_congr Iff.rfl ⟨fun ⟨p, hp⟩ => ⟨Fintype.equivFin _ p, by simpa using hp⟩, fun ⟨l, hl⟩ => ⟨_, hl⟩⟩
  · obtain ⟨B, e, hB, h⟩ := arch
    exact ⟨B, e, hB, fun l F R hF hR hc x hx hx1 => by
      simpa only [coeffEval_rename] using h ((Fintype.equivFin _).symm l) F R hF hR hc x hx hx1⟩

end ProjectiveVarieties2
