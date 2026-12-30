import ZilberPink.Siegel.HeightBound.EquationStatements
import ZilberPink.Siegel.AuxiliaryFunction.Steps.Part05
import ZilberPink.Siegel.ThetaHeightComparison.LocalLemmas

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.IntegralClosureSpecialisation
open SiegelZilberPink.ScaleAuxiliaryFunction MvPolynomial Filter Topology

variable {σ L : Type} [Field L] [CharZero L] {T : σ → L}

def jQ (T : σ → L) : MvPolynomial σ ℚ →+* L := (aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom

@[simp] theorem jQ_apply_X (i : σ) : jQ T (X i) = T i := by simp [jQ]

@[simp] theorem jQ_apply_C (q : ℚ) : jQ T (C q) = q := by simp [jQ]

theorem ratEval_mem_subring {S : Type} [SetLike S L] [SubringClass S L] (A : S) (h1 : ∀ i, T i ∈ A) (h2 : ∀ q : ℚ, (q : L) ∈ A)
    (f : MvPolynomial σ ℚ) : jQ T f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C q => rw [jQ_apply_C]; exact h2 q
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, jQ_apply_X]; exact mul_mem hp (h1 i)

theorem mem_ratIntegralClosure_iff {a : L} : a ∈ IntegralClosureRat T ↔ (jQ T).IsIntegralElem a := by
  rw [mem_integralClosureRat, int_iff]
  exact forall_congr' fun O => ⟨fun h hx => h (fun i => by simpa using hx (X i)) fun q => by simpa using hx (C q),
    fun h h1 h2 => h (ratEval_mem_subring O h1 h2)⟩

theorem hom_ext {R : Type} [CommRing R] {f g : MvPolynomial σ ℚ →+* R} (h : ∀ i, f (X i) = g (X i)) : f = g :=
  ringHom_ext' (RingHom.ext_rat _ _) h

theorem int_of_comp {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {f : R →+* A} {i : A →+* B}
    (hi : Function.Injective i) {a : A} (h : (i.comp f).IsIntegralElem (i a)) : f.IsIntegralElem a := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨p, hp, hi (by rw [Polynomial.hom_eval₂, e, map_zero])⟩

theorem int_map {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {f : R →+* A} (i : A →+* B)
    {a : A} (h : f.IsIntegralElem a) : (i.comp f).IsIntegralElem (i a) := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨p, hp, by rw [← Polynomial.hom_eval₂, e, map_zero]⟩

def jA (T : σ → L) : MvPolynomial σ ℚ →+* IntegralClosureRat T := (jQ T).codRestrict _ (ratEval_mem_subring _ (apply_mem_integralClosureRat T) (ratCast_mem_integralClosureRat T))

theorem jA_isIntegral : (jA T).IsIntegral := fun a =>
  int_of_comp (i := (IntegralClosureRat T).subtype) Subtype.val_injective (mem_ratIntegralClosure_iff.1 a.2)

theorem ringHom_comp_eq_ratEval {F : Type} [Field F] [CharZero F] (φ : IntegralClosureRat T →+* F) :
    φ.comp (jA T) = jQ fun i => val φ (T i) :=
  hom_ext fun i => by
    rw [jQ_apply_X, val_of φ (apply_mem_integralClosureRat T i)]
    exact congrArg φ (Subtype.ext (jQ_apply_X i))

theorem val_ratEval {F : Type} [Field F] [CharZero F] (φ : IntegralClosureRat T →+* F) (f : MvPolynomial σ ℚ) :
    val φ (jQ T f) = jQ (fun i => val φ (T i)) f := by
  rw [← ringHom_comp_eq_ratEval]; exact val_of φ (jA T f).2

theorem root_val {F : Type} [Field F] [CharZero F] (φ : IntegralClosureRat T →+* F) {a : L} (ha : a ∈ IntegralClosureRat T)
    {p : Polynomial (MvPolynomial σ ℚ)} (h : p.eval₂ (jQ T) a = 0) :
    p.eval₂ (jQ fun i => val φ (T i)) (val φ a) = 0 := by
  have : p.eval₂ (jA T) ⟨a, ha⟩ = 0 := Subtype.ext ((Polynomial.hom_eval₂ p (jA T) (IntegralClosureRat T).subtype _).trans h)
  rw [← ringHom_comp_eq_ratEval, val_of φ ha, ← Polynomial.hom_eval₂, this, map_zero]

theorem mem_ratIntegralClosure_of_isAlgebraic {a : L} (h : IsAlgebraic ℚ a) : a ∈ IntegralClosureRat T := by
  obtain ⟨p, hp, e⟩ := h.isIntegral
  exact root_mem_integralClosure (hp.map (algebraMap ℚ L)) (fun k => by rw [Polynomial.coeff_map]; exact ratCast_mem_integralClosureRat T _)
    (by rwa [Polynomial.eval_map])

theorem inj_of_int {R B C : Type} [CommRing R] [Nontrivial R] [CommRing B] [IsDomain B] [CommRing C] {j : R →+* B}
    (hj : j.IsIntegral) (e : B →+* C) (h : Function.Injective (e.comp j)) : Function.Injective e := by
  letI := j.toAlgebra
  haveI : Algebra.IsIntegral R B := ⟨hj⟩
  rw [RingHom.injective_iff_ker_eq_bot] at h ⊢
  exact Ideal.eq_bot_of_comap_eq_bot (R := R) h

theorem exists_ext {F : Type} [Field F] [CharZero F] (hT : IsTranscendenceBasis ℚ T) (φ : IntegralClosureRat T →+* F)
    (hφ : AlgebraicIndependent ℚ fun i => val φ (T i)) : ∃ j : L →+* F, ∀ a ∈ IntegralClosureRat T, j a = val φ a := by
  have hinj : Function.Injective φ := inj_of_int jA_isIntegral φ (by rw [ringHom_comp_eq_ratEval]; exact hφ)
  have hle : ∀ x : Algebra.adjoin ℚ (Set.range T), (x : L) ∈ IntegralClosureRat T := by
    rintro ⟨x, hx⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨f, rfl⟩ := hx
    exact (jA T f).2
  haveI : IsFractionRing (IntegralClosureRat T) L := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨y, hy, p, hp, e⟩ := (hT.isAlgebraic.1 z).exists_integral_multiple
    refine ⟨⟨y • z, root_mem_integralClosure (hp.map (algebraMap _ L)) (fun k => by rw [Polynomial.coeff_map]; exact hle _)
      (by rwa [Polynomial.eval_map])⟩, ⟨y, hle y⟩, ?_⟩
    have hy' : (y : L) ≠ 0 := fun h => hy (Subtype.ext h)
    show z = (y : L) * z / y
    field_simp
  exact ⟨IsFractionRing.lift hinj, fun a ha => by
    rw [val_of φ ha]; exact IsFractionRing.lift_algebraMap hinj ⟨a, ha⟩⟩

theorem exists_lift_hom {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (j : A →+* C)
    (hj : Function.Injective j) (e : B →+* C) (h : ∀ b, ∃ a, j a = e b) : ∃ ι : B →+* A, ∀ b, j (ι b) = e b := by
  choose f hf using h
  exact ⟨⟨⟨⟨f, hj (by simp [hf])⟩, fun a b => hj (by simp [hf])⟩, hj (by simp [hf]), fun a b => hj (by simp [hf])⟩, hf⟩

variable [IsAlgClosed L]

theorem root_lift {F : Type} [Field F] (j : L →+* F) {x : F} (h : (j.comp (jQ T)).IsIntegralElem x) :
    ∃ a ∈ IntegralClosureRat T, j a = x := by
  obtain ⟨p, hp, e⟩ := id h
  obtain ⟨a, rfl⟩ := (IsAlgClosed.splits (p.map (jQ T))).mem_range_of_isRoot (hp.map _).ne_zero (i := j) (x := x)
    (by rwa [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map])
  exact ⟨a, mem_ratIntegralClosure_iff.2 (int_of_comp j.injective h), rfl⟩

theorem exists_aut {F : Type} [Field F] (hT : IsTranscendenceBasis ℚ T) (j j' : L →+* F)
    (h : ∀ i, j' (T i) = j (T i)) : ∃ g : L ≃ₐ[K0 T] L, ∀ a, j (g a) = j' a := by
  haveI := hT.isAlgebraic_field
  have hK : j'.comp (algebraMap (K0 T) L) = j.comp (algebraMap (K0 T) L) := by
    ext ⟨b, hb⟩
    show j' b = j b
    induction hb using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
    | algebraMap q => exact DFunLike.congr_fun (RingHom.ext_rat (j'.comp (algebraMap ℚ L)) (j.comp (algebraMap ℚ L))) q
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  obtain ⟨ι, hι⟩ := exists_lift_hom j j.injective j' fun b => by
    obtain ⟨p, hp, e⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := K0 T) b).isIntegral
    exact (IsAlgClosed.splits (p.map (algebraMap (K0 T) L))).mem_range_of_isRoot (hp.map _).ne_zero
      (by rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map, ← hK, ← Polynomial.hom_eval₂, e, map_zero])
  let ι' : L →ₐ[K0 T] L := { ι with commutes' := fun b => j.injective ((hι _).trans (DFunLike.congr_fun hK b)) }
  exact ⟨AlgEquiv.ofBijective ι' (Algebra.IsAlgebraic.algHom_bijective ι'), hι⟩

theorem exists_integralClosure_hom_val_eq (hE : IntegralHomExtension₂) {𝒜 : Type} [CommRing 𝒜] [IsDomain 𝒜] (hT : AlgebraicIndependent ℚ T)
    (jw : MvPolynomial σ ℚ →+* 𝒜) (e₀ : 𝒜 →+* ℂ) (j : L →+* ℂ) (hj : e₀.comp jw = j.comp (jQ T)) :
    (∀ b, jw.IsIntegralElem b → ∃ a ∈ IntegralClosureRat T, j a = e₀ b) ∧ ∀ e : 𝒜 →+* ℂ, ∃ ψ : IntegralClosureRat T →+* ℂ,
      ∀ b, jw.IsIntegralElem b → ∀ a, j a = e₀ b → val ψ a = e b := by
  have h1 : ∀ b, jw.IsIntegralElem b → ∃ a ∈ IntegralClosureRat T, j a = e₀ b := fun b hb => root_lift j (hj ▸ int_map e₀ hb)
  refine ⟨h1, fun e => ?_⟩
  letI := jw.toAlgebra
  let B := (integralClosure (MvPolynomial σ ℚ) 𝒜).toSubring
  let jB : MvPolynomial σ ℚ →+* B := jw.codRestrict B fun f => jw.isIntegralElem_map
  have hB : jB.IsIntegral := fun b => int_of_comp (i := B.subtype) Subtype.val_injective b.2
  have hinj : Function.Injective (e₀.comp B.subtype) := inj_of_int hB _ (by
    show Function.Injective (e₀.comp jw)
    rw [hj]; exact j.injective.comp hT)
  have hji : Function.Injective (j.comp (IntegralClosureRat T).subtype) := j.injective.comp Subtype.val_injective
  obtain ⟨ι, hι⟩ := exists_lift_hom _ hji (e₀.comp B.subtype) fun b =>
    let ⟨a, ha, e⟩ := h1 b b.2; ⟨⟨a, ha⟩, e⟩
  have hc : ι.comp jB = jA T := RingHom.ext fun f => hji ((hι _).trans (DFunLike.congr_fun hj f))
  obtain ⟨ψ, hψ⟩ := hE B (IntegralClosureRat T) ℂ ι (e.comp B.subtype) (RingHom.IsIntegral.tower_top jB ι (hc ▸ jA_isIntegral)) fun b hb => by
    have : b = 0 := hinj (by rw [← hι, RingHom.mem_ker.1 hb, map_zero, map_zero])
    rw [this]; exact zero_mem _
  refine ⟨ψ, fun b hb a ha => ?_⟩
  have : a = ι ⟨b, hb⟩ := j.injective (ha.trans (hι ⟨b, hb⟩).symm)
  rw [this, val_of ψ (ι ⟨b, hb⟩).2]
  exact DFunLike.congr_fun hψ ⟨b, hb⟩

theorem int_of_quartic {R 𝒜 ι κ : Type} [CommRing R] [CommRing 𝒜] [IsDomain 𝒜] [Fintype κ] (jw : R →+* 𝒜)
    (u : ι → 𝒜) (hf : (Set.range u).Finite)
    (h : ∀ a, ∃ (c : κ → 𝒜) (b : κ → ι), (∀ m, jw.IsIntegralElem (c m)) ∧ u a ^ 4 = ∑ m, c m * u (b m)) (a : ι) :
    jw.IsIntegralElem (u a) := by
  let i := algebraMap 𝒜 (FractionRing 𝒜)
  refine int_of_comp (i := i) (IsFractionRing.injective _ _) ((int_iff _).2 fun O hO => ?_)
  obtain ⟨_, ⟨a₀, rfl⟩, hm⟩ := Set.exists_max_image _ (fun x => O.valuation (i x)) hf ⟨_, a, rfl⟩
  refine (O.valuation_le_one_iff _).1 ((hm _ ⟨a, rfl⟩).trans (not_lt.1 fun hlt => ?_))
  obtain ⟨c, b, hc, e⟩ := h a₀
  have h1 : O.valuation (i (u a₀)) ^ 4 ≤ O.valuation (i (u a₀)) ^ 1 := by
    rw [← map_pow, ← map_pow, e, map_sum, pow_one]
    refine O.valuation.map_sum_le fun m _ => ?_
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ((int_iff _).1 (int_map i (hc m)) O hO))).trans
      (hm _ ⟨_, rfl⟩)
  exact absurd h1 (not_le.2 (pow_lt_pow_right₀ hlt (by norm_num)))

end SiegelZilberPink.SiegelHeightBound.IntegralClosureSpecialisation
