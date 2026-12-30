import ZilberPink.Siegel.HeightBound.EquationStatements
import ZilberPink.Siegel.AuxiliaryFunction.Steps.Part05

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.HeightFractionEquations
open SiegelZilberPink.ScaleAuxiliaryFunction MvPolynomial Filter Topology

theorem trans_gen {K L R : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [IsAlgClosed L] [Algebra.IsAlgebraic K L] {j : R →+* L} {π : R} (hF : ScaleAuxiliaryFunction.Frac K j)
    (hπ : Prime π) (hn : ∀ n : ℕ, n ≠ 0 → ¬ π ∣ n) {O O' : ValuationSubring L} (KK : IntermediateField K L)
    [FiniteDimensional K KK] (hO : ScaleAuxiliaryFunction.Over j π O) (hO' : ScaleAuxiliaryFunction.Over j π O') :
    ∃ ι : KK →ₐ[K] L, ∀ a : KK, (a : L) ∈ O' ↔ ι a ∈ O := by
  classical
  obtain ⟨q, hq⟩ := hF.mem π
  have d := hO.disc hF hπ hn hq
  have d' := hO'.disc hF hπ hn hq
  by_contra hn
  have : ∀ ι : KK →ₐ[K] L, ∃ s : KK, (∀ σ : KK →ₐ[K] L, O.valuation (σ s) ≤ 1) ∧ O.valuation (ι s) < 1 ∧
      1 ≤ O'.valuation (s : L) := fun ι => by
    have : ∃ a : KK, O'.valuation (a : L) ≤ 1 ∧ ¬ O.valuation (ι a) ≤ 1 := by
      by_contra h
      have h1 : ∀ a : KK, O'.valuation (a : L) ≤ 1 → O.valuation (ι a) ≤ 1 := fun a l => by_contra fun l' => h ⟨a, l, l'⟩
      refine hn ⟨ι, fun a => ?_⟩
      rw [← O.valuation_le_one_iff, ← O'.valuation_le_one_iff]
      exact ⟨h1 a, (d.comap ι).incomp (d'.comap KK.val) h1⟩
    obtain ⟨a, h1, h2⟩ := this
    obtain ⟨m, hm⟩ := inv_shift (K := K) d.nat a
    refine ⟨_, fun σ => (em _).elim (fun l => ((hm σ).1 l).le) fun l => ((hm σ).2 l).le, (hm ι).2 h2, ?_⟩
    have h0 : (a : L) - m ≠ 0 := fun e => h2 (by
      have : a = m := Subtype.ext (by simpa using sub_eq_zero.1 e)
      rw [this, map_natCast]; exact v_nat_le _ m)
    have e : (((a - m)⁻¹ : KK) : L) = ((a : L) - m)⁻¹ := by simp
    rw [e, map_inv₀]
    exact (one_le_inv₀ (zero_lt_iff.2 (O'.valuation.ne_zero_iff.2 h0))).2 (O'.valuation.map_sub_le h1 (v_nat_le _ m))
  choose s s1 s2 s3 using this
  let x : KK := ∏ i, s i
  set N := (minpoly K (x : L)).natDegree
  have h1 : (x : L) ^ N / algebraMap K L q ∈ O' := mem_of_coeff (K := K) O' fun i =>
    hO.same hF hπ hO' (coeff_mem O.toSubring (fun g => by
      have l : O.valuation (ScaleAuxiliaryFunction.rs KK g x) < 1 := by
        simp only [x, map_prod]; exact v_prod_lt (fun k _ => s1 k _) (Finset.mem_univ _) (s2 _)
      have l2 := d.pow_le (a := g x) (Algebra.IsIntegral.isIntegral _) l (N := N) (by rw [minpoly.algEquiv_eq])
      refine (O.valuation_le_one_iff _).1 ?_
      rw [map_div₀, map_pow, g.commutes, map_div₀, map_pow]
      exact div_le_one_of_le₀ l2 zero_le) i)
  have h2 : 1 ≤ O'.valuation (x : L) := by
    simp only [x, IntermediateField.coe_prod, map_prod]; exact Finset.one_le_prod' fun i _ => s3 i
  rw [← O'.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ d'.pos] at h1
  exact absurd (((one_le_pow₀ h2).trans h1).trans_lt d'.lt) (lt_irrefl _)

theorem split0 {R : Type} [CommRing R] {n : ℕ} (x : MvPolynomial (Fin (n + 1)) R) :
    ∃ q r, x = X 0 * q + rename Fin.succ r := by
  induction x using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p p' hp hp' =>
    obtain ⟨q, r, rfl⟩ := hp
    obtain ⟨q', r', rfl⟩ := hp'
    exact ⟨q + q', r + r', by rw [map_add]; ring⟩
  | mul_X p i hp =>
    obtain ⟨q, r, rfl⟩ := hp
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨X 0 * q + rename Fin.succ r, 0, by rw [map_zero]; ring⟩
    · exact ⟨q * X i.succ, r * X i, by rw [map_mul, rename_X]; ring⟩
theorem not_dvd {R : Type} [CommRing R] {n : ℕ} {c : MvPolynomial (Fin n) R}
    (h : (X 0 : MvPolynomial (Fin (n + 1)) R) ∣ rename Fin.succ c) : c = 0 := by
  have := map_dvd (aeval (R := R) (Fin.cons 0 X : Fin (n + 1) → MvPolynomial (Fin n) R)) h
  rw [aeval_rename] at this
  simpa [Function.comp_def] using this

variable {n : ℕ} {L : Type} [Field L] [CharZero L] {T : Fin (n + 1) → L}
abbrev kk (L : Type) [Field L] [CharZero L] := algebraicClosure ℚ L
def j1 (T : Fin (n + 1) → L) : MvPolynomial (Fin (n + 1)) (kk L) →+* L :=
  (aeval T : MvPolynomial (Fin (n + 1)) (kk L) →ₐ[kk L] L).toRingHom
abbrev K1 (T : Fin (n + 1) → L) : IntermediateField (kk L) L := IntermediateField.adjoin (kk L) (Set.range T)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem over1 (hT : AlgebraicIndependent ℚ T) {O : ValuationSubring L} (h : ScaleAuxiliaryFunction.Over (intPolyEval T) (X 0) O) :
    ScaleAuxiliaryFunction.Over (j1 T) (X 0) O := by
  have hq : ∀ q : ℚ, (q : L) ∈ O := fun q =>
    mem_of_mul ((disc_valuation_of_over hT h).nat q.den q.den_ne_zero) (by
      rw [← Rat.cast_natCast, ← Rat.cast_mul, Rat.den_mul_eq_num, Rat.cast_intCast]; exact intCast_mem _ _)
  have hk : ∀ a : kk L, (a : L) ∈ O := fun a => by
    obtain ⟨p, hp, e⟩ := (mem_algebraicClosure_iff.1 a.2).isIntegral
    exact root_mem_O O (hp.map (algebraMap ℚ L)) (fun k => by rw [Polynomial.coeff_map]; exact hq _)
      (by rwa [Polynomial.eval_map])
  have jX : ∀ i, j1 T (X i) = T i := fun i => by simp [j1]
  have hm : ∀ x, j1 T x ∈ O := fun x => by
    induction x using MvPolynomial.induction_on with
    | C a => simpa [j1] using hk a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, jX]; exact mul_mem hp (by simpa using (h (X i)).1)
  have h0 : ∀ q, O.valuation (j1 T (X 0 * q)) < 1 := fun q => by
    have : O.valuation (T 0) < 1 := by simpa using (h (X 0)).2.2 dvd_rfl
    rw [map_mul, map_mul, jX]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hm q))).trans_lt this
  refine fun x => ⟨hm x, fun l => ?_, by rintro ⟨q, rfl⟩; exact h0 q⟩
  obtain ⟨q, r, rfl⟩ := split0 x
  have l' : O.valuation (j1 T (rename Fin.succ r)) < 1 := by
    have := O.valuation.map_sub_lt l (h0 q)
    rwa [map_add, add_sub_cancel_left] at this
  suffices r = 0 by simp [this]
  by_contra hr
  let ψ : MvPolynomial (Fin n) (kk L) →+* O :=
    ((j1 T).comp (rename Fin.succ).toRingHom).codRestrict O fun _ => hm _
  have : Algebra.IsAlgebraic ℤ (kk L) := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  have := Ideal.under_ne_bot_of_algebraic_mem (R := MvPolynomial (Fin n) ℤ)
    (I := (IsLocalRing.maximalIdeal O).comap ψ) hr ((O.valuation_lt_one_iff _).2 l') (Algebra.IsAlgebraic.isAlgebraic r)
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  refine c0 (not_dvd ((h _).2.1 ?_))
  have e : j1 T (rename Fin.succ (MvPolynomial.map (algebraMap ℤ (kk L)) c)) = intPolyEval T (rename Fin.succ c) := by
    rw [← map_rename]; exact aeval_map_algebraMap (kk L) T _
  rw [← e]
  exact (O.valuation_lt_one_iff _).1 hc

theorem isFractionField_of_algebraicIndependent (hT : AlgebraicIndependent ℚ T) : ScaleAuxiliaryFunction.Frac (K1 T) (j1 T) := by
  have hj : Function.Injective (j1 T) := hT.algebraicClosure
  refine ⟨hj, fun x => ⟨⟨j1 T x, (IntermediateField.mem_adjoin_range_iff _ _ _).2
    ⟨x, 1, by rw [map_one, div_one]; rfl⟩⟩, rfl⟩, fun b => ?_⟩
  obtain ⟨x, y, e⟩ := (IntermediateField.mem_adjoin_range_iff _ _ _).1 b.2
  by_cases hy : y = 0
  · refine ⟨0, 1, one_ne_zero, ?_⟩
    change (b : L) * _ = _
    simp [e, hy]
  · refine ⟨x, y, hy, ?_⟩
    change (b : L) * aeval T y = aeval T x
    rw [e]
    exact div_mul_cancel₀ _ fun e' => hy (hj (Eq.trans e' (map_zero (j1 T)).symm))
theorem K0_le {b : L} (h : b ∈ K0 T) : b ∈ K1 T :=
  (IntermediateField.adjoin_le_iff (T := (K1 T).toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q)).2
    (fun _ hx => IntermediateField.subset_adjoin (kk L) (Set.range T) hx) h
theorem alg_aut (σ : L ≃ₐ[K0 T] L) {a : L} (h : IsAlgebraic ℚ a) : IsAlgebraic ℚ (σ a) :=
  h.algHom (σ.restrictScalars ℚ).toAlgHom
theorem valuationOver_conjugatePlace {O : ValuationSubring L} (h : ScaleAuxiliaryFunction.Over (intPolyEval T) (X 0) O) (σ : L ≃ₐ[K0 T] L) :
    ScaleAuxiliaryFunction.Over (intPolyEval T) (X 0) (pl O σ) := fun x => by
  have e : σ (intPolyEval T x) = intPolyEval T x := σ.commutes ⟨_, aeval_mem _ (T_K0 T) x⟩
  have m : ∀ y, y ∈ pl O σ ↔ σ y ∈ O := fun _ => Iff.rfl
  refine ⟨(m _).2 (e.symm ▸ (h x).1), Iff.trans ?_ (h x).2⟩
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, m, map_inv₀, e]

theorem key [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) (E : IntermediateField (K0 T) L)
    [FiniteDimensional (K0 T) E] {O : ValuationSubring L} (hO : ScaleAuxiliaryFunction.Over (intPolyEval T) (X 0) O) (σ : L ≃ₐ[K0 T] L) :
    ∃ d : L ≃ₐ[K0 T] L, (∀ a, IsAlgebraic ℚ a → d a = σ a) ∧ ∀ (ι : E →ₐ[K0 T] L) a, d (ι a) ∈ O ↔ ι a ∈ O := by
  have := hT.isAlgebraic_field
  have : Algebra.IsAlgebraic (K1 T) L := ⟨fun x => by
    obtain ⟨p, hp, e⟩ := (Algebra.IsIntegral.isIntegral (R := K0 T) x)
    let f : K0 T →+* K1 T := (algebraMap (K0 T) L).codRestrict (K1 T) fun b => K0_le b.2
    exact IsIntegral.isAlgebraic ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map]; exact e⟩⟩
  let b := Module.finBasis (K0 T) E
  let S : Set L := Set.range fun p : (E →ₐ[K0 T] L) × Fin (Module.finrank (K0 T) E) => p.1 (b p.2)
  have : FiniteDimensional (K1 T) (IntermediateField.adjoin (K1 T) S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have mem : ∀ (ι : E →ₐ[K0 T] L) a, ι a ∈ IntermediateField.adjoin (K1 T) S := fun ι a => by
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ι.commutes]
    exact mul_mem ((IntermediateField.adjoin (K1 T) S).algebraMap_mem ⟨_, K0_le (b.repr a i).2⟩)
      (IntermediateField.subset_adjoin _ _ ⟨(ι, i), rfl⟩)
  obtain ⟨ι₁, h₁⟩ := trans_gen (isFractionField_of_algebraicIndependent hT.1) X_prime (fun m hm d => by
    have := map_dvd constantCoeff d
    simp at this; exact hm this) (IntermediateField.adjoin (K1 T) S) (over1 hT.1 (valuationOver_conjugatePlace hO σ)) (over1 hT.1 hO)
  obtain ⟨g₀, hg⟩ := lift_aut _ ι₁
  let σ₀ : L ≃ₐ[K0 T] L := AlgEquiv.ofRingEquiv (f := g₀.toRingEquiv) fun x => g₀.commutes ⟨x, K0_le x.2⟩
  refine ⟨σ₀.trans σ, fun a ha => congrArg σ (g₀.commutes
    ⟨a, (K1 T).algebraMap_mem ⟨a, mem_algebraicClosure_iff.2 ha⟩⟩), fun ι a => ?_⟩
  have := h₁ ⟨_, mem ι a⟩
  rw [← hg] at this
  exact this.symm

theorem frac : DecompositionGroupFraction := by
  intro n L _ _ _ T hT E _ O I₀ hO hI
  classical
  have := hT.isAlgebraic_field
  let r : (E →ₐ[K0 T] L) → (E →ₐ[K0 T] L) → Prop := fun ι ι' => ∃ σ σ' : L ≃ₐ[K0 T] L,
    (∀ a, IsAlgebraic ℚ a → σ a = σ' a) ∧ ι = res E σ ∧ ι' = res E σ'
  have sy : ∀ ι ι', r ι ι' → r ι' ι := fun _ _ ⟨σ, σ', a, b, c⟩ => ⟨σ', σ, fun x h => (a x h).symm, c, b⟩
  have orbit : ∀ ι, r ι ι ∧ ∃ f : (E →ₐ[K0 T] L) → (E →ₐ[K0 T] L), Function.Injective f ∧
      (∀ ι₀ a, f ι₀ a ∈ O ↔ ι₀ a ∈ O) ∧ ∀ ι', r ι ι' ↔ ∃ ι₀ ∈ I₀, f ι₀ = ι' := fun ι => by
    obtain ⟨σ₁, h₁⟩ := lift_aut E ι
    have e₁ : ι = res E σ₁ := AlgHom.ext fun a => (h₁ a).symm
    obtain ⟨d, da, dO⟩ := key hT E hO σ₁
    refine ⟨⟨σ₁, σ₁, fun _ _ => rfl, e₁, e₁⟩, fun ι₀ => d.toAlgHom.comp ι₀,
      fun a b h => AlgHom.ext fun x => d.injective (AlgHom.congr_fun h x), dO, fun ι' => ⟨?_, ?_⟩⟩
    · rintro ⟨σ, σ', h, e, rfl⟩
      refine ⟨_, (hI _).2 ⟨((σ₁.trans σ.symm).trans σ').trans d.symm, fun a ha => ?_, rfl⟩, AlgHom.ext fun a => ?_⟩
      · change d.symm (σ' (σ.symm (σ₁ a))) = a
        rw [← h _ (alg_aut _ (alg_aut _ ha)), σ.apply_symm_apply, ← da a ha, d.symm_apply_apply]
      · change d (d.symm (σ' (σ.symm (σ₁ a)))) = σ' a
        have : ι a = σ a := AlgHom.congr_fun e a
        rw [d.apply_symm_apply, h₁, this, σ.symm_apply_apply]
    · rintro ⟨ι₀, h₀, rfl⟩
      obtain ⟨τ, hτ, rfl⟩ := (hI _).1 h₀
      exact ⟨σ₁, τ.trans d, fun a ha => by rw [AlgEquiv.trans_apply, hτ a ha, da a ha], e₁, rfl⟩
  refine ⟨fun ι => ?_, fun B hB => ?_⟩
  · obtain ⟨h, f, -, fO, hf⟩ := orbit ι
    obtain ⟨ι₀, h₀, rfl⟩ := (hf ι).1 h
    exact ⟨ι₀, h₀, fO ι₀⟩
  · rw [← AlgHom.card (K0 T) E L, mul_comm _ (Fintype.card _), ← Finset.card_univ]
    refine Finset.card_mul_eq_card_mul r (fun ι _ => ?_) fun ι _ => ?_
    · obtain ⟨-, f, fi, -, hf⟩ := orbit ι
      rw [← Finset.card_image_of_injective I₀ fi]
      congr 1; ext ι'; simp [hf]
    · obtain ⟨-, f, fi, fO, hf⟩ := orbit ι
      rw [← Finset.card_image_of_injective (B ∩ I₀) fi]
      congr 1; ext ι'
      simp only [Finset.mem_bipartiteBelow, Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨h, h'⟩
        obtain ⟨ι₀, h₀, rfl⟩ := (hf ι').1 (sy _ _ h')
        exact ⟨ι₀, ⟨hB _ h _ (fO ι₀), h₀⟩, rfl⟩
      · rintro ⟨ι₀, ⟨h, h₀⟩, rfl⟩
        exact ⟨hB _ h _ fun a => (fO ι₀ a).symm, sy _ _ ((hf _).2 ⟨ι₀, h₀, rfl⟩)⟩

end SiegelZilberPink.SiegelHeightBound.HeightFractionEquations
