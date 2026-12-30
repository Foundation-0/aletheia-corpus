import PCurvature.Frobenius.Lengths.LatticeOfPairs

namespace PCurvatureTheory.Frob
open Polynomial Filter
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]

namespace Lengths
open NumberField
variable {C : Type} [Field C] [CharZero C]

theorem map_map {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (S : Sys R ι) (f : R →+* R') (g : R' →+* R'') :
    (S.map f).map g = S.map (g.comp f) := by simp [Sys.map, Function.comp_def, Polynomial.map_map]

theorem exists_restrict [IsGalois ℚ F] (i : F →+* C) (τ : C ≃+* C) : ∃ t : F ≃ₐ[ℚ] F, ∀ x, i (t x) = τ (i x) :=
  let _ := i.toAlgebra
  ⟨τ.toRingHom.toRatAlgHom.restrictNormal' F, τ.toRingHom.toRatAlgHom.restrictNormal_commutes F⟩

theorem exists_field [IsAlgClosed C] (e : F →+* C) {P : ℤ[X]} (h : P ≠ 0) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
    (i : K →+* C) (j : F →+* K), i.comp j = e ∧ ∀ (f : ℤ →+* C) z, P.eval₂ f z = 0 → ∃ x, i x = z := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ F
  let Q := P.map (Int.castRingHom ℚ) * minpoly ℚ b.gen
  let K := IntermediateField.adjoin ℚ (Q.rootSet C)
  have : Q.IsSplittingField ℚ K := IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have := IsSplittingField.finiteDimensional K Q
  have := Normal.of_isSplittingField (E := K) Q
  have mem {z : C} (hz : aeval z Q = 0) : z ∈ K := IntermediateField.subset_adjoin _ _
    (mem_rootSet.2 ⟨mul_ne_zero ((Polynomial.map_ne_zero_iff Int.cast_injective).2 h) (minpoly.ne_zero b.isIntegral_gen), hz⟩)
  have le : ⊤ ≤ K.toSubalgebra.comap e.toRatAlgHom := by
    rw [← b.adjoin_gen_eq_top, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact mem ((aeval_algHom_apply e.toRatAlgHom _ _).trans (by simp [Q]))
  refine ⟨K, inferInstance, {}, {}, algebraMap K C, e.codRestrict K fun x => le (x := x) trivial, rfl, fun f z hz => ⟨⟨z, mem ?_⟩, rfl⟩⟩
  rw [map_mul, aeval_def, eval₂_map, RingHom.ext_int (RingHom.comp _ _) f, hz, zero_mul]

variable [IsGalois ℚ F] {V : (F ≃ₐ[ℚ] F) → Sys F ι} {p : ℕ} [Fact p.Prime] {T : (F ≃ₐ[ℚ] F) → Sys ℤ_[p] ι}

theorem multiplicity_le (hV : Conjugates V) {e : F →+* ℂ_[p]} (he : ∀ σ, (T σ).map (algebraMap ℤ_[p] ℂ_[p]) = (V σ).map e) (Φ : ∀ σ, Crystal (T σ))
    {τ : ℂ_[p] ≃+* ℂ_[p]} {σ σ' : F ≃ₐ[ℚ] F} (hσ : ∀ x, e (σ' x) = τ (e (σ x))) {n : ℕ} (hn : 0 < n) {α z : ℂ_[p]} (hα : ∀ σ, α ∈ (T σ).points n)
    (hz : IsAlgebraic ℤ z) : ((Φ σ').rel n α).charpoly.rootMultiplicity (τ z) ≤ ((Φ σ).rel n α).charpoly.rootMultiplicity z := by
  obtain ⟨P, P0, hz⟩ := hz
  have one := Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt
  obtain ⟨K, _, _, _, i, j, rfl, mem⟩ := exists_field e (P := (X ^ p ^ n - X) * P)
    (mul_ne_zero (sub_ne_zero.2 fun h => one.ne' (by simpa only [natDegree_X_pow, natDegree_X] using congr(natDegree $h))) P0)
  obtain ⟨α, rfl⟩ := mem (algebraMap _ _) α (by simp [eval₂_sub, (hα 1).1])
  obtain ⟨z, rfl⟩ := mem (algebraMap _ _) z (by rw [eval₂_mul]; exact mul_eq_zero_of_right _ hz)
  obtain ⟨t, ht⟩ := exists_restrict i τ
  have fix : α ^ p ^ n = α := i.injective (by simpa using (hα 1).1)
  have hS (σ) : (T σ).map (algebraMap ℤ_[p] ℂ_[p]) = ((V σ).map j).map i := by rw [he, map_map]
  have q (σ) : ((V σ).q.map j).eval α ≠ 0 := fun h => by
    have : aeval (i α) (T σ).q = 0 := by simpa [Sys.map, h] using congr(($(hS σ)).q.eval (i α))
    simpa [this] using (hα σ).2
  obtain ⟨s, hs, len⟩ := hV.lengths K j α (p ^ n) (NeZero.ne _) fix (q 1) σ t
  obtain rfl : σ' = s := AlgEquiv.ext fun x => (i.comp j).injective (by rw [hσ]; simp [hs, ht])
  obtain ⟨d, d0, int⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic z)).exists_integral_multiple
  let κ := Fin (Fintype.card (ι × ι) + 1)
  let f : Matrix κ (κ ⊕ κ) (𝓞 K) := jordan _ d ⟨_, int⟩
  have hf (g : K →+* ℂ_[p]) : f.map (g ·) = jordan _ (d : ℂ_[p]) (d * g z) := (jordan_map (g.comp (algebraMap (𝓞 K) K)) _ _ _).trans
    (congrArg₂ _ (map_intCast _ d) ((map_zsmul g d z).trans (zsmul_eq_mul _ _)))
  obtain ⟨M, inv, H⟩ := exists_length κ κ i (Φ σ) (hS σ) hn (hα σ) fix (q σ)
  obtain ⟨M', inv', H'⟩ := exists_length κ κ i (Φ σ') (hS σ') hn (hα σ') fix (q σ')
  obtain ⟨w, w0, H, H'⟩ := ((eventually_gt_atTop 0).and ((H f).and (H' (f.map (t • ·))))).exists
  by_contra! lt
  replace lt : ((block ((f.map (t • ·)).map (i ·)) M').rank : ℝ) + 1 ≤ (block (f.map (i ·)) M).rank := by
    have a := rank_jordan inv (Int.cast_ne_zero.2 d0) (i z)
    have b := rank_jordan inv' (Int.cast_ne_zero.2 d0) (τ (i z))
    rw [hf, show (f.map (t • ·)).map (i ·) = _ from hf (i.comp t), show i.comp (t : K →+* K) z = _ from ht z]
    exact_mod_cast (by omega : (block _ M').rank + 1 ≤ (block _ M).rank)
  obtain ⟨ν, ν0, hν⟩ := exists_card i
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 2 * w + 2 := ⟨_, rfl⟩
  have k0 : 0 < k := by omega
  obtain ⟨m, c, big⟩ := (((tendsto_id.const_mul_atTop' k0).eventually (len w κ κ f _ (prime_ne_bot i) (k : ℝ)⁻¹ (ν / k ^ 2) (by positivity))).and
    ((tendsto_natCast_atTop_atTop.atTop_mul_const ν0).eventually_gt_atTop (2 * w * k : ℝ))).exists
  have m0 : (0 : ℝ) < m := pos_of_mul_pos_left (big.trans_le' (by positivity)) ν0.le
  have a := (abs_le.1 (H (k * m) m (by gcongr; omega))).1
  have b := (abs_le.1 (H' (k * m) m (by gcongr; omega))).2
  dsimp only [id] at c
  rw [show ⌊(k : ℝ)⁻¹ * ↑(k * m)⌋₊ = m by simp [k0.ne'], show ν / k ^ 2 * ↑(k * m) ^ 2 = ν * m ^ 2 by push_cast; field_simp] at c
  rw [hν, Nat.cast_mul] at a b
  have := mul_le_mul_of_nonneg_left lt (by positivity : 0 ≤ k * m * m * ν)
  have e : k * (m * m * ν) = (2 * w + 2) * (m * m * ν) := by simp [hk]
  linarith [mul_lt_mul_of_pos_left big m0]

end Lengths

theorem exists_conj [IsGalois ℚ F] {V : (F ≃ₐ[ℚ] F) → Sys F ι} (hV : Conjugates V) {p : ℕ} [Fact p.Prime] {e : F →+* ℚ_[p]}
    {T : (F ≃ₐ[ℚ] F) → Sys ℤ_[p] ι} (he : ∀ σ, (T σ).map (algebraMap ℤ_[p] ℚ_[p]) = (V σ).map e) (Φ : ∀ σ, Crystal (T σ))
    (τ : ℂ_[p] ≃+* ℂ_[p]) (σ) : ∃ σ', (Φ σ).Conj (Φ σ') τ := by
  let i := (algebraMap ℚ_[p] ℂ_[p]).comp e
  replace he (σ) : (T σ).map (algebraMap ℤ_[p] ℂ_[p]) = (V σ).map i := by
    rw [← Lengths.map_map (V σ) e, ← he, Lengths.map_map]; rfl
  obtain ⟨t, ht⟩ := Lengths.exists_restrict i τ
  refine ⟨t * σ, fun n hn α hα z hz => ?_⟩
  have q (s) : aeval α (T s).q = ((V 1).q.map i).eval α := by simpa [Sys.map, hV.q_eq s] using congr(($(he s)).q.eval α)
  have all (s) : α ∈ (T s).points n := ⟨hα.1, by rw [q, ← q σ, hα.2]⟩
  refine (Lengths.multiplicity_le hV he Φ (τ := τ) (σ := σ) (σ' := t * σ) (by simp [ht]) hn all hz).antisymm ?_
  simpa only [τ.symm_apply_apply] using Lengths.multiplicity_le hV he Φ (τ := τ.symm) (σ := t * σ) (σ' := σ) (z := τ z) (by simp [ht]) hn all
    (hz.ringHom_of_comp_eq (RingHom.id ℤ) τ.toRingHom Function.injective_id (RingHom.ext_int _ _))

end PCurvatureTheory.Frob
