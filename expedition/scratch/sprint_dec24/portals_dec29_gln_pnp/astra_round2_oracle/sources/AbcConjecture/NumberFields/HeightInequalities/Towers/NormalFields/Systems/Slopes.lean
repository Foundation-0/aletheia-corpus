module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.NormalFields
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.PolynomialSize

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal.Slopes
open Polynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.Extra.Towers.Normal.ThetaSize
open AbcNumberFields.LangStark.HallLangStarkExplicit.Sized (coeffNorm coeffNormAdd)

section Linear
variable {γ σ S : Type} [Fintype γ] [Field S] {s r : ℕ}
  (𝒮 : Sheet γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)

def dval (z : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  ∑ k, z k * evalRoot c t ϑ (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))

theorem slope_eq (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.slope c t ϑ z f = dval c t ϑ z f -
      evalRoot c t ϑ (derivative f) * dval c t ϑ z 𝒮.W / evalRoot c t ϑ (derivative 𝒮.W) := rfl

theorem dirDerivValue_add (z z' : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    dval c t ϑ (z + z') h = dval c t ϑ z h + dval c t ϑ z' h := by
  simp only [dval, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dirDerivValue_smul (a : S) (z : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    dval c t ϑ (a • z) h = a * dval c t ϑ z h := by
  simp only [dval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem dirDerivValue_zero (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : dval c t ϑ 0 h = 0 := by
  simp [dval]

theorem logSlope_add (z z' : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.logSlope c t ϑ (z + z') l = 𝒮.logSlope c t ϑ z l + 𝒮.logSlope c t ϑ z' l := by
  simp only [Sheet.logSlope, slope_eq, dirDerivValue_add]
  ring

theorem logSlope_smul (a : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.logSlope c t ϑ (a • z) l = a * 𝒮.logSlope c t ϑ z l := by
  simp only [Sheet.logSlope, slope_eq, dirDerivValue_smul]
  ring

theorem logSlope_zero (l : σ ⊕ Fin r) : 𝒮.logSlope c t ϑ 0 l = 0 := by
  simp [Sheet.logSlope, slope_eq, dirDerivValue_zero]

theorem logSlope_sum {β : Type} (u : Finset β) (a : β → S) (z : β → γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.logSlope c t ϑ (∑ b ∈ u, a b • z b) l = ∑ b ∈ u, a b * 𝒮.logSlope c t ϑ (z b) l := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using logSlope_zero 𝒮 c t ϑ l
  | insert b u hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, logSlope_add, logSlope_smul, ih]

theorem logSlope_elim (z : γ → S) (y : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.logSlope c t ϑ (Sum.elim z y) l = 𝒮.logSlope c t ϑ (Sum.elim z 0) l +
      ∑ j, y j * 𝒮.logSlope c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
  have h : Sum.elim z y = Sum.elim z 0 + ∑ j ∈ Finset.univ, y j • Sum.elim (0 : γ → S) (Pi.single j 1) := by
    funext k
    cases k with
    | inl k => simp [Finset.sum_apply]
    | inr k => simp [Finset.sum_apply, Pi.single_apply]
  rw [h, logSlope_add, logSlope_sum]

theorem logSlope_elim_sum {β : Type} [Fintype β] (y' : β → S) (z : β → γ → S) (l : σ ⊕ Fin r) :
    𝒮.logSlope c t ϑ (Sum.elim (∑ b, y' b • z b) 0) l = ∑ b, y' b * 𝒮.logSlope c t ϑ (Sum.elim (z b) 0) l := by
  have h : Sum.elim (∑ b, y' b • z b) (0 : Fin s → S) = ∑ b ∈ Finset.univ, y' b • Sum.elim (z b) 0 := by
    funext k
    cases k with
    | inl k => simp [Finset.sum_apply]
    | inr k => simp [Finset.sum_apply]
  rw [h, logSlope_sum]

end Linear

section Generic
variable {γ σ π : Type} [Fintype γ] {s r : ℕ} (𝒮 : Sheet γ s (σ ⊕ Fin r)) (emb : γ → π)

def lift (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  h.map (MvPolynomial.rename (Sum.map emb id)).toRingHom

def dirDerivPoly (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  ∑ k, C (Z k) * lift emb (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))

def slopeNum (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  dirDerivPoly emb Z h * lift emb (derivative 𝒮.W) - lift emb (derivative h) * dirDerivPoly emb Z 𝒮.W

def logNum (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (l : σ ⊕ Fin r) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  slopeNum 𝒮 emb Z (𝒮.A l) * lift emb 𝒮.B - slopeNum 𝒮 emb Z 𝒮.B * lift emb (𝒮.A l)

variable {K : Type} [Field K] (p : π → K) (t : Fin s → K) (θ : K)

omit [Fintype γ] in
theorem evalRoot_lift (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalRoot p t θ (lift emb h) = evalRoot (p ∘ emb) t θ h := by
  unfold evalRoot lift
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [evalAt]
  · cases i <;> simp [evalAt]

theorem evalRoot_dirDerivPoly (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalRoot p t θ (dirDerivPoly emb Z h) = dval (p ∘ emb) t θ (fun k => evalAt p t (Z k)) h := by
  unfold dirDerivPoly dval
  rw [show evalRoot p t θ = fun a => a.eval₂ (evalAt p t) θ from rfl]
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← evalRoot_lift emb p t θ]
  rfl

theorem evalRoot_slopeNum (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (hW : evalRoot (p ∘ emb) t θ (derivative 𝒮.W) ≠ 0) :
    evalRoot p t θ (slopeNum 𝒮 emb Z h) =
      𝒮.slope (p ∘ emb) t θ (fun k => evalAt p t (Z k)) h * evalRoot (p ∘ emb) t θ (derivative 𝒮.W) := by
  have e : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), evalRoot p t θ (a * b) = evalRoot p t θ a * evalRoot p t θ b :=
    fun a b => eval₂_mul _ _
  have e' : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), evalRoot p t θ (a - b) = evalRoot p t θ a - evalRoot p t θ b :=
    fun a b => eval₂_sub _
  rw [slopeNum, e', e, e, evalRoot_dirDerivPoly, evalRoot_dirDerivPoly, evalRoot_lift, evalRoot_lift, slope_eq]
  field_simp

theorem eval_logNum (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (l : σ ⊕ Fin r)
    (hW : evalRoot (p ∘ emb) t θ (derivative 𝒮.W) ≠ 0) (hA : evalRoot (p ∘ emb) t θ (𝒮.A l) ≠ 0)
    (hB : evalRoot (p ∘ emb) t θ 𝒮.B ≠ 0) :
    evalRoot p t θ (logNum 𝒮 emb Z l) = 𝒮.logSlope (p ∘ emb) t θ (fun k => evalAt p t (Z k)) l *
      (evalRoot (p ∘ emb) t θ (derivative 𝒮.W) * evalRoot (p ∘ emb) t θ (𝒮.A l) * evalRoot (p ∘ emb) t θ 𝒮.B) := by
  have e : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), evalRoot p t θ (a * b) = evalRoot p t θ a * evalRoot p t θ b :=
    fun a b => eval₂_mul _ _
  have e' : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), evalRoot p t θ (a - b) = evalRoot p t θ a - evalRoot p t θ b :=
    fun a b => eval₂_sub _
  rw [logNum, e', e, e, evalRoot_slopeNum 𝒮 emb p t θ Z _ hW, evalRoot_slopeNum 𝒮 emb p t θ Z _ hW,
    evalRoot_lift, evalRoot_lift, Sheet.logSlope]
  field_simp

end Generic

section Sizes

theorem bounded_rename_of_injective {α β : Type} {f : α → β} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial α ℤ} (hP : Bounded b P) : Bounded b (MvPolynomial.rename f P) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [MvPolynomial.support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp_rw [MvPolynomial.coeff_rename_mapDomain f hf]
  exact hP.2

private theorem coeffNorm_sum_le {α ι : Type} (u : Finset ι) (f : ι → MvPolynomial α ℤ) :
    coeffNorm (∑ i ∈ u, f i) ≤ ∑ i ∈ u, coeffNorm (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [coeffNorm]
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (coeffNormAdd _ _).trans (Nat.add_le_add_left ih _)

private theorem coeffNorm_monomial_le {α : Type} (m : α →₀ ℕ) (x : ℤ) :
    coeffNorm (MvPolynomial.monomial m x) ≤ x.natAbs := by
  classical
  unfold coeffNorm
  rw [MvPolynomial.support_monomial]
  split_ifs with hx
  · simp
  · simp

private theorem apply_le_sum {α : Type} (m : α →₀ ℕ) (k : α) : m k ≤ m.sum fun _ e => e := by
  by_cases hk : k ∈ m.support
  · exact Finset.single_le_sum (f := fun i => m i) (fun i _ => Nat.zero_le _) hk
  · rw [Finsupp.notMem_support_iff.mp hk]
    exact Nat.zero_le _

theorem bounded_pderiv {α : Type} {b : ℕ} {P : MvPolynomial α ℤ} (hP : Bounded b P) (k : α) :
    Bounded (2 * b) (MvPolynomial.pderiv k P) := by
  classical
  have hsplit : MvPolynomial.pderiv k P = ∑ m ∈ P.support,
      MvPolynomial.monomial (m - Finsupp.single k 1) (P.coeff m * (m k : ℤ)) := by
    conv_lhs => rw [← P.support_sum_monomial_coeff]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.pderiv_monomial]
  rw [hsplit]
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    have h1 : (m - Finsupp.single k 1).degree ≤ m.degree := Finsupp.degree_mono tsub_le_self
    have h2 := MvPolynomial.le_totalDegree hm
    have h3 : (m.sum fun _ e => e) = m.degree := rfl
    have h4 : ((m - Finsupp.single k 1).sum fun _ => id) = (m - Finsupp.single k 1).degree := rfl
    have := hP.1
    omega
  · show coeffNorm _ ≤ _
    have hP2 : coeffNorm P ≤ 2 ^ b := hP.2
    have hb : b ≤ 2 ^ b := (Nat.lt_two_pow_self).le
    calc coeffNorm (∑ m ∈ P.support, MvPolynomial.monomial (m - Finsupp.single k 1) (P.coeff m * (m k : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * b := by
          refine (coeffNorm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
          refine (coeffNorm_monomial_le _ _).trans ?_
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          refine Nat.mul_le_mul_left _ ?_
          exact (apply_le_sum m k).trans ((MvPolynomial.le_totalDegree hm).trans hP.1)
      _ = coeffNorm P * b := by rw [coeffNorm, Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul hP2 hb
      _ = 2 ^ (2 * b) := by rw [← pow_add, two_mul]

theorem coeff_sum_pderiv {α : Type} (h : Polynomial (MvPolynomial α ℤ)) (k : α) (j : ℕ) :
    (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b)).coeff j =
      MvPolynomial.pderiv k (h.coeff j) := by
  classical
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with hj <;> simp_all

theorem sized_sum_pderiv {α : Type} {d b : ℕ} {h : Polynomial (MvPolynomial α ℤ)} (hh : Sized d b h) (k : α) :
    Sized d (2 * b) (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b)) := by
  refine ⟨?_, fun j => by rw [coeff_sum_pderiv]; exact bounded_pderiv (hh.2 j) k⟩
  refine (natDegree_le_iff_coeff_eq_zero).2 fun j hj => ?_
  rw [coeff_sum_pderiv, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hh.1 hj), map_zero]

variable {γ σ π : Type} [Fintype γ] {s r : ℕ} (𝒮 : Sheet γ s (σ ⊕ Fin r)) {emb : γ → π}

omit [Fintype γ] in
theorem sized_lift (hemb : Function.Injective emb) {d b : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : Sized d b h) : Sized d b (lift (s := s) emb h) :=
  ⟨(natDegree_map_le).trans hh.1, fun j => by
    rw [lift, coeff_map]
    exact bounded_rename_of_injective (hemb.sumMap Function.injective_id) (hh.2 j)⟩

theorem sized_dirDerivPoly (hemb : Function.Injective emb) {g d : ℕ} {Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ}
    (hZ : ∀ k, Bounded g (Z k)) {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : Sized d g h) :
    Sized d (3 * g + 1 + (Fintype.card γ + s)) (dirDerivPoly emb Z h) := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (γ ⊕ Fin s)), Sized d (3 * g + 1)
      (C (Z k) * lift emb (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))) := by
    intro k _
    exact sized_mono (sized_mul (sized_C (hZ k)) (sized_lift hemb (sized_sum_pderiv hh k))) (by omega) (by omega)
  have := sized_sum _ _ hterm
  rwa [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this

theorem sized_logNum (hemb : Function.Injective emb) {g : ℕ} {Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ}
    (hZ : ∀ k, Bounded g (Z k)) (hW : Sized g g 𝒮.W) (hB : Sized g g 𝒮.B) (l : σ ⊕ Fin r)
    (hA : Sized g g (𝒮.A l)) : Sized (3 * g) (9 * g + 5 + (Fintype.card γ + s)) (logNum 𝒮 emb Z l) := by
  have hS : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), Sized g g h →
      Sized (2 * g) (6 * g + 3 + (Fintype.card γ + s)) (slopeNum 𝒮 emb Z h) := by
    intro h hh
    have h1 := sized_mul (sized_dirDerivPoly hemb hZ hh) (sized_lift hemb (sized_derivative hW))
    have h2 := sized_mul (sized_lift hemb (sized_derivative hh)) (sized_dirDerivPoly hemb hZ hW)
    have h1' : Sized (2 * g) (6 * g + 2 + (Fintype.card γ + s)) _ := sized_mono h1 (by omega) (by omega)
    have h2' : Sized (2 * g) (6 * g + 2 + (Fintype.card γ + s)) _ := sized_mono h2 (by omega) (by omega)
    exact sized_mono (sized_sub h1' h2') le_rfl (by omega)
  have h1 := sized_mul (hS _ hA) (sized_lift hemb hB)
  have h2 := sized_mul (hS _ hB) (sized_lift hemb hA)
  have h1' : Sized (3 * g) (9 * g + 4 + (Fintype.card γ + s)) _ := sized_mono h1 (by omega) (by omega)
  have h2' : Sized (3 * g) (9 * g + 4 + (Fintype.card γ + s)) _ := sized_mono h2 (by omega) (by omega)
  exact sized_mono (sized_sub h1' h2') le_rfl (by omega)

end Sizes

end AbcNumberFields.Extra.Towers.Normal.Slopes
