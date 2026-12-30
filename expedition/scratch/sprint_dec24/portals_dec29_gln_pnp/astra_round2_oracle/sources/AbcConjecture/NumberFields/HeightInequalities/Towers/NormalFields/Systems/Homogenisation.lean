module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.PolynomialSize
public import AbcConjecture.NumberFields.HallLangStark.ExplicitConstants.BoundedExceptionalForm.CoefficientNormSubstitution

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal.Homog
open Polynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.Extra.Towers.Normal.ThetaSize

variable {τ ι : Type} [Fintype ι]

def homog (ρ : MvPolynomial ι ℤ) (A : ι → (MvPolynomial τ ℤ)[X]) (B : (MvPolynomial τ ℤ)[X]) (D : ℕ) :
    (MvPolynomial τ ℤ)[X] :=
  ∑ m ∈ ρ.support, ρ.coeff m • ((∏ l, A l ^ m l) * B ^ (D - ∑ l, m l))

theorem eval₂_homog {K : Type} [Field K] (φ : MvPolynomial τ ℤ →+* K) (θ : K) (ρ : MvPolynomial ι ℤ)
    (A : ι → (MvPolynomial τ ℤ)[X]) (B : (MvPolynomial τ ℤ)[X]) {D : ℕ} (hD : ρ.totalDegree ≤ D)
    (hB : B.eval₂ φ θ ≠ 0) :
    (homog ρ A B D).eval₂ φ θ = B.eval₂ φ θ ^ D * MvPolynomial.aeval (fun l => (A l).eval₂ φ θ / B.eval₂ φ θ) ρ := by
  classical
  rw [homog, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', Finset.mul_sum]
  have hz : ∀ z : ℤ, (z : (MvPolynomial τ ℤ)[X]).eval₂ φ θ = z := fun z => map_intCast (Polynomial.eval₂RingHom φ θ) z
  simp only [zsmul_eq_mul, eval₂_finsetSum, eval₂_mul, eval₂_pow, hz, eval₂_finsetProd]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : ∑ l, m l ≤ D := by
    have h := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    exact h.trans hD
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, eq_intCast]
  rw [pow_sub₀ _ hB hm']
  field_simp

def Many (d b k : ℕ) (F : (MvPolynomial τ ℤ)[X]) : Prop := Sized (k * d) (k * (b + k * d + 1)) F

theorem many_one (d b : ℕ) : Many d b 0 (1 : (MvPolynomial τ ℤ)[X]) := by
  refine ⟨by simp, fun j => ?_⟩
  simp only [zero_mul]
  rw [coeff_one]
  split_ifs
  · exact AbcNumberFields.LangStark.HallLangStarkExplicit.Sized.BoundedProdOf.bounded_one
  · exact bounded_zero' 0

theorem many_mul {d b k : ℕ} {X F : (MvPolynomial τ ℤ)[X]} (hX : Many d b k X) (hF : Sized d b F) :
    Many d b (k + 1) (X * F) := by
  refine sized_mono (sized_mul hX hF) (by ring_nf; omega) ?_
  nlinarith

theorem many_mul_pow {d b k : ℕ} {X F : (MvPolynomial τ ℤ)[X]} (hX : Many d b k X) (hF : Sized d b F) (j : ℕ) :
    Many d b (k + j) (X * F ^ j) := by
  induction j with
  | zero => simpa using hX
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ← add_assoc]
    exact many_mul ih hF

omit [Fintype ι] in
theorem many_prod_pow {d b : ℕ} (A : ι → (MvPolynomial τ ℤ)[X]) (hA : ∀ l, Sized d b (A l)) (m : ι → ℕ)
    (s : Finset ι) : Many d b (∑ l ∈ s, m l) (∏ l ∈ s, A l ^ m l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using many_one d b
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_comm, add_comm]
    exact many_mul_pow ih (hA a) _

theorem many_mono {d b k k' : ℕ} {F : (MvPolynomial τ ℤ)[X]} (h : Many d b k F) (hk : k ≤ k') : Many d b k' F :=
  sized_mono h (Nat.mul_le_mul_right _ hk) (Nat.mul_le_mul hk (by nlinarith))

omit [Fintype ι] in
theorem sized_sum_zsmul {κ : Type} (s : Finset κ) (c : κ → ℤ) {e : ℕ} (hc : ∑ i ∈ s, (c i).natAbs ≤ 2 ^ e) {d b : ℕ}
    (T : κ → (MvPolynomial τ ℤ)[X]) (hT : ∀ i ∈ s, Sized d b (T i)) : Sized d (b + e) (∑ i ∈ s, c i • T i) := by
  classical
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_smul_le _ _).trans (hT i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_), ?_⟩
  · rw [coeff_smul]
    exact (MvPolynomial.totalDegree_smul_le _ _).trans ((hT i hi).2 k |>.1.trans (Nat.le_add_right _ _))
  · show AbcNumberFields.LangStark.HallLangStarkExplicit.Sized.coeffNorm _ ≤ _
    refine (AbcNumberFields.LangStark.HallLangStarkExplicit.Sized.CoeffNormBindOf.coeffNorm_sum_le
      AbcNumberFields.LangStark.HallLangStarkExplicit.Sized.coeffNormAdd s _).trans ?_
    have hterm : ∀ i ∈ s, AbcNumberFields.LangStark.HallLangStarkExplicit.Sized.coeffNorm ((c i • T i).coeff k) ≤ (c i).natAbs * 2 ^ b := by
      intro i hi
      rw [coeff_smul]
      have h2 : AbcNumberFields.LangStark.HallLangStarkExplicit.Sized.coeffNorm ((T i).coeff k) ≤ 2 ^ b := ((hT i hi).2 k).2
      refine le_trans ?_ (Nat.mul_le_mul_left _ h2)
      unfold AbcNumberFields.LangStark.HallLangStarkExplicit.Sized.coeffNorm
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (MvPolynomial.support_smul) (fun _ _ _ => Nat.zero_le _)).trans
        (Finset.sum_le_sum fun a _ => ?_)
      rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]
    calc _ ≤ ∑ i ∈ s, (c i).natAbs * 2 ^ b := Finset.sum_le_sum hterm
      _ = (∑ i ∈ s, (c i).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ e * 2 ^ b := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (b + e) := by rw [← pow_add, add_comm]

theorem sized_homog {d b D : ℕ} (ρ : MvPolynomial ι ℤ) (hρ : Bounded D ρ) (A : ι → (MvPolynomial τ ℤ)[X])
    (B : (MvPolynomial τ ℤ)[X]) (hA : ∀ l, Sized d b (A l)) (hB : Sized d b B) :
    Sized (D * d) (D * (b + D * d + 1) + D) (homog ρ A B D) := by
  classical
  have hterm : ∀ m ∈ ρ.support, Many d b D ((∏ l, A l ^ m l) * B ^ (D - ∑ l, m l)) := by
    intro m hm
    have hm' : ∑ l, m l ≤ D := by
      have h := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
      exact h.trans hρ.1
    have := many_mul_pow (many_prod_pow A hA (fun l => m l) Finset.univ) hB (D - ∑ l, m l)
    rwa [Nat.add_sub_cancel' hm'] at this
  have h := sized_sum_zsmul ρ.support (fun m => ρ.coeff m) (e := D) hρ.2 _ hterm
  exact sized_mono h le_rfl (by omega)

end AbcNumberFields.Extra.Towers.Normal.Homog
