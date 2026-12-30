module
public import AbcConjecture.NumberFields.SharpDiscriminant.LocalForms.Statements

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Forms
open MvPolynomial WittJetsTheory AbcFoundations.WittJets.WittPolynomials AbcNumberFields.SharpDiscriminant.Aux

variable (p : ℕ)

def chartZeroSubst {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) : MvPolynomial (LogVar s m) R :=
  X (Sum.inl (some v.1, v.2.succ)) * X (Sum.inr v.1) ^ p ^ (v.2 + 1 : ℕ)

def chartZeroExp {s m : ℕ} (v : Fin s × Fin m) : LogVar s m →₀ ℕ :=
  Finsupp.single (Sum.inl (some v.1, v.2.succ)) 1 + Finsupp.single (Sum.inr v.1) (p ^ (v.2 + 1 : ℕ))

theorem chartZeroSubst_eq_monomial {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) :
    (chartZeroSubst p v : MvPolynomial (LogVar s m) R) = monomial (chartZeroExp p v) 1 := by
  simp only [chartZeroSubst, chartZeroExp, X, monomial_pow, one_pow, Finsupp.smul_single_one, monomial_mul_monomial,
    mul_one]

theorem weight_chartZeroExp {s m : ℕ} (v : Fin s × Fin m) :
    Finsupp.weight (logWeight p) (chartZeroExp p v) = 2 * p ^ (v.2 + 1 : ℕ) := by
  simp [chartZeroExp, map_add, Finsupp.weight_apply, logWeight, Fin.val_succ]
  ring

theorem bind₁_chartZeroSubst {R : Type} [CommRing R] {s m : ℕ} (q : JetPolynomial₂ R s m) :
    bind₁ (chartZeroSubst p) q =
      ∑ b ∈ q.support, monomial (∑ v ∈ b.support, b v • chartZeroExp p v) (q.coeff b) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [bind₁_monomial, chartZeroSubst_eq_monomial, monomial_pow, one_pow, ← monomial_sum_one,
    C_mul_monomial, mul_one]

theorem coeff_bind₁_chartZeroSubst_mem {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ}
    (V : Submodule K R) (q : JetPolynomial₂ R s m) (hq : ∀ b, q.coeff b ∈ V) (a : LogVar s m →₀ ℕ) :
    (bind₁ (chartZeroSubst p) q).coeff a ∈ V := by
  rw [bind₁_chartZeroSubst, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact hq b
  · exact V.zero_mem

theorem wLe_bind₁_chartZeroSubst {R : Type} [CommRing R] {s m W : ℕ} (q : JetPolynomial₂ R s m) (hW : WeightedDegreeLe (wW p) W q) :
    WeightedDegreeLe (logWeight p) (2 * W) (bind₁ (chartZeroSubst p) q) := by
  intro a ha
  rw [bind₁_chartZeroSubst] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  rw [Finset.mem_singleton.mp (support_monomial_subset hab), map_sum]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (hW b hb))
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [map_nsmul, weight_chartZeroExp, smul_eq_mul, smul_eq_mul, wW]
  calc b v * (2 * p ^ (v.2 + 1 : ℕ)) = 2 * (b v * (1 * p ^ (v.2 + 1 : ℕ))) := by ring
    _ ≤ 2 * (b v * ((v.2 + 1 : ℕ) * p ^ (v.2 + 1 : ℕ))) := by
      gcongr
      omega

end AbcNumberFields.SharpDiscriminant.Forms

theorem AbcNumberFields.SharpDiscriminant.Forms.chartFormZeroOf : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    AbcNumberFields.SharpDiscriminant.Forms.ChartFormZeroOf p K := by
  intro p _ K _ _ _ R _ _ s m W V q hq hW
  refine ⟨MvPolynomial.bind₁ (AbcNumberFields.SharpDiscriminant.Forms.chartZeroSubst p) q,
    AbcNumberFields.SharpDiscriminant.Forms.coeff_bind₁_chartZeroSubst_mem p V q hq,
    AbcNumberFields.SharpDiscriminant.Forms.wLe_bind₁_chartZeroSubst p q hW, ?_⟩
  intro A _ _ f x u' u x' t hx' _ ht hxu
  have hcoeff : ∀ i, ∀ j ≤ m, (x i).coeff j = (u' i).coeff j := by
    intro i j hj
    simpa using hxu i j hj
  have hinv : ∀ i, x' i = t i := by
    intro i
    have h1 := hx' i
    have h2 := ht i
    rw [hcoeff i 0 (Nat.zero_le m)] at h1
    rw [pow_zero] at h2
    calc x' i = (t i * (u' i).coeff 0) * x' i := by rw [h2, one_mul]
      _ = t i * ((u' i).coeff 0 * x' i) := by ring
      _ = t i := by rw [h1, mul_one]
  rw [pow_zero, one_mul, ← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂Hom_bind₁]
  congr 1
  congr 1
  funext v
  simp only [AbcNumberFields.SharpDiscriminant.Forms.chartZeroSubst, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_pow, AbcNumberFields.SharpDiscriminant.Forms.logVal, Sum.elim_inl, Sum.elim_inr,
    Option.elim_some, Fin.val_succ, hinv]
  rw [hcoeff v.1 (v.2 + 1) v.2.isLt]
