import AbcConjecture.NumberFields.AllDegrees.WittCalculus.AdicPoints

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Calc
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField BlockC

namespace RepsOfPoint

theorem pow_mul_prod_pow_eq {ι R : Type} [Fintype ι] [CommMonoid R] (q : R) (e d : ι → ℕ) (x : ι → R)
    (D : ℕ) (hD : ∑ i, e i * d i ≤ D) :
    q ^ D * ∏ i, x i ^ d i = q ^ (D - ∑ i, e i * d i) * ∏ i, (q ^ e i * x i) ^ d i := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hD]

theorem isUnit_natCast {p : ℕ} [Fact p.Prime] {q : ℕ} (hq : q.Prime) (hpq : p ≠ q) : IsUnit (q : Witt p) := by
  have : CharP (JetTheory.Kb p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (JetTheory.Kb p)).injective p
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h0 : (q : Witt p).coeff 0 = (q : JetTheory.Kb p) :=
    map_natCast (WittVector.constantCoeff (p := p) (R := JetTheory.Kb p)) q
  rw [h0, Ne, CharP.cast_eq_zero_iff (JetTheory.Kb p) p]
  exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out) hq).mp h)

theorem pow_mul_iterate_frobenius {p : ℕ} [Fact p.Prime] (q a m : ℕ) (x : Witt p) :
    (q : Witt p) ^ a * (⇑(WittVector.frobenius (p := p) (R := JetTheory.Kb p)))^[m] x =
      (⇑(WittVector.frobenius (p := p) (R := JetTheory.Kb p)))^[m] ((q : Witt p) ^ a * x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_mul, map_pow, map_natCast]

theorem eval_map_eq_zero {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* Witt p) (q : ℕ) (hq : IsUnit (q : Witt p)) (hq0 : (q : F) ≠ 0) (y : ι → 𝓞 F) (e : ι → ℕ)
    (z : ι → Witt p) (P : MvPolynomial ι (𝓞 F)) (hP : aeval (fun l => (y l : F) / (q : F) ^ e l) P = 0)
    (hz : ∀ l, (q : Witt p) ^ e l * z l = σ (y l)) : eval z (MvPolynomial.map σ P) = 0 := by
  have hW : ∀ d ∈ P.support, ∑ i, e i * d i ≤ P.support.sup fun d => ∑ i, e i * d i :=
    fun d hd => Finset.le_sup (f := fun d : ι →₀ ℕ => ∑ i, e i * d i) hd
  set D : ℕ := P.support.sup fun d => ∑ i, e i * d i with hDdef
  set N : 𝓞 F := ∑ d ∈ P.support, P.coeff d * ((q : 𝓞 F) ^ (D - ∑ i, e i * d i) * ∏ i, y i ^ d i) with hNdef
  have hN : N = 0 := by
    have h1 : algebraMap (𝓞 F) F N = (q : F) ^ D * aeval (fun l => (y l : F) / (q : F) ^ e l) P := by
      rw [aeval_def, eval₂_eq', Finset.mul_sum, hNdef, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [mul_left_comm ((q : F) ^ D), pow_mul_prod_pow_eq (q : F) e d _ D (hW d hd)]
      have hy : ∀ i, (q : F) ^ e i * ((y i : F) / (q : F) ^ e i) = y i :=
        fun i => mul_div_cancel₀ _ (pow_ne_zero _ hq0)
      simp only [hy, map_mul, map_pow, map_natCast, map_prod, RingOfIntegers.coe_eq_algebraMap]
    have h2 : algebraMap (𝓞 F) F N = 0 := by rw [h1, hP, mul_zero]
    exact RingOfIntegers.coe_eq_zero_iff.mp h2
  have hσ : (q : Witt p) ^ D * eval z (MvPolynomial.map σ P) = σ N := by
    rw [eval_map, eval₂_eq', Finset.mul_sum, hNdef, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [mul_left_comm ((q : Witt p) ^ D), pow_mul_prod_pow_eq (q : Witt p) e d z D (hW d hd)]
    simp only [hz, map_mul, map_pow, map_natCast, map_prod]
  rw [hN, map_zero] at hσ
  exact ((hq.pow D).mul_right_eq_zero).mp hσ

theorem eval_map_natCast {R S ι : Type} [CommRing R] [CommRing S] (σ : R →+* S) (g : ι → ℕ) (P : MvPolynomial ι R) :
    eval (fun m => (g m : S)) (MvPolynomial.map σ P) = σ (eval (fun m => (g m : R)) P) := by
  rw [eval_map]
  have h := eval₂_comp_left σ (RingHom.id R) (fun m => (g m : R)) P
  simp only [RingHom.comp_id, Function.comp_def, map_natCast] at h
  exact h.symm

end RepsOfPoint

open RepsOfPoint in
theorem repsOfPoint : RepsOfPoint := by
  intro F _ _ ι κ _ _ n s k p _ σ q pl y e ρ z hq hpq hρ hz
  have hq0 : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun v l => ?_, fun c => eval_map_eq_zero σ q (isUnit_natCast hq hpq) hq0 y e z (ρ c) (hρ c) hz⟩
  rw [pointVal, Pt.frob, pow_mul_iterate_frobenius]
  congr 1
  rcases v with _ | i | ⟨i, g⟩
  · simp [pointBase, templateNumerator, templateExponent]
  · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hz m
    · simp [pointBase, templateNumerator, templateExponent]
    · exact hz _
    · simp only [pointBase, templateNumerator, templateExponent]
      split_ifs
      · exact hz m
      · simp
    · simp [pointBase, templateNumerator, templateExponent]
  · simp only [templateExponent, pow_zero, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _ <;>
      simp [pointBase, templateNumerator, apply_ite σ, -eval_map, eval_map_natCast]

end AbcNumberFields.DegreeFree.Calc
