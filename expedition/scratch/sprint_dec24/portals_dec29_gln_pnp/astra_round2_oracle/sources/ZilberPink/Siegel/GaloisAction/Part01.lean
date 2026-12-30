import ZilberPink.Siegel.AuxiliaryFunction.Statement
import ZilberPink.Siegel.AuxiliaryFunction.Basic

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.MarkingGaloisAction
open SiegelZilberPink.ScaleAuxiliaryFunction MvPolynomial

section
variable {σ F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
theorem v_poly (t : σ → F) {γ : Γ} (h1 : 1 ≤ γ) (ht : ∀ i, v (t i) ≤ γ) (f : MvPolynomial σ ℤ) :
    v (intPolyEval t f) ≤ γ ^ f.totalDegree := by
  change v (aeval t f) ≤ _
  rw [aeval_def, eval₂_eq]
  refine v.map_sum_le fun μ hμ => ?_
  rw [map_mul, map_prod]
  refine (mul_le_of_le_one_left' (intCast_mem v.integer (f.coeff μ))).trans ?_
  refine (Finset.prod_le_prod' (g := fun i => γ ^ μ i) fun i _ => by
    rw [map_pow]; exact pow_le_pow_left' (ht i) _).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right' h1 (le_totalDegree hμ)
theorem v_le {R : Type} [CommRing R] (j : R →+* F) {p : Polynomial R} (hp : p.Monic) {x : F} (e : p.eval₂ j x = 0)
    {δ : Γ} (hc : ∀ k, v (j (p.coeff k)) ≤ δ ^ (p.natDegree - k)) : v x ≤ δ := by
  by_contra! h
  have x0 : 0 < v x := zero_le.trans_lt h
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
    add_eq_zero_iff_eq_neg] at e
  have := v.map_sum_lt (s := Finset.range p.natDegree) (f := fun k => j (p.coeff k) * x ^ k)
    (pow_pos x0 p.natDegree).ne' fun k hk => by
      have hk := Finset.mem_range.1 hk
      rw [map_mul, map_pow, ← pow_sub_mul_pow (v x) hk.le]
      exact mul_lt_mul_of_pos_right ((hc k).trans_lt (pow_lt_pow_left₀ h zero_le (by omega))) (pow_pos x0 k)
  rw [e, Valuation.map_neg, map_pow] at this
  exact this.false
theorem v_deg (t : σ → F) {γ : Γ} (h1 : 1 ≤ γ) (ht : ∀ i, v (t i) ≤ γ) {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : p.Monic) {x : F} (e : p.eval₂ (intPolyEval t) x = 0) {D : ℕ}
    (hc : ∀ k, (p.coeff k).totalDegree ≤ (p.natDegree - k) * D) : v x ≤ γ ^ D :=
  v_le v _ hp e fun k => (v_poly v t h1 ht _).trans (by rw [← pow_mul, mul_comm]; exact pow_le_pow_right' h1 (hc k))
end

def toVal {k : Type} [Field k] (ν : AbsoluteValue k ℝ) (h : IsNonarchimedean ν) : Valuation k NNReal where
  toFun x := ⟨ν x, ν.nonneg x⟩
  map_zero' := NNReal.eq ν.map_zero
  map_one' := NNReal.eq ν.map_one
  map_mul' x y := NNReal.eq (ν.map_mul x y)
  map_add_le_max' x y := le_max_iff.2 (le_max_iff.1 (h x y))

theorem map_eqn {σ k F : Type} [Field k] [Field F] (e : k →+* F) (t : σ → k) (x : k)
    (p : Polynomial (MvPolynomial σ ℤ)) : e (p.eval₂ (intPolyEval t) x) = p.eval₂ (intPolyEval fun i => e (t i)) (e x) := by
  rw [Polynomial.hom_eval₂]
  congr 1
  exact ringHom_ext (fun n => by simp) fun i => by simp [intPolyEval]
theorem val_eqn {σ L F : Type} [Field L] [Field F] {T : σ → L} (φ : IntegralClosureRat T →+* F) {a : L} (h : a ∈ IntegralClosureRat T)
    {p : Polynomial (MvPolynomial σ ℤ)} (e : p.eval₂ (intPolyEval T) a = 0) :
    p.eval₂ (intPolyEval fun i => val φ (T i)) (val φ a) = 0 := by
  have m : ∀ f, intPolyEval T f ∈ IntegralClosureRat T := aeval_mem _ (apply_mem_integralClosureRat T)
  rw [← val_zero φ, ← e, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range,
    val_sum φ _ fun k _ => mul_mem (m _) (pow_mem h k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [val_mul φ (m _) (pow_mem h k), val_pow φ h]
  exact congrArg (· * _) (val_aeval φ (apply_mem_integralClosureRat T) _).symm
theorem min_eqn {σ L : Type} [Field L] [CharZero L] {T : σ → L} {a : L} {p : Polynomial (MvPolynomial σ ℤ)}
    (h : p.map (intPolyEval T) = (minpoly (K0 T) a).map (algebraMap (K0 T) L)) : p.eval₂ (intPolyEval T) a = 0 := by
  rw [← Polynomial.eval_map, h, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]

theorem star_of (h3 : H3) : MinpolyConstantTermBound := by
  intro σ L _ _ _ _ T hT F _ ev a D Y n Z ind hs dn h1 h2 e
  obtain ⟨p, -, -, hm, hc⟩ := h3 σ L T hT a hs.1
  have e1 := val_eqn ev hs.aq (min_eqn hm)
  rw [e, Polynomial.eval₂_at_zero] at e1
  have e2 := ind _ ((hc D _ (one_le_pow₀ one_le_two) hs 0).mono ((Nat.mul_le_mul_right D dn).trans h1) (by
    rw [← pow_succ', ← pow_mul, mul_comm]
    exact pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul_right _ dn).trans h2))) e1
  have e3 := congrArg (·.coeff 0) hm
  simp only [Polynomial.coeff_map, e2, map_zero] at e3
  exact (minpoly.coeff_zero_eq_zero (hT.isAlgebraic_field.isAlgebraic a).isIntegral).1
    ((map_eq_zero _).1 e3.symm)

theorem h6_of (p1 : P1) (h0 : H0) (h3 : H3) : H6 := by
  intro σ L _ _ _ _ T hT a D B hB
  have key : HasPolyHouseBound T a D B → ∃ p : Polynomial (MvPolynomial σ ℤ), p.Monic ∧
      p.map (intPolyEval T) = (minpoly (K0 T) a).map (algebraMap (K0 T) L) ∧
      ∀ k, (p.coeff k).totalDegree ≤ (p.natDegree - k) * D := fun hs =>
    let ⟨p, b, c, d, e⟩ := h3 σ L T hT a hs.1
    ⟨p, b, d, fun k => c ▸ (p1 _ _ _ _ (e D B hB hs k)).1⟩
  refine ⟨fun hs O γ h1 h2 => ?_, fun F k _ _ φ e t x ht hx => ?_⟩
  · obtain ⟨p, b, c, d⟩ := key hs
    exact v_deg _ T h1 h2 b (min_eqn c) d
  have tr : a ∈ AZ T → ∀ p : Polynomial (MvPolynomial σ ℤ), p.eval₂ (intPolyEval T) a = 0 → p.eval₂ (intPolyEval t) x = 0 :=
    fun h p c => (map_eq_zero e).1 (by rw [map_eqn, hx, funext ht]; exact val_eqn φ (mem_AQ_of_mem_AZ h) c)
  refine ⟨fun ν hν => ⟨fun h h1 => ?_, fun hs ρ h1 h2 => ?_⟩, fun hs ψ ρ h1 h2 => ?_⟩
  · obtain ⟨p, b, c⟩ := mem_integralClosureInt_iff_isIntegralElem.1 h
    exact v_le (toVal ν hν) _ b (tr h p c) (δ := 1) fun i =>
      (v_poly (toVal ν hν) t le_rfl h1 _).trans (by rw [one_pow, one_pow])
  · obtain ⟨p, b, c, d⟩ := key hs
    exact v_deg (toVal ν hν) t (γ := ⟨ρ, zero_le_one.trans h1⟩) h1 h2 b (tr hs.1 p (min_eqn c)) d
  · obtain ⟨p, b, c, -⟩ := key hs
    have al : Algebra.IsAlgebraic (K0 T) L := hT.isAlgebraic_field
    have : IsAlgClosure (K0 T) L := ⟨inferInstance, al⟩
    obtain ⟨φ', hφ⟩ := (h0 σ L T hT ℂ).1 fun i => ψ (t i)
    obtain ⟨a', -, r, e'⟩ := (h0 σ L T hT ℂ).2 φ' (p.map (intPolyEval T)) (ψ x) (b.map _)
      (fun i => by rw [Polynomial.coeff_map]; exact aeval_mem _ (apply_mem_integralClosureRat T) _) (by
        have := map_eqn ψ t x p
        rw [tr hs.1 p (min_eqn c), map_zero, Polynomial.eval₂_eq_sum_range, ← funext hφ] at this
        rw [this, b.natDegree_map]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Polynomial.coeff_map]; exact congrArg (· * _) (val_aeval φ' (apply_mem_integralClosureRat T) _))
    rw [c, Polynomial.eval_map, ← Polynomial.aeval_def] at r
    obtain ⟨s, rfl⟩ := minpoly.exists_algEquiv_of_root' (al.isAlgebraic a) r
    exact e' ▸ (hs.aut s).2 φ' ρ h1 fun i => by rw [hφ]; exact h2 i

end SiegelZilberPink.MarkingGaloisAction
