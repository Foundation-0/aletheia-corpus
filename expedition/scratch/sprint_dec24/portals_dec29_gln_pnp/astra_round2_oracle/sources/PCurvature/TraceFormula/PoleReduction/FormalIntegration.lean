import PCurvature.TraceFormula.PoleReduction.NewtonInterpolation
import PCurvature.TraceFormula.PoleReduction.SingularExpansions

namespace PCurvatureTheory.Trace.Poles
open Polynomial Finset Matrix Filter
open HahnSeries (ofPowerSeries)
open scoped PowerSeries LaurentSeries
noncomputable section
variable {ι : Type*} [Fintype ι]

section
variable {K : Type*} [Field K] {S : Sys K ι} {f : ι → K⟦X⟧}

def act (H : Matrix ι ι K⸨X⸩) : Module.End K (ι → K⸨X⸩) where
  toFun v := v ᵥ* H
  map_add' := add_vecMul H
  map_smul' x v := by
    funext j
    simp only [vecMul, dotProduct, Pi.smul_apply, ← HahnSeries.C_mul_eq_smul, Finset.mul_sum, mul_assoc, RingHom.id_apply]

theorem act_apply (H : Matrix ι ι K⸨X⸩) (v : ι → K⸨X⸩) : act H v = v ᵥ* H := rfl

theorem act_ge (H : Matrix ι ι K⸨X⸩) : ∀ᶠ c : ℕ in atTop, ∀ a v, (∀ i, v i ∈ ge K a) → ∀ j, act H v j ∈ ge K (a - c) := by
  filter_upwards [eventually_all.2 fun x : ι × ι => eventually_ge_atTop (H x.1 x.2).order.natAbs] with c hc a v hv j
  exact sum_mem fun i _ => ge_mul (hv i) (ge_order (H i j)) (by have := hc (i, j); dsimp at this; omega)

theorem rat_nabla (h : ∀ i, f i ∈ rat S.q) (j : ι) : nabla S f j ∈ rat S.q :=
  add_mem (rat_derivative (h j)) (sum_mem fun i _ => mul_mem (h i) (mul_mem ⟨1, 1, by simpa using q_mul_inv S⟩ (rat_coe _)))

variable [CharZero K] [DecidableEq ι]

theorem exists_frame (tame : S.Tame) (p : Option K) : ∃ (H : Matrix ι ι K⸨X⸩) (e : ι → ℚ), IsUnit H ∧ ∀ i j,
    ev p S.q * (HahnSeries.C (sign p) * (δ (H i j) + H i j * HahnSeries.C (e j : K))) =
      ev p (X - C (p.getD 0)) * ∑ l, ev p (S.A i l) * H l j := by
  have key {u : K[X]} {B : Matrix ι ι K[X]} (h : Puiseux u B) : ∃ (H : Matrix ι ι K⸨X⸩) (e : ι → ℚ), IsUnit H ∧ ∀ i j,
      ofPowerSeries ℤ K u * (δ (H i j) + H i j * HahnSeries.C (e j : K)) = ∑ l, ofPowerSeries ℤ K (B i l) * H l j := by
    obtain ⟨H, e, h0, h⟩ := h
    refine ⟨H.map (ofPowerSeries ℤ K), e, ?_, fun i j => ?_⟩
    · rwa [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero,
        map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective]
    have := congrArg (ofPowerSeries ℤ K) (congrFun₂ h i j)
    rw [Matrix.smul_apply, Matrix.add_apply, mul_diagonal, PowerSeries.algebraMap_apply, eq_ratCast] at this
    simpa only [Matrix.smul_apply, Matrix.mul_apply, map_apply, smul_eq_mul, δ_coe, map_mul, map_add, map_sum,
      HahnSeries.ofPowerSeries_C] using this
  cases p with
  | some s =>
    obtain ⟨H, e, h0, h⟩ := key (tame.2.1 s)
    refine ⟨H, e, h0, fun i j => ?_⟩
    simpa only [map_apply, Polynomial.coe_mul, map_mul, ← ev_some, coe_X, HahnSeries.ofPowerSeries_X, Option.getD_some, ev_self, sign,
      map_one, one_mul, Finset.mul_sum, mul_assoc] using h i j
  | none =>
    obtain ⟨H, e, h0, h⟩ := key tame.2.2
    refine ⟨H, e, h0, fun i j => mul_left_cancel₀ (a := HahnSeries.single (S.deg : ℤ) (1 : K)) (by simp) ?_⟩
    have h1 : S.q.natDegree ≤ S.deg := by unfold Sys.deg; omega
    have h2 (l) : (X * S.A i l).natDegree ≤ S.deg := natDegree_mul_le.trans (add_le_add natDegree_X_le
      (le_max_of_le_right (le_sup (f := fun x : ι × ι => (S.A x.1 x.2).natDegree) (mem_univ (i, l)))))
    have := h i j
    simp only [map_apply, Polynomial.coe_neg, map_neg, coe_reflect _ h1, coe_reflect _ (h2 _), map_mul, neg_mul, sum_neg_distrib, mul_assoc,
      ← Finset.mul_sum] at this
    simp only [sign, map_neg, map_one, Option.getD_none, map_zero, sub_zero]
    linear_combination -this

theorem exists_diagonal (tame : S.Tame) (p : Option K) : ∃ (H : Matrix ι ι K⸨X⸩) (e : ι → ℚ), IsUnit H ∧ ∀ f : ι → K⟦X⟧,
    (∀ i, f i ∈ rat S.q) → ∀ j (k : ℤ),
      (act H (at' p ∘ euler S (p.getD 0) f) j).coeff k = sign p * (k + e j) * (act H (at' p ∘ f) j).coeff k := by
  obtain ⟨H, e, h0, h⟩ := exists_frame tame p
  refine ⟨H, e, h0, fun f hf j k => ?_⟩
  have hq : S.q ≠ 0 := fun e => by simpa [e] using S.unit
  have h1 (l) : ev p S.q * at' p (euler S (p.getD 0) f l) =
      ev p S.q * (HahnSeries.C (sign p) * δ (at' p (f l))) + ev p (X - C (p.getD 0)) * ∑ i, ev p (S.A i l) * at' p (f i) := by
    have : S.q * nabla S f l = S.q * PowerSeries.derivative (f l) + ∑ i, S.A i l * f i := by
      rw [nabla_apply, mul_add, Finset.mul_sum]
      exact congrArg _ (sum_congr rfl fun i _ => by linear_combination f i * S.A i l * q_mul_inv S)
    replace := congrArg (at' p) this
    simp only [map_add, map_sum, at_coe_mul] at this
    rw [euler_apply, Pi.smul_apply, smul_eq_mul, at_coe_mul, ← at_derivative p hq (hf l), mul_left_comm, this]
    ring
  have : act H (at' p ∘ euler S (p.getD 0) f) j =
      HahnSeries.C (sign p) * (δ (act H (at' p ∘ f) j) + HahnSeries.C (e j : K) * act H (at' p ∘ f) j) := by
    apply mul_left_cancel₀ (ev_ne p hq)
    rw [← add_left_inj (∑ i, at' p (f i) * (ev p (X - C (p.getD 0)) * ∑ l, ev p (S.A i l) * H l j))]
    conv_rhs => enter [2]; equals ∑ l, H l j * (ev p (X - C (p.getD 0)) * ∑ i, ev p (S.A i l) * at' p (f i)) =>
      simp only [Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp only [act_apply, vecMul, dotProduct, Function.comp]
    rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [δ_mul]
    linear_combination H i j * h1 i - at' p (f i) * h i j
  rw [this, HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul]
  simp only [HahnSeries.coeff_smul, HahnSeries.coeff_add, coeff_scale, smul_eq_mul]
  ring

end

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K] [DecidableEq ι] {S : Sys K ι} {p : Option K}

structure Green (S : Sys K ι) (p : Option K) (G : (ι → K⟦X⟧) →ₗ[K] ι → K⸨X⸩) (c : ℕ) : Prop where
  order (a f) : (∀ i, at' p (f i) ∈ ge K a) → ∀ i, G f i ∈ ge K (a - c)
  back (f) : (∀ i, G f i ∈ ge K (-c)) → ∀ i, at' p (f i) ∈ ge K (-c - c)
  inv (f) : (∀ i, f i ∈ rat S.q) → ∀ i, at' p (f i) - G (nabla S f) i ∈ ge K (-c)
  bound : ∀ ε > 0, ∃ C, ∀ (n : ℕ) f b, (∀ i, f i ∈ poles S.q n) → (∀ i, GaussNormLe₃ b (f i)) →
    ∀ i, ∀ k < -(c : ℤ), ‖(G f i).coeff k‖ ≤ C * Real.exp (ε * n) * b

theorem exists_green (hq : Unital S.q) (apart : Apart S.q) (tame : S.Tame) (solvable : Solvable S) (hp : Place S.q p) :
    ∃ G c, Green S p G c := by
  obtain ⟨H, e, unit, diag⟩ := exists_diagonal tame p
  obtain ⟨H', inv⟩ := unit.exists_right_inv
  have inv' := mul_eq_one_comm.1 inv
  have h0 : S.q ≠ 0 := fun e => by simpa [e] using S.unit
  let y : K[X] := X - C (p.getD 0)
  have hy : ev p y ≠ 0 := ev_ne p (X_sub_C_ne_zero _)
  obtain ⟨c, hH, hH', hJ, hJ', he⟩ := ((act_ge H).and <| (act_ge H').and <| (act_ge (ev p y • H)).and <| (act_ge ((ev p y)⁻¹ • H')).and <|
    eventually_all.2 fun j => tendsto_natCast_atTop_atTop.eventually_gt_atTop (e j)).exists
  have ne (j) (k : ℤ) (hk : k < -c) : sign p * (k + e j : K) ≠ 0 := by
    have : (k : ℚ) < -c := by exact_mod_cast hk
    refine mul_ne_zero (by cases p <;> simp [sign]) ?_
    exact_mod_cast (by linarith [he j] : k + e j < 0).ne
  let J := act (ev p y • H) ∘ₗ (at' p).compLeft ι
  let W : Module.End K (ι → K⸨X⸩) := .pi fun j => scale (fun k => (sign p * (k + e j))⁻¹) ∘ₗ .proj j
  have eW (v j k) : (W v j).coeff k = (sign p * (k + e j))⁻¹ * (v j).coeff k := rfl
  have eJ (f) : J f = act H (at' p ∘ ((y : K⟦X⟧) • f)) := by
    funext j
    exact sum_congr rfl fun i _ => by simp [at_coe_mul]; ring
  have key (u f : ι → K⟦X⟧) (h : ∀ j, ∀ k < -(c : ℤ), (act H (at' p ∘ u) j).coeff k = (W (J f) j).coeff k) (i) :
      at' p (u i) - act H' (W (J f)) i ∈ ge K (-(c + c : ℕ)) := by
    have := hH' (-c) (act H (at' p ∘ u) - W (J f)) (fun j k hk => by simp [h j k hk]) i
    rw [map_sub, act_apply, act_apply, vecMul_vecMul, inv, vecMul_one] at this
    exact ge_mono this (by omega)
  refine ⟨act H' ∘ₗ W ∘ₗ J, c + c, fun a f hf i => ?_, fun f hf i => ?_, fun f hf => key _ _ fun j k hk => ?_, fun ε hε => ?_⟩
  · exact ge_mono (hH' (a - c) (W (J f)) (fun j k hk => mul_eq_zero_of_right _ (hJ a _ hf j k hk)) i) (by omega)
  · have h1 := hH _ (act H' (W (J f))) hf
    rw [act_apply, act_apply, vecMul_vecMul, inv', vecMul_one] at h1
    have h2 := hJ' _ (act (ev p y • H) (at' p ∘ f))
      (fun j k (hk : k < -(c + c : ℕ) - c) => (mul_eq_zero.1 (h1 j k hk)).resolve_left (inv_ne_zero (ne j k (by omega)))) i
    rw [act_apply, act_apply, vecMul_vecMul, Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ hy, inv, vecMul_one] at h2
    exact ge_mono h2 (by omega)
  · rw [eW, eJ, ← euler_apply, diag f hf, inv_mul_cancel_left₀ (ne j k hk)]
  obtain ⟨w, hw⟩ := Int.le.dest (hp.one_le h0)
  obtain ⟨C, -, hC⟩ := Mild.subexponentiallyInvertible_euler (fall_euler_le hq solvable (hp.norm_le hq apart)) (σ := sign p) (by cases p <;> simp [sign]) e he
    (ε / (1 + w)) (by positivity)
  refine ⟨C, fun n f b hf hb i k hk => ?_⟩
  obtain ⟨P, hP, eP⟩ := hC (n * (1 + w))
  have poly (P : K[X]) : (∀ i, aeval (euler S (p.getD 0)) P ((y : K⟦X⟧) • f) i ∈ rat S.q) ∧ ∀ j (k : ℤ),
      (act H (at' p ∘ aeval (euler S (p.getD 0)) P ((y : K⟦X⟧) • f)) j).coeff k = P.eval (sign p * (k + e j)) * (J f j).coeff k := by
    have E (u : ι → K⟦X⟧) : at' p ∘ u = (at' p).compLeft ι u := rfl
    induction P using Polynomial.induction_on with
    | C x =>
      simp only [aeval_C, Module.algebraMap_end_apply, eJ, E, LinearMap.map_smul, eval_C]
      exact ⟨fun i => Subalgebra.smul_mem _ (mul_mem (rat_coe y) (rat_of_poles (hf i))) x, fun _ _ => rfl⟩
    | add P R hP hR =>
      simp only [map_add, LinearMap.add_apply, eval_add, add_mul, ← hP.2, ← hR.2, E]
      exact ⟨fun i => add_mem (hP.1 i) (hR.1 i), fun _ _ => rfl⟩
    | monomial m x ih =>
      rw [pow_succ, ← mul_assoc, mul_comm _ X, map_mul, aeval_X, Module.End.mul_apply]
      refine ⟨fun i => mul_mem (rat_coe y) (rat_nabla ih.1 i), fun j k => ?_⟩
      rw [diag _ ih.1, ih.2, eval_mul (p := X), eval_X, ← mul_assoc]
  have := key (aeval (euler S (p.getD 0)) P ((y : K⟦X⟧) • f)) f (fun j l hl => by
    rw [(poly P).2, eW]
    by_cases h : l < -(n * weight S.q p) - c
    · rw [show (J f j).coeff l = 0 from hJ _ _ (fun i => ge_of_poles h0 (hf i) p) j l h, mul_zero, mul_zero]
    · rw [eq_inv_of_mul_eq_one_right (eP _ ⟨j, l, by push_cast; rw [hw]; omega, hl.le, rfl⟩)]) i k hk
  rw [HahnSeries.coeff_sub, sub_eq_zero] at this
  refine (congrArg norm this).ge.trans ((hp.bd hq apart tame.1 ((poly P).1 i)
    (hP _ b (fun i => (le_linear (hp.norm_le hq apart)).one_mul (hb i)) i) k).trans (le_of_eq ?_))
  congr 3; push_cast; field_simp

end
end PCurvatureTheory.Trace.Poles
