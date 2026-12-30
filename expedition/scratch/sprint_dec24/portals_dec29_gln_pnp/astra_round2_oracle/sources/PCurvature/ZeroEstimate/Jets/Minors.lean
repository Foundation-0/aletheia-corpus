import PCurvature.ZeroEstimate.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

namespace PCurvatureTheory.Zero.Jets

open PowerSeries Matrix

section

variable {κ R : Type*} [Field κ] [CommRing R] [Algebra κ R] (D : Derivation κ R R)

def lift : Derivation κ R⟦X⟧ R⟦X⟧ :=
  .mk' ⟨⟨termwise D, fun _ _ => by ext; simp [termwise]⟩, fun _ _ => by ext; simp [termwise]⟩ fun y z => by
    ext n
    rw [smul_eq_mul, smul_eq_mul, mul_comm z]
    simp [termwise, coeff_mul, Finset.sum_add_distrib, mul_comm (D _)]

@[simp] theorem coeff_lift (y : R⟦X⟧) (n : ℕ) : coeff n (lift D y) = D (coeff n y) := coeff_mk n fun n => D (coeff n y)

theorem exists_flow [Algebra ℚ R] : ∃ T : R →ₐ[κ] R⟦X⟧, ∀ x, constantCoeff (T x) = x ∧ coeff 1 (T x) = D x := by
  have := IsAddTorsionFree.of_module_rat R
  let T : R →ₗ[κ] R⟦X⟧ := ⟨⟨fun x => mk fun n => (n.factorial : ℚ)⁻¹ • (D.toLinearMap ^ n) x, fun _ _ => by ext; simp⟩,
    fun c _ => by ext; simp [smul_comm c]⟩
  have h0 (x) : constantCoeff (T x) = x := by simp [T]
  have h1 (x) : derivative (T x) = T (D x) := by
    ext n
    rw [coeff_derivative, mul_comm, ← Nat.cast_succ, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ]
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, smul_smul, pow_succ, Nat.factorial_succ]
    congr 1
    push_cast
    field_simp
  refine ⟨.ofLinearMap T (derivative.ext (by simp [h1]) (by simp [h0])) fun x y => ?_, fun x => ⟨h0 x, by simp [T]⟩⟩
  ext n
  induction n generalizing x y with
  | zero => simp [h0]
  | succ n ih =>
    have : coeff n (derivative (T (x * y))) = coeff n (derivative (T x * T y)) := by simp [h1, ih]
    rw [coeff_derivative, coeff_derivative, mul_comm, mul_comm (coeff _ _), ← Nat.cast_succ, ← nsmul_eq_mul, ← nsmul_eq_mul] at this
    exact nsmul_right_injective n.succ_ne_zero this

end

variable {κ K R β γ τ : Type*} [Field κ] [Field K] [Algebra κ K] [CommRing R] [Algebra κ R] [Algebra K R] [IsScalarTower κ K R]
  [Fintype β] [DecidableEq β] [Fintype γ] [Fintype τ]

def minors (v : β → γ → K) : Set K := Set.range fun o : β → γ => (Matrix.of fun b b' => v b' (o b)).det

theorem card_le_finrank (T : K →ₗ[κ] R) {s : Set K} (hs : s.Finite) {f : τ → R} (hf : LinearIndependent K f)
    (h : ∀ i, f i ∈ Submodule.span K (T '' s)) : Fintype.card τ ≤ s.finrank κ := by
  classical
  have := FiniteDimensional.span_of_finite κ hs
  obtain ⟨e, -, he, -⟩ := Submodule.exists_fun_fin_finrank_span_eq κ s
  have : Submodule.span K (T '' s) ≤ .span K (Set.range (T ∘ e)) := Submodule.span_le.2 <| Set.image_subset_iff.2 fun x hx =>
    Submodule.span_le_restrictScalars κ K _ (Set.range_comp T e ▸ Submodule.apply_mem_span_image_of_mem_span T (he.ge (Submodule.subset_span hx)))
  exact (linearIndependent_le_span_aux' f hf _ (Set.range_subset_iff.2 fun i => this (h i))).trans ((Fintype.card_range_le _).trans_eq (Fintype.card_fin _))

omit [IsScalarTower κ K R] in
theorem det_mem (T : K →ₐ[κ] R) (v ℓ : β → γ → K) : (Matrix.of fun b b' => ∑ o, ℓ b o • T (v b' o)).det ∈ Submodule.span K (T '' minors v) := by
  have : (Matrix.of fun b b' => ∑ o, ℓ b o • T (v b' o)).det = ∑ o : β → γ, (∏ b, ℓ b (o b)) • T (Matrix.of fun b b' => v b' (o b)).det := by
    let F := (detRowAlternating (n := β) (R := R)).toMultilinearMap.restrictScalars K
    refine (congrArg F (?_ : _ = fun b => ∑ o, ℓ b o • fun b' => T (v b' o))).trans ((F.map_sum _).trans (Finset.sum_congr rfl fun o _ => ?_))
    · funext b b'
      simp
    · rw [F.map_smul_univ, T.map_det]
      rfl
  exact this ▸ sum_mem fun o _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨o, rfl⟩, rfl⟩)

omit [IsScalarTower κ K R] in
theorem exists_leading (D : τ → Derivation κ K K) (ε : τ → R) (T : K →ₐ[κ] R⟦X⟧) (h0 : ∀ x, constantCoeff (T x) = x • 1)
    (h1 : ∀ x, coeff 1 (T x) = ∑ i, D i x • ε i) {v : β → γ → K}
    (h : LinearIndependent K fun (x : Option τ × β) o => x.1.elim (v x.2 o) fun i => D i (v x.2 o)) (σ : β → Option τ) :
    ∃ (n : ℕ) (g : R⟦X⟧), X ^ n * g ∈ Submodule.span K (T '' minors v) ∧ constantCoeff g = ∏ b, (σ b).elim 1 ε := by
  classical
  choose ℓ hℓ using fun b => (Submodule.mem_span_range_iff_exists_fun K).1
    ((span_flip_eq_top_iff_linearIndependent.2 h).ge (Submodule.mem_top (x := fun x => if (σ b, b) = x then 1 else 0)))
  have e0 (b b') : constantCoeff (∑ o, ℓ b o • T (v b' o)) = if σ b = none ∧ b = b' then 1 else 0 := by
    have : ∑ o, ℓ b o * v b' o = if σ b = none ∧ b = b' then 1 else 0 := by simpa [flip] using congrFun (hℓ b) (none, b')
    simp [h0, smul_smul, ← Finset.sum_smul, this]
  have e1 (b b') : coeff 1 (∑ o, ℓ b o • T (v b' o)) = ∑ i, if σ b = some i ∧ b = b' then ε i else 0 := by
    have (i : τ) : ∑ o, ℓ b o * D i (v b' o) = if σ b = some i ∧ b = b' then 1 else 0 := by simpa [flip] using congrFun (hℓ b) (some i, b')
    simp only [map_sum, coeff_smul, h1, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, this]
  have (b b' : β) : ∃ g, ∑ o, ℓ b o • T (v b' o) = X ^ (σ b).elim 0 (fun _ => 1) * g ∧ constantCoeff g = if b = b' then (σ b).elim 1 ε else 0 := by
    rcases hσ : σ b with _ | i
    · exact ⟨∑ o, ℓ b o • T (v b' o), by simp, by rw [e0]; simp [hσ]⟩
    · obtain ⟨g, hg⟩ := X_dvd_iff.2 ((e0 b b').trans (by simp [hσ]))
      have := e1 b b'
      rw [hg] at this
      exact ⟨g, by simpa using hg, by simpa [hσ, ite_and] using this⟩
  choose g hg hc using this
  refine ⟨∑ b, (σ b).elim 0 fun _ => 1, (Matrix.of g).det, ?_, ?_⟩
  · rw [← Finset.prod_pow_eq_pow_sum, ← det_mul_column]
    simpa only [hg, of_apply] using det_mem T v ℓ
  · rw [RingHom.map_det, ← det_diagonal]
    exact congrArg det (Matrix.ext hc)

theorem le_minors [CharZero K] {d N : ℕ} (D : Fin d → Derivation κ K K) {v : β → γ → K}
    (h : LinearIndependent K fun (x : Option (Fin d) × β) o => x.1.elim (v x.2 o) fun i => D i (v x.2 o)) (hN : d * N ≤ Fintype.card β) :
    N ^ d ≤ (minors v).finrank κ := by
  classical
  let ε (i : Fin d) : K⟦X⟧ := X ^ N ^ (i : ℕ)
  obtain ⟨T, h0, h1⟩ : ∃ T : K →ₐ[κ] K⟦X⟧⟦X⟧, (∀ x, constantCoeff (T x) = x • 1) ∧ ∀ x, coeff 1 (T x) = ∑ i, D i x • ε i := by
    obtain ⟨T, hT⟩ := exists_flow (∑ i, ε i • lift (D i))
    refine ⟨T.comp (IsScalarTower.toAlgHom κ K _), fun x => (hT _).1.trans (Algebra.algebraMap_eq_smul_one x), fun x => (hT (C x)).2.trans ?_⟩
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : lift (D i) (C x) = C (D i x) := by ext n; simp [coeff_C, apply_ite (D i)]
    simp [this, smul_eq_C_mul, mul_comm]
  obtain ⟨e⟩ : Nonempty (Fin d × Fin N ↪ β) := Function.Embedding.nonempty_of_card_le (by simpa using hN)
  have (m : Fin (N ^ d)) : ∃ (n : ℕ) (g : K⟦X⟧⟦X⟧), X ^ n * g ∈ Submodule.span K (T '' minors v) ∧ constantCoeff g = X ^ (m : ℕ) := by
    obtain ⟨α, rfl⟩ := finFunctionFinEquiv.surjective m
    obtain ⟨n, g, hg, hc⟩ := exists_leading D ε T h0 h1 h (Function.extend e (fun x => if x.2 < α x.1 then some x.1 else none) fun _ => none)
    refine ⟨n, g, hg, hc.trans ((Fintype.prod_of_injective e e.injective (fun x => if x.2 < α x.1 then ε x.1 else 1) _ (fun b hb => ?_) fun x => ?_).symm.trans ?_)⟩
    · rw [Function.extend_apply' _ _ _ hb]
      rfl
    · rw [e.injective.extend_apply]
      split_ifs <;> rfl
    · simp [Fintype.prod_prod_type, ← Finset.prod_filter (s := (Finset.univ : Finset (Fin N))), Finset.filter_gt_eq_Iio, ε, ← pow_mul', Finset.prod_pow_eq_pow_sum]
  choose n g hg hc using this
  refine (Fintype.card_fin _).ge.trans (card_le_finrank T.toLinearMap (Set.finite_range _) (Fintype.linearIndependent_iff.2 fun c rel m => ?_) hg)
  induction hm : n m using Nat.strong_induction_on generalizing m with | _ k ih =>
  subst hm
  have := congrArg (fun y => coeff (m : ℕ) (coeff (n m) y)) rel
  simp only [map_sum, coeff_smul, map_zero, coeff_X_pow_mul'] at this
  rw [Fintype.sum_eq_single m fun l hl => ?_] at this
  · simpa [hc] using this
  rcases lt_trichotomy (n l) (n m) with lt | eq | gt
  · simp [ih _ lt l rfl]
  · simp [eq, hc, coeff_X_pow, Fin.val_inj, hl.symm]
  · simp [gt.not_ge]

end PCurvatureTheory.Zero.Jets
