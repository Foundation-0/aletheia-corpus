/- Reading edition
Uses spanning criteria and hypotheses on derivations to select a nonzero minor and minor
ratios with nonsingular derivative matrix.
-/

module
public import P.Consequences.D.DerivationsAndTranscendenceBases
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.SpecializationStatement
open Module
open scoped Matrix

private theorem span_eq_top_of_trivial_annihilator {K ι T : Type} [Field K] [Fintype T] [DecidableEq T] (g : ι → T → K)
    (h : ∀ c : T → K, (∀ i, ∑ t, c t * g i t = 0) → c = 0) :
    Submodule.span K (Set.range g) = ⊤ := by
  by_contra hNonzero
  obtain ⟨f, hfNeZero, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hNonzero)
  have hc : (fun t => f fun k => if t = k then (1 : K) else 0) = 0 := h _ fun i => by
    have h1 : f (g i) = 0 := hf (Submodule.subset_span ⟨i, rfl⟩)
    rw [LinearMap.pi_apply_eq_sum_univ] at h1
    exact (Finset.sum_congr rfl fun t _ => by rw [smul_eq_mul, mul_comm]).trans h1
  apply hfNeZero
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
  simp [show ∀ t, (f fun k => if t = k then (1 : K) else 0) = 0 from fun t => congrFun hc t]

private theorem exists_det_ne_zero_of_annihilator {K ι T : Type} [Field K] [Fintype T] [DecidableEq T]
    (g : ι → T → K) (h : ∀ c : T → K, (∀ i, ∑ t, c t * g i t = 0) → c = 0) :
    ∃ I : T → ι, (Matrix.of fun t => g (I t)).det ≠ 0 := by
  obtain ⟨b, hbw, hSpanEq, hli⟩ := exists_linearIndependent K (Set.range g)
  have hTopLeSpanBasis : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → T → K)) := by
    rw [Subtype.range_coe, hSpanEq, span_eq_top_of_trivial_annihilator g h]
  let e : b ≃ T := (Basis.mk hli hTopLeSpanBasis).indexEquiv (Pi.basisFun K T)
  have hmem : ∀ t : T, ∃ j, g j = (e.symm t : T → K) := fun t => hbw (e.symm t).2
  refine ⟨fun t => (hmem t).choose, ?_⟩
  have hMatrixRowsEq : (Matrix.of fun t => g ((hmem t).choose)).row = fun t => (e.symm t : T → K) :=
    funext fun t => (hmem t).choose_spec
  have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp (by
    rw [hMatrixRowsEq]; exact hli.comp _ e.symm.injective)
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit).ne_zero

theorem exists_minor_ratios_det_ne_zero {E K T : Type} [Field E] [Field K] [Algebra E K] [Fintype T] [DecidableEq T]
    (ξ : T → K) (D : T → Derivation E K K) (hDualBasis10 : ∀ t t', D t (ξ t') = if t = t' then 1 else 0)
    (hDerivZero15 : ∀ D' : Derivation E K K, (∀ t, D' (ξ t) = 0) → D' = 0)
    {p m : ℕ} (V : Fin p → Fin m → K) (z : Fin m → K)
    (hinj : ∀ D' : Derivation E K K, (∀ i, ∑ l, V i l * D' (z l) = 0) → D' = 0)
    (hDerivCrit4 : ∀ D' : Derivation E K K, (∀ u : Derivation E K K, ∃ s : Derivation E K K,
      ∀ i, D' (∑ l, V i l * u (z l)) = ∑ l, V i l * s (z l)) → D' = 0) :
    ∃ J : Option T → T → Fin p,
      (Matrix.of fun t t' => ∑ l, V (J none t) l * D t' (z l)).det ≠ 0 ∧
      (Matrix.of fun s t : T => D t ((Matrix.of fun a b => ∑ l, V (J (some s) a) l * D b (z l)).det /
        (Matrix.of fun a b => ∑ l, V (J none a) l * D b (z l)).det)).det ≠ 0 := by
  classical
  let W : Fin p → Derivation E K K →ₗ[K] K := fun i =>
    { toFun := fun D' => ∑ l, V i l * D' (z l)
      map_add' := fun D' D'' => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c D' => by simp [Finset.mul_sum, mul_left_comm] }
  have hW : ∀ i D', W i D' = ∑ l, V i l * D' (z l) := fun _ _ => rfl
  have happ : ∀ (c : T → K) x, (∑ t, c t • D t) x = ∑ t, c t * D t x := by
    intro c x
    have := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := E) (A := K) (M := K))
      (fun t => c t • D t) Finset.univ) x
    simpa [Derivation.coeFnAddMonoidHom_apply] using this
  have hWLinearCombination : ∀ i (c : T → K), W i (∑ t, c t • D t) = ∑ t, c t * W i (D t) := by
    intro i c
    simp only [map_sum, map_smul, smul_eq_mul]
  have hli : ∀ c : T → K, ∑ t, c t • D t = 0 → c = 0 := by
    intro c hc
    funext t
    have := congrArg (fun d : Derivation E K K => d (ξ t)) hc
    simpa [happ, hDualBasis10, Finset.sum_ite_eq'] using this
  have hDerivExpansion : ∀ u : Derivation E K K, u = ∑ t, u (ξ t) • D t := by
    intro u
    refine (sub_eq_zero.1 (hDerivZero15 _ fun t => ?_))
    simp [happ, hDualBasis10, Finset.sum_ite_eq']
  let w : Fin p → T → K := fun i t => W i (D t)
  obtain ⟨J₀, hJ₀⟩ := exists_det_ne_zero_of_annihilator w fun c hc =>
    hli c (hinj _ fun i => by rw [← hW, hWLinearCombination]; exact hc i)
  let M₀ : Matrix T T K := Matrix.of fun t => w (J₀ t)
  have hDetNeZero : M₀.det ≠ 0 := hJ₀
  let c : Fin p → T → K := fun a q => (M₀.updateRow q (w a)).det / M₀.det
  have hRowExpansion : ∀ a t, w a t = ∑ q, c a q * M₀ q t := by
    intro a t
    have h := congrFun (Matrix.mulVec_cramer M₀ᵀ (w a)) t
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.det_transpose, Pi.smul_apply,
      smul_eq_mul, Matrix.cramer_transpose_apply] at h
    have hsum : ∑ q, c a q * M₀ q t = (∑ q, M₀ q t * (M₀.updateRow q (w a)).det) / M₀.det := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun q _ => by simp only [c]; ring
    rw [hsum, h]
    field_simp
  have hWExpansion : ∀ a (X : Derivation E K K), W a X = ∑ q, c a q * W (J₀ q) X := by
    intro a X
    rw [hDerivExpansion X]
    simp only [hWLinearCombination, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show W a (D t) = w a t from rfl, hRowExpansion a t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [M₀, w, Matrix.of_apply]
    ring
  have hKillCoeffsImpliesZero : ∀ D' : Derivation E K K, (∀ a q, D' (c a q) = 0) → D' = 0 := by
    intro D' hD'
    refine hDerivCrit4 D' fun u => ?_
    obtain ⟨y, hy⟩ : ∃ y : T → K, M₀ *ᵥ y = fun q => D' (W (J₀ q) u) :=
      ⟨M₀⁻¹ *ᵥ fun q => D' (W (J₀ q) u), by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hDetNeZero), Matrix.one_mulVec]⟩
    refine ⟨∑ t, y t • D t, fun i => ?_⟩
    rw [← hW, ← hW, hWExpansion i u, hWExpansion i, map_sum D']
    refine Finset.sum_congr rfl fun q _ => ?_
    have hDerivEqMulVec : D' (W (J₀ q) u) = (M₀ *ᵥ y) q := (congrFun hy q).symm
    rw [Derivation.leibniz, hD', smul_zero, add_zero, smul_eq_mul, hWLinearCombination, hDerivEqMulVec]
    simp only [Matrix.mulVec, dotProduct, M₀, w, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  obtain ⟨I, hI⟩ := exists_det_ne_zero_of_annihilator (fun coeffIndex : Fin p × T => fun t => D t (c coeffIndex.1 coeffIndex.2))
    fun x hx => hli x (hKillCoeffsImpliesZero _ fun a q => by rw [happ]; exact hx (a, q))
  have hUpdateRowEq : ∀ a q, M₀.updateRow q (w a) = Matrix.of fun t => w (Function.update J₀ q a t) := by
    intro a q
    ext t t'
    by_cases h : t = q
    · subst h
      simp [Matrix.updateRow_apply]
    · simp [Matrix.updateRow_apply, h, M₀]
  refine ⟨fun o => o.elim J₀ fun s => Function.update J₀ (I s).2 (I s).1, hJ₀, ?_⟩
  have hDetRatioMatrix : (Matrix.of fun s t : T =>
      D t ((Matrix.of fun a b => ∑ l, V (Function.update J₀ (I s).2 (I s).1 a) l * D b (z l)).det /
        (Matrix.of fun a b => ∑ l, V (J₀ a) l * D b (z l)).det)) =
      Matrix.of fun s t => D t (c (I s).1 (I s).2) := by
    ext s t
    show _ = D t ((M₀.updateRow (I s).2 (w (I s).1)).det / M₀.det)
    rw [hUpdateRowEq]
    rfl
  show (Matrix.of fun s t : T =>
      D t ((Matrix.of fun a b => ∑ l, V (Function.update J₀ (I s).2 (I s).1 a) l * D b (z l)).det /
        (Matrix.of fun a b => ∑ l, V (J₀ a) l * D b (z l)).det)).det ≠ 0
  rw [hDetRatioMatrix]
  exact hI

end ArithmeticResults.LogCotangent2.SpecializationStatement
