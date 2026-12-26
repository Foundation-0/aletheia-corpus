/- Reading edition
Establishes evaluation and degree bounds for polynomials over algebraic integers, lifts
them to the weighted cone ring, and combines integer-combination projections with growth
hypotheses to prove effective algebraic multiplier bounds.
-/

import P.PureShimura.P.PolynomialSizeAndChartStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.H.F
open MvPolynomial W W.Closure4 A V K
open BoundedIntegralClosure (AlgebraicIntegers)
open Siegel2.F (AlgNumbers)

variable {κ Λ : Type} [Fintype κ] {e : ℕ} {ω v : κ → ℂ} {j : Fin e → κ} {B B' : ℝ} {Q Q' : ℕ} {f g : MvPolynomial κ AlgebraicIntegers}
theorem queryKey : AlgebraicIntegers ≤ AlgNumbers.toSubring := fun _ h => mem_algebraicClosure_iff.2 (IsIntegral.tower_top h).isAlgebraic
theorem eval_eq_zero_of_mem_padded (h : evalAlgebraic ω f = 0) (m : v ∈ paddedTensor ω) : evalAlgebraic v f = 0 := by
  have a : ∀ v : κ → ℂ, aeval v (map (show AlgebraicIntegers →+* AlgNumbers from Subring.inclusion queryKey) f) = evalAlgebraic v f := fun v => by
    rw [aeval_def, eval₂_map]; rfl
  exact (a v).symm.trans (mem_zero_locus_defining_ideal_iff.1 m _ ((a ω).trans h))
theorem evalAlgHom2 {R : Type} [CommRing R] (φ : MvPolynomial κ AlgebraicIntegers →+* R) (P : Polynomial (MvPolynomial (Fin e) AlgebraicIntegers)) (o : κ) :
    φ (P.eval₂ (rename j).toRingHom (X o)) = P.eval₂ (eval₂Hom (φ.comp C) fun i => φ (X (j i))) (φ (X o)) :=
  (Polynomial.hom_eval₂ _ _ _ _).trans (congrArg (P.eval₂ · _) (ringHom_ext (by simp) (by simp)))
theorem eval_eval2_rename (P : Polynomial (MvPolynomial (Fin e) AlgebraicIntegers)) (o : κ) :
    evalAlgebraic v (P.eval₂ (rename j).toRingHom (X o)) = P.eval₂ (evalAlgebraic (v ∘ j)) (v o) := by
  rw [evalAlgHom2, eval₂Hom_comp_C]; simp only [eval₂Hom_X']; rfl
abbrev domainActionMatrix : MvPolynomial κ AlgebraicIntegers →+* MvPolynomial κ ℂ := map AlgebraicIntegers.subtype
theorem eval_map_algInt_eq : eval v (domainActionMatrix f) = evalAlgebraic v f := eval_map _ _ _
theorem jet_block_map_eq_top (hi : AlgebraicIndependent AlgNumbers (ω ∘ j)) (h : ∀ o, IntegralRootBound B Q (ω o) (ω ∘ j)) : ∀ x, ∃ v ∈ paddedTensor ω, v ∘ j = x := exists_mem_comp_eq hi fun o =>
  let ⟨P, a, b, _⟩ := h o
  ⟨_, a.map domainActionMatrix, fun v m => (Polynomial.eval₂_map _ _ _).trans ((congrArg (P.eval₂ · _) (RingHom.ext fun _ => eval_map_algInt_eq)).trans
    ((eval_eval2_rename P o).symm.trans (eval_eq_zero_of_mem_padded ((eval_eval2_rename P o).trans b) m)))⟩

theorem SizeAtMost2.mono (h : SizeAtMost2 B Q f) (a : B ≤ B') (b : Q ≤ Q') : SizeAtMost2 B' Q' f := ⟨h.1.trans b, fun σ v => (h.2 σ v).trans (by
  gcongr; exact le_add_of_nonneg_right (norm_nonneg _))⟩
theorem SizeAtMost2.mul (h : SizeAtMost2 B Q f) (h' : SizeAtMost2 B' Q' g) : SizeAtMost2 (B + B') (Q + Q') (f * g) := ⟨(totalDegree_mul _ _).trans (add_le_add h.1 h'.1),
  fun σ v => by
    rw [map_mul, norm_mul, Real.exp_add, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h.2 σ v) (h'.2 σ v) (norm_nonneg _) (by positivity)⟩
theorem SizeAtMost2.abelianProd {s : Finset Λ} {f : Λ → MvPolynomial κ AlgebraicIntegers} (h : ∀ i, SizeAtMost2 B Q (f i)) : SizeAtMost2 (s.card * B) (s.card * Q) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s n ih => simpa only [Finset.prod_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add_one_mul, add_comm] using SizeAtMost2.mul (h a) ih
instance : Algebra.IsIntegral ℤ AlgebraicIntegers := ⟨fun x => (isIntegral_algHom_iff AlgebraicIntegers.subtype.toIntAlgHom Subtype.val_injective).1 x.2⟩
theorem hValNe (h : ∀ o, IntegralRootBound B Q (ω o) (ω ∘ j)) (hBNonneg : 0 ≤ B) (m : v ∈ paddedTensor ω) {n : Fin e → ℕ} {G : ℕ} (l : ∀ i, n i ≤ G)
    (a : v ∘ j = fun i => (n i : ℂ)) (s : SizeAtMost2 B' Q' f) : IsBoundedAlgebraic (B' + Q' * (B + Q * G + 1)) (evalAlgebraic v f) := by
  have z : ∀ {τ : Type} [Fintype τ] (u : τ → AlgebraicIntegers), evalAlgebraic (fun i => (u i : ℂ)) = AlgebraicIntegers.subtype.comp (eval u) := fun u =>
    ringHom_ext (by simp) fun i => (eval₂Hom_X' _ _ i).trans (congrArg AlgebraicIntegers.subtype (eval_X i)).symm
  have y : ∀ {τ : Type} [Fintype τ] (σ : ℂ ≃+* ℂ) (u : τ → ℂ), σ.toRingHom.comp (evalAlgebraic u) = evalConjugate σ (σ ∘ u) := fun σ u => comp_eval₂Hom _ _ _
  choose P p1 p2 hStep16 using h
  replace p2 := fun o => (eval_eval2_rename (P o) o).symm.trans (eval_eq_zero_of_mem_padded ((eval_eval2_rename (P o) o).trans (p2 o)) m)
  rw [a] at p2
  have i : ∀ o, v o ∈ AlgebraicIntegers := fun o => isIntegral_trans (A := AlgebraicIntegers) _ ⟨_, (p1 o).map (eval fun i => (n i : AlgebraicIntegers)),
    (Polynomial.eval₂_map _ _ _).trans ((congrArg (Polynomial.eval₂ · _ _) (z _).symm).trans (p2 o))⟩
  refine ⟨(DFunLike.congr_fun (z fun o => ⟨_, i o⟩) f).symm ▸ (eval _ f).2, fun σ => (congrArg norm (DFunLike.congr_fun (y σ v) f)).trans_le
    ((s.2 σ _).trans ?_)⟩
  have : ‖σ ∘ v‖ ≤ Real.exp (B + Q * G) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun o => (hStep16 o σ _ _ (by
    rw [← y]; exact (Polynomial.hom_eval₂ _ _ σ.toRingHom _).symm.trans (by rw [p2, map_zero]))).trans (by
      rw [Real.exp_add, Real.exp_nat_mul]
      gcongr
      linarith [Real.add_one_le_exp G, (pi_norm_le_iff_of_nonneg (x := σ ∘ fun i => (n i : ℂ)) G.cast_nonneg).2 fun i => by simpa using l i])
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_add _ 1]
  gcongr
  nlinarith [Real.add_one_le_exp 1, Real.one_le_exp (show 0 ≤ B + Q * G by positivity)]

abbrev w0 : Option κ → ℕ := fun o => o.elim 1 fun _ => 0
abbrev parameterCoord (v : κ → ℂ) : Option κ → ℂ := fun o => o.elim 1 v
def homogenizeWithVar (k : ℕ) (f : MvPolynomial κ AlgebraicIntegers) : MvPolynomial (Option κ) ℂ := X none ^ k * eval₂Hom (C.comp AlgebraicIntegers.subtype) (X ∘ some) f
theorem lift_isWeightedHomogeneous (k : ℕ) (f : MvPolynomial κ AlgebraicIntegers) : IsWeightedHomogeneous w0 (homogenizeWithVar k f) k := by
  have : IsWeightedHomogeneous w0 (eval₂Hom (C.comp AlgebraicIntegers.subtype) (X ∘ some) f) 0 := by
    induction f using MvPolynomial.induction_on with
    | C a => rw [eval₂Hom_C]; exact isWeightedHomogeneous_C _ _
    | add p q a b => rw [map_add]; exact a.add b
    | mul_X p o a => rw [map_mul, eval₂Hom_X']; exact a.mul (isWeightedHomogeneous_X ℂ w0 (some o))
  simpa [homogenizeWithVar] using ((isWeightedHomogeneous_X ℂ w0 none).pow k).mul this
theorem algHom_homogenize (χ : MvPolynomial (Option κ) ℂ →ₐ[ℂ] ℂ) (k : ℕ) (f : MvPolynomial κ AlgebraicIntegers) :
    χ (homogenizeWithVar k f) = χ (X none) ^ k * evalAlgebraic (fun o => χ (X (some o))) f := by
  rw [homogenizeWithVar, map_mul, map_pow]
  exact congrArg _ (DFunLike.congr_fun (ringHom_ext (f := χ.toRingHom.comp _) (by simp) (by simp)) f)
theorem eval_lift_eq_evalIntPoly (k : ℕ) (f : MvPolynomial κ AlgebraicIntegers) : eval (parameterCoord v) (homogenizeWithVar k f) = evalAlgebraic v f := by simpa using algHom_homogenize (aeval (parameterCoord v)) k f
theorem eq_zero_iff2 {k : ℕ} : toCoordinateRing4 (paddedTensor ω) w0 parameterCoord (homogenizeWithVar k f) = 0 ↔ evalAlgebraic ω f = 0 := by
  simp only [cone_hom_eq_zero_iff_of_weightedHom (lift_isWeightedHomogeneous k f), eval_lift_eq_evalIntPoly]
  exact ⟨fun h => h _ (self_mem ω), fun h _ => eval_eq_zero_of_mem_padded h⟩
theorem totalDegree_int_combo_le [Fintype Λ] {τ : Type} (M : τ → Λ → ℤ) {b : Λ → MvPolynomial κ ℂ} (h : ∀ i, (b i).totalDegree ≤ Q) (t : τ) :
    (ignoreExtra M b t).totalDegree ≤ Q := totalDegree_finsetSum_le fun i _ => zsmul_eq_mul (b i) _ ▸ (totalDegree_smul_le _ _).trans (h i)
theorem totalDegree_map_algInt_le (h : f.totalDegree ≤ Q) : (domainActionMatrix f).totalDegree ≤ Q := (Finset.sup_mono (support_map_subset _ _)).trans h

abbrev Φ (ω : κ → ℂ) := toCoordinateRing4 (paddedTensor ω) w0 parameterCoord
theorem hom_isSaturated {𝔄 : Type} [CommRing 𝔄] [Algebra ℂ 𝔄] {φ : MvPolynomial (Option κ) ℂ →ₐ[ℂ] 𝔄} (z : ∀ {k f}, φ (homogenizeWithVar k f) = 0 ↔ evalAlgebraic ω f = 0)
    (hd : ∀ o, IntegralRootBound B Q (ω o) (ω ∘ j)) {b : Option Λ → MvPolynomial κ AlgebraicIntegers} (exists_injective_family_of_distinct_fibers : evalAlgebraic ω (b none) ≠ 0)
    (hx : ∀ i, ∃ l l', evalAlgebraic ω (b l') ≠ 0 ∧ evalAlgebraic ω ((b l' - b l) * X (j i) - b l') = 0) (T : Subalgebra ℂ 𝔄) (c : Closure4.approxClosure T)
    (t : ∀ x, ∀ y ∈ T, y ≠ 0 → y * x ∈ T → x ∈ T) (r : ∀ i, φ (homogenizeWithVar 1 (b i)) ∈ T) (o : Option κ) : φ (X o) ∈ T := by
  obtain ⟨ψ, l, c', x'⟩ : ∃ ψ : MvPolynomial κ AlgebraicIntegers →+* 𝔄, (∀ k f, φ (homogenizeWithVar k f) = φ (X none) ^ k * ψ f) ∧
      (∀ a, ψ (C a) = algebraMap ℂ 𝔄 a) ∧ ∀ o, ψ (X o) = φ (X (some o)) := ⟨φ.toRingHom.comp (eval₂Hom (C.comp AlgebraicIntegers.subtype) (X ∘ some)),
    fun k f => by rw [homogenizeWithVar, map_mul, map_pow]; rfl, fun a => (congrArg φ (eval₂Hom_C _ _ a)).trans (φ.commutes _),
    fun o => congrArg φ (eval₂Hom_X' _ _ o)⟩
  have x : ∀ i, ψ (X (j i)) ∈ T := fun i => by
    obtain ⟨l₁, l₂, n, q⟩ := hx i
    replace q : (φ (homogenizeWithVar 1 (b l₂)) - φ (homogenizeWithVar 1 (b l₁))) * ψ (X (j i)) = φ (homogenizeWithVar 1 (b l₂)) := by
      have := (z (k := 1)).2 q
      simp only [l, map_sub, map_mul] at this ⊢
      linear_combination this
    exact t _ _ (sub_mem (r _) (r _)) (left_ne_zero_of_mul (q.trans_ne (mt z.1 n))) (by rw [q]; exact r _)
  have y : ∀ o, ψ (X o) ∈ T := fun o => c _ (by
    obtain ⟨P, p1, p2, -⟩ := hd o
    refine ⟨_, p1.map (eval₂Hom ((algebraMap ℂ T).comp AlgebraicIntegers.subtype) fun i => ⟨_, x i⟩), ?_⟩
    have := (z (k := 0)).2 ((eval_eval2_rename P o).trans p2)
    rw [l, pow_zero, one_mul, evalAlgHom2, show ψ.comp C = (algebraMap ℂ _).comp AlgebraicIntegers.subtype from RingHom.ext c'] at this
    rw [Polynomial.eval₂_map, comp_eval₂Hom]
    exact this)
  have w : ∀ f, ψ f ∈ T := fun f => f.induction_on (motive := (ψ · ∈ T)) (fun a => by rw [c']; exact T.algebraMap_mem _)
    (fun _ _ a b => by rw [map_add]; exact add_mem a b) fun _ o a => by rw [map_mul]; exact mul_mem a (y o)
  cases o with
  | none =>
    have := r none
    rw [l, pow_one, mul_comm] at this
    exact t _ _ (w _) (right_ne_zero_of_mul ((l 1 _).symm.trans_ne (mt z.1 exists_injective_family_of_distinct_fibers))) this
  | some o => exact x' o ▸ y o
variable (ω) in
def GrowthDominated (a p h : MvPolynomial κ AlgebraicIntegers) (b : Option Λ → MvPolynomial κ AlgebraicIntegers) (k k' : ℕ) : Prop := ∀ N₀, ∃ N ≥ N₀, ∃ K ≥ 0, ∀ v ∈ paddedTensor ω,
  evalAlgebraic v (b none) ≠ 0 → evalAlgebraic v p ≠ 0 → ∀ ρ : ℝ, (∀ l, ‖evalAlgebraic v (b l) / evalAlgebraic v (b none)‖ ≤ ρ) →
    ‖evalAlgebraic v a / evalAlgebraic v (b none) ^ k‖ ^ N * ‖evalAlgebraic v p‖ ≤ K * ρ ^ (k * N + k') * ‖evalAlgebraic v h‖
variable {a p h : MvPolynomial κ AlgebraicIntegers} {b : Option Λ → MvPolynomial κ AlgebraicIntegers} {Δ k k' : ℕ}
theorem tagCoordMap (H : GrowthDominated ω a p h b k k') (N₀ : ℕ) : ∃ N ≥ N₀, ∀ R : ℝ, ∃ K ≥ 0, ∀ χ : CoordinateRing5 (paddedTensor ω) w0 parameterCoord →ₐ[ℂ] ℂ,
    χ (Φ ω (homogenizeWithVar (k' + 1) (b none ^ k' * (b none * p)))) ≠ 0 → (∀ i, ‖χ (Φ ω (homogenizeWithVar 1 (b i)))‖ ≤ R) →
      ‖χ (Φ ω (homogenizeWithVar k a))‖ ^ N * ‖χ (Φ ω (homogenizeWithVar (k' + 1) (b none ^ k' * (b none * p))))‖ ≤ K * ‖χ (Φ ω (homogenizeWithVar 0 h))‖ := by
  obtain ⟨N, n, K, K0, H⟩ := H N₀
  refine ⟨N, n, fun R => ⟨K * |R| ^ (k * N + k' + 1), by positivity, fun χ => ?_⟩⟩
  have l : ∀ k f, χ (Φ ω (homogenizeWithVar k f)) = _ := algHom_homogenize (χ.comp (Φ ω))
  have m : (fun o => (χ.comp (Φ ω)) (X (some o))) ∈ paddedTensor ω := fun P q => by
    have := congrArg χ ((cayley_eq_iff (P := rename some P)).2 (by
      rintro _ ⟨v, m, l, rfl⟩
      simpa [eval_rename, Function.comp_def] using mem_iff_vanishes_on_zeroLocus.1 q v m))
    rwa [map_zero, ← AlgHom.comp_apply, aeval_unique (χ.comp _), aeval_rename] at this
  simp only [l]
  replace H := H _ m
  generalize (fun o => (χ.comp (Φ ω)) (X (some o))) = v at H ⊢
  generalize (χ.comp (Φ ω)) (X none) = u
  simp only [map_mul, map_pow, ne_eq, mul_eq_zero, not_or, pow_eq_zero_iff k'.succ_ne_zero, pow_one, pow_zero, one_mul, norm_mul, norm_pow]
  rintro ⟨u0, -, n0, p0⟩ r
  have u1 := norm_pos_iff.2 u0
  have n1 := norm_pos_iff.2 n0
  have := H n0 p0 (|R| / (‖u‖ * ‖evalAlgebraic v (b none)‖)) fun l => by
    rw [norm_div, ← mul_div_mul_left _ _ u1.ne']
    gcongr
    exact (r l).trans (le_abs_self R)
  rw [norm_div, norm_pow] at this
  calc _ = (‖evalAlgebraic v a‖ / ‖evalAlgebraic v (b none)‖ ^ k) ^ N * ‖evalAlgebraic v p‖ * (‖u‖ * ‖evalAlgebraic v (b none)‖) ^ (k * N + k') * (‖u‖ * ‖evalAlgebraic v (b none)‖) := by
        simp only [div_pow, mul_pow, pow_add, pow_mul]; field_simp
    _ ≤ K * (|R| / (‖u‖ * ‖evalAlgebraic v (b none)‖)) ^ (k * N + k') * ‖evalAlgebraic v h‖ * (‖u‖ * ‖evalAlgebraic v (b none)‖) ^ (k * N + k') * |R| := by
        gcongr; exact (r none).trans (le_abs_self R)
    _ = _ := by rw [div_pow, pow_succ]; field_simp
theorem algebraicIndependent_lift_coords (h : ∀ x, ∃ v ∈ paddedTensor ω, v ∘ j = x) : AlgebraicIndependent ℂ fun t => Φ ω (homogenizeWithVar 1 ((Fin.cons 1 (X ∘ j) : Fin (e + 1) → _) t)) :=
  (algebraicIndependent_iff2 fun _ => lift_isWeightedHomogeneous 1 _).2 fun J P q r => (mul_eq_zero.1 (MvPolynomial.funext (p := X 0 * P) fun y => by
    by_cases hyPos : y 0 = 0
    · simp [hyPos]
    obtain ⟨v, m, c⟩ := h fun i => y i.succ / y 0
    rw [map_mul, eval_eq_zero_on_cone_closure q r fun P t => t y ⟨v, m, y 0, funext (Fin.cases (by simp [eval_lift_eq_evalIntPoly]) fun i => by
      simp [eval_lift_eq_evalIntPoly, show v (j i) = _ from congrFun c i, mul_div_cancel₀ _ hyPos])⟩, mul_zero, map_zero])).resolve_left (X_ne_zero 0)
theorem growth_and_integrality [Fintype Λ] (hi : AlgebraicIndependent AlgNumbers (ω ∘ j)) (hd : ∀ o, IntegralRootBound B Q (ω o) (ω ∘ j))
    (dg : DegreeBound4 (paddedTensor ω) 1 (fun v i => evalAlgebraic v (b i)) e Δ) (exists_injective_family_of_distinct_fibers : evalAlgebraic ω (b none) ≠ 0) (p0 : evalAlgebraic ω p ≠ 0)
    (hx : ∀ i, ∃ l l', evalAlgebraic ω (b l') ≠ 0 ∧ evalAlgebraic ω ((b l' - b l) * X (j i) - b l') = 0) (H : GrowthDominated ω a p h b k k') :
    ∃ M : Fin (e + 1) → Option Λ → ℤ, (∀ t, ∑ i, |M t i| ≤ (2 * (((e + 1) * (Δ * (e + 1) ^ e * 1) : ℕ) + 1)) ^ Fintype.card (Option Λ)) ∧
      IsNondegenerate2 (paddedTensor ω) (fun v => ignoreExtra M fun i => evalAlgebraic v (b i)) ∧ Int (paddedTensor ω) Set.univ k (evalAlgebraic · a) fun v => ignoreExtra M fun i => evalAlgebraic v (b i) := by
  have : IsDomain (CoordinateRing5 (paddedTensor ω) w0 parameterCoord) := cone_ring_isDomain (by
    rw [show parameterCoord = fun v (o : Option κ) => eval v (o.elim 1 X) by funext v o; cases o <;> simp]
    exact isAnalyticallyIrreducible_eval ω w0 _) ⟨_, self_mem ω⟩
  have : Algebra.FiniteType ℂ (CoordinateRing5 (paddedTensor ω) w0 parameterCoord) := .of_surjective _ cone_hom_surjective
  obtain ⟨M, m1, rho_inv_mul_rho⟩ := proj (τ := Fin (e + 1)) (fun i => Φ ω (homogenizeWithVar 1 (b i))) ((e + 1) * (Δ * (e + 1) ^ e * 1)) (fun M i => by
    obtain ⟨F, f1, f2, -, hFSpec⟩ := count2 dg 1 (fun o => o.elim (X i) (ignoreExtra M X)) fun o => by
      cases o
      exacts [isWeightedHomogeneous_X ℂ _ i, weighted_homogeneous_intComb _ M _ (isWeightedHomogeneous_X ℂ _) _]
    rw [show (fun o : Option (Fin (e + 1)) => o.elim 1 fun _ => 1) = 1 by funext o; cases o <;> rfl] at f2
    refine ⟨F, f1, f2, ?_⟩
    simp only [← eval_lift_eq_evalIntPoly 1] at hFSpec
    replace hFSpec := toCoordinateRing_eq_zero_iff.2 ((aeval_component_zero _ w0 parameterCoord (fun i => lift_isWeightedHomogeneous 1 (b i)) _).trans hFSpec)
    simpa only [AlgHom.comp_apply, aeval_X, map_closure2] using aeval_option_map_eq_zero ((Φ ω).comp (aeval fun i => homogenizeWithVar 1 (b i))) hFSpec) Finset.univ
  have s := weighted_homogeneous_intComb w0 M _ fun i => lift_isWeightedHomogeneous 1 (b i)
  obtain ⟨a1, G, a2, a3, hGSpec⟩ := alg_indep_and_monic_of_growth _ _ (algebraicIndependent_lift_coords (jet_block_map_eq_top hi hd)) _ (fun T c t i => rho_inv_mul_rho T c t i (Finset.mem_univ i))
    (fun T c t r => gen T (hom_isSaturated eq_zero_iff2 hd exists_injective_family_of_distinct_fibers hx T c t r)) _ _ _
    (mt eq_zero_iff2.1 (by simp only [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero _ exists_injective_family_of_distinct_fibers) (mul_ne_zero exists_injective_family_of_distinct_fibers p0))) (tagCoordMap H)
  refine ⟨M, m1, ?_, (leading_component_mem_growthLift a2 rfl a3).int fun v m => ?_⟩
  · have := (algebraicIndependent_iff2 s).1 ((funext (map_closure2 (Φ ω) M fun i => homogenizeWithVar 1 (b i))).symm ▸ a1)
    simp only [map_closure2, eval_lift_eq_evalIntPoly] at this
    exact this
  have : cone2 (paddedTensor ω) w0 parameterCoord (aeval (fun o : Option _ => o.elim (homogenizeWithVar k a) (ignoreExtra M fun i => homogenizeWithVar 1 (b i))) G) = 0 := toCoordinateRing_eq_zero_iff.1
    ((DFunLike.congr_fun (comp_aeval _ (Φ ω)) G).trans ((congrArg (aeval · G) (funext fun o => by
      cases o; exacts [rfl, map_closure2 _ _ _ _])).trans hGSpec))
  rw [aeval_component_zero (w' := optionWeights k) _ _ _ fun o => by cases o; exacts [lift_isWeightedHomogeneous k a, s _]] at this
  refine Eq.trans (congrArg (eval · _) ?_) ((cone_coeff2 _ _ _ G ⟨v, m⟩ _).symm.trans (congrArg (Polynomial.coeff · _) (congrFun this _)))
  funext o; cases o <;> simp only [Option.elim, map_closure2, eval_lift_eq_evalIntPoly]

section
variable {R : Type} [CommSemiring R] (e r c : ℕ) (Y : R)
def specializationGrowthFactor : R := Y ^ r * (Y * r * Y + 1) ^ e
def b1 : R := Y * (2 * ((e + 1) * (specializationGrowthFactor e r Y * (e + 1) ^ e * 1) + 1))
def inducedMap : R := (e + 1) * (specializationGrowthFactor e r Y * (e + 1) ^ e * (specializationGrowthFactor e r Y + Y + 2) ^ c)
def rowSchedule : R := (specializationGrowthFactor e r Y + Y + (e + 1) + (b1 e r Y + (Y + Y * (Y + Y * inducedMap e r c Y + 1))) + 2) ^ c + Y * b1 e r Y
end
theorem exists_bounded_algebraic_multiplier_of_growthDominated (e : ℕ) : ∃ c : ℕ, ∀ (κ Λ : Type) [Fintype κ] [Fintype Λ] (ω : κ → ℂ) (j : Fin e → κ) (Y k k' : ℕ)
    (a p h : MvPolynomial κ AlgebraicIntegers) (b : Option Λ → MvPolynomial κ AlgebraicIntegers), Fintype.card (Option Λ) ≤ Y → 0 < k → k ≤ Y →
    AlgebraicIndependent AlgNumbers (ω ∘ j) → (∀ o, firstRadius Y (ω ∘ j) (ω o)) → (∀ o, IntegralRootBound Y Y (ω o) (ω ∘ j)) → SizeAtMost2 Y Y a → (∀ o, SizeAtMost2 Y Y (b o)) →
    evalAlgebraic ω (b none) ≠ 0 → evalAlgebraic ω p ≠ 0 → (∀ i, ∃ l l', evalAlgebraic ω (b l') ≠ 0 ∧ evalAlgebraic ω ((b l' - b l) * X (j i) - b l') = 0) → GrowthDominated ω a p h b k k' →
    ∃ d, d ≠ 0 ∧ IsBoundedAlgebraic (rowSchedule e (Fintype.card κ) c Y : ℕ) d ∧ Le (rowSchedule e (Fintype.card κ) c Y : ℕ) k (d * evalAlgebraic ω a) fun o => evalAlgebraic ω (b o) := by
  refine (rel e).imp fun c rel κ Λ _ _ ω j Y k k' a p h b l hBnd kY hi hr hd haStep hbStep exists_injective_family_of_distinct_fibers p0 hx H => ?_
  obtain ⟨M, m1, rho_inv_mul_rho, hMBound⟩ := growth_and_integrality (Δ := specializationGrowthFactor e (Fintype.card κ) Y) hi hd (by
    simpa only [eval_map_algInt_eq, specializationGrowthFactor, Nat.cast_id] using degree4 _ ω hr (wt := 1) (p := fun o => domainActionMatrix (b o)) fun o => totalDegree_map_algInt_le ((hbStep o).1.trans (mul_one Y).ge)) exists_injective_family_of_distinct_fibers p0 hx H
  have hM : ∀ t, ∑ i, |(M t i : ℝ)| ≤ Real.exp (b1 e (Fintype.card κ) Y : ℕ) := fun t => by
    have := m1 t
    rw [b1]
    simp only [Nat.cast_id]
    generalize (e + 1) * (specializationGrowthFactor e (Fintype.card κ) Y * (e + 1) ^ e * 1) = δ at this ⊢
    rw [Nat.cast_mul, Real.exp_nat_mul]
    refine (show _ ≤ ((2 * (δ + 1) : ℕ) : ℝ) ^ Fintype.card (Option Λ) by exact_mod_cast this).trans ((pow_le_pow_right₀ (by
      exact_mod_cast (by omega : 1 ≤ 2 * (δ + 1))) l).trans ?_)
    gcongr
    linarith [Real.add_one_le_exp (2 * (δ + 1) : ℕ)]
  let q : Option (Fin (e + 1)) → MvPolynomial κ ℂ := fun o => o.elim (domainActionMatrix a) (ignoreExtra M fun i => domainActionMatrix (b i))
  have hq : (fun v o => eval v (q o)) = fun v (o : Option _) => o.elim (evalAlgebraic v a) (ignoreExtra M fun i => evalAlgebraic v (b i)) := by
    funext v o; cases o <;> simp only [q, Option.elim, map_closure2, eval_map_algInt_eq]
  have hDegreeBound : ∀ o, (q o).totalDegree ≤ Y * optionWeights k o := fun o => by
    cases o
    exacts [totalDegree_map_algInt_le (haStep.1.trans (Nat.le_mul_of_pos_right Y hBnd)), totalDegree_int_combo_le M (fun i => totalDegree_map_algInt_le ((hbStep i).1.trans (mul_one Y).ge)) _]
  have hWeightedEval := isAnalyticallyIrreducible_eval ω (optionWeights k) q
  have hEvalRelation := degree4 _ ω hr hDegreeBound
  rw [hq] at hWeightedEval hEvalRelation
  obtain ⟨d, d0, d1, hDRelation⟩ := rel _ _ (paddedTensor ω) (evalAlgebraic · a) (fun v => ignoreExtra M fun i => evalAlgebraic v (b i)) k (specializationGrowthFactor e (Fintype.card κ) Y)
    ((b1 e (Fintype.card κ) Y : ℕ) + (Y + Y * (Y + Y * (inducedMap e (Fintype.card κ) c Y : ℕ) + 1))) (by positivity)
    ⟨hWeightedEval, hEvalRelation, {v ∈ paddedTensor ω | ∃ n : Fin e → ℕ, (∀ i, n i ≤ inducedMap e (Fintype.card κ) c Y) ∧ v ∘ j = fun i => (n i : ℂ)},
      fun _ m => m.1, fun v ⟨m, n, n1, neg_one_zpow_mul_self3⟩ => ⟨1, one_ne_zero, fun o => by
        rw [one_pow, one_mul]
        cases o
        exacts [CramerKernelSpan.mono (hValNe hd Y.cast_nonneg m n1 neg_one_zpow_mul_self3 haStep) (le_add_of_nonneg_left (Nat.cast_nonneg _)),
          CramerKernelSpan.ratio_scalar_descends _ _ _ (fun i _ => hValNe hd Y.cast_nonneg m n1 neg_one_zpow_mul_self3 (hbStep i)) (hM _)]⟩, fun J hJCondition P hP z => by
        simp only [← congrFun hq, ← eval_aeval13] at z ⊢
        exact growthBound_scale (jet_block_map_eq_top hi hd) (hBnd.trans_le kY) hr (totalDegree_aeval_le_of_weighted hDegreeBound hP) fun v m n n1 neg_one_zpow_mul_self3 => z v ⟨m, n, fun i => (n1 i).trans
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hJCondition.trans (by gcongr)))), neg_one_zpow_mul_self3⟩⟩ ⟨id, rho_inv_mul_rho⟩ hMBound
  obtain ⟨d2, d3⟩ := le_of_mem hDRelation (self_mem ω)
  clear hDRelation rel hEvalRelation m1
  rw [rowSchedule]
  generalize b1 e (Fintype.card κ) Y = hBOne at *
  generalize inducedMap e (Fintype.card κ) c Y = G at *
  generalize specializationGrowthFactor e (Fintype.card κ) Y = Δ at *
  rw [Fintype.card_fin] at d1 d3
  push_cast at d1 d3 ⊢
  refine ⟨d, d0, CramerKernelSpan.mono d1 (le_add_of_le_of_nonneg (by gcongr) (by positivity)), fun O ρ r => d2 O ρ fun t => ?_, fun φ => (d3 φ).trans ?_⟩
  · rw [ignoreExtra, Finset.mul_sum]
    exact sum_mem fun i _ => mul_left_comm ρ _ _ ▸ mul_mem (intCast_mem O _) (r i)
  have : ‖φ ∘ ignoreExtra M fun i => evalAlgebraic ω (b i)‖ ≤ Real.exp hBOne * ‖φ ∘ fun i => evalAlgebraic ω (b i)‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun t => by
    rw [Function.comp_apply, map_closure2]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans ((Finset.sum_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _))))
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (φ ∘ fun i => evalAlgebraic ω (b i)) i) (abs_nonneg _)
  rw [Real.exp_add, mul_assoc, Real.exp_nat_mul]
  refine mul_le_mul (by gcongr) ((pow_le_pow_left₀ (norm_nonneg _) this k).trans ?_) (by positivity) (by positivity)
  rw [mul_pow]
  gcongr
  exact Real.one_le_exp hBOne.cast_nonneg
theorem heightLe_prod_option [Fintype Λ] {β d : Option Λ → ℂ} {α t : ℂ} {k : ℕ} (t0 : t ≠ 0) (b : β none = 1) (h : ∀ o, IsBoundedAlgebraic B (d o))
    (l : ∀ o, Le B (k + 1) (d o * (t ^ (k + 1) * (α * β o))) fun o => t * β o) : Le (Fintype.card (Option Λ) * B) k ((∏ o, d o) * α) β := by
  classical
  have z := fun o => CramerKernelSpan.abelianProd (Finset.univ.erase o) d _ fun i _ => h i
  refine ⟨fun O ρ r => ?_, fun φ => ?_⟩
  · obtain ⟨o, m⟩ := Finite.exists_max fun o => O.valuation (β o)
    have n : β o ≠ 0 := fun q => by simpa [q, b] using m none
    obtain ⟨y, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (IsIntegral.tower_top (A := O) (z o).1)
    convert mul_mem (mul_mem y.2 (pow_mem (r o) k)) ((l o).1 O (t * β o)⁻¹ fun i => (O.valuation_le_one_iff _).1 (by
      rw [inv_mul_eq_div, mul_div_mul_left _ _ t0, map_div₀]; exact div_le_one_of_le₀ (m i) zero_le')) using 1
    rw [← Finset.mul_prod_erase _ d (Finset.mem_univ o), show y.1 = _ from e]
    simp only [mul_pow, inv_pow, pow_succ]; field_simp
  obtain ⟨o, m⟩ := Finite.exists_max fun o => ‖φ (β o)‖
  have n : 0 < ‖φ t‖ ^ (k + 1) * ‖φ (β o)‖ := mul_pos (pow_pos (by simpa) _) (one_pos.trans_le (by simpa [b] using m none))
  have a := (l o).2 φ
  rw [show (φ ∘ fun o => t * β o) = φ t • φ ∘ β from funext fun o => map_mul φ _ _, norm_smul] at a
  rw [show ‖φ ∘ β‖ = ‖φ (β o)‖ from le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 m) (norm_le_pi_norm (φ ∘ β) o)] at a ⊢
  rw [← Finset.prod_erase_mul _ d (Finset.mem_univ o), mul_assoc, map_mul, norm_mul, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ o), Real.exp_add, mul_assoc]
  refine mul_le_mul ((z o).2 φ) (le_of_mul_le_mul_left ?_ n) (norm_nonneg _) (by positivity)
  convert a using 1
  · simp only [map_mul, map_pow, norm_mul, norm_pow]; ring
  · ring
theorem Le.mono [Fintype Λ] {β : Λ → ℂ} {α : ℂ} {k : ℕ} (h : Le B k α β) (l : B ≤ B') : Le B' k α β := ⟨h.1, fun φ => (h.2 φ).trans (by gcongr)⟩
theorem rescaleUnit : EmbeddingValuationEquidistribution := fun e n => by
  classical
  obtain ⟨c, core⟩ := exists_bounded_algebraic_multiplier_of_growthDominated e
  obtain ⟨c', hc⟩ := exists_uniform_of_eventually_forall_le (fun r => show Place2 fun x => x * rowSchedule e r c (x * (x * x + x * x)) by
    simp only [rowSchedule, inducedMap, b1, specializationGrowthFactor]
    with_reducible_and_instances repeat' first | exact Place2.identity5 | exact Place2.const _ | apply Place2.add | apply Place2.mul | apply Place2.pow) n
  refine ⟨2 * c', fun κ Λ _ _ ω j Q k k' B a a' p h b b' ln hLnSpec hLnAux _ importedConstantZero hi hr haStep sa' a0 p0 hbStep hx H => ?_⟩
  obtain ⟨Y, hQSuccLeY, y2, hYAddTwoBound⟩ : ∃ Y : ℕ, Q + 1 ≤ Y ∧ B ≤ Y ∧ (Y : ℝ) + 2 ≤ (Q + B + 2) ^ 2 := ⟨Q + 1 + ⌊B⌋₊, by omega, by
    push_cast; linarith [Nat.lt_floor_add_one B, Q.cast_nonneg (α := ℝ)], by
    push_cast; nlinarith [Nat.floor_le importedConstantZero, Q.cast_nonneg (α := ℝ)]⟩
  have hOptionCardLeY : Fintype.card (Option Λ) ≤ Y := by rw [Fintype.card_option]; omega
  let m : Option Λ → MvPolynomial κ AlgebraicIntegers := fun o => o.elim a' b'
  let E (f : MvPolynomial κ AlgebraicIntegers) (o : Option Λ) := ∏ i, Function.update m o f i
  let ν : Option Λ → MvPolynomial κ AlgebraicIntegers := fun o => o.elim a' b
  let β (v : κ → ℂ) (o : Option Λ) := o.elim 1 fun l => evalAlgebraic v (b l) / evalAlgebraic v (b' l)
  have hESizeBound : ∀ f o, SizeAtMost2 B Q f → SizeAtMost2 (Y * Y : ℕ) (Y * Y) (E f o) := fun f o s => SizeAtMost2.mono (SizeAtMost2.abelianProd (B := B) (Q := Q) fun i => by
    rcases eq_or_ne i o with rfl | q
    · rwa [Function.update_self]
    · rw [Function.update_of_ne q]; cases i; exacts [sa', (hbStep _).2.1]) (by push_cast; gcongr; exact hOptionCardLeY) (by gcongr; exacts [hOptionCardLeY, by omega])
  have hNuSizeBound : ∀ o, SizeAtMost2 B Q (ν o) := fun o => by cases o; exacts [sa', (hbStep _).1]
  have e0 : E a' none = ∏ i, m i := congrArg Finset.univ.prod (Function.update_eq_self none m)
  have hEvalEQuotient : ∀ v f o, evalAlgebraic v (m o) ≠ 0 → evalAlgebraic v (E f o) = evalAlgebraic v (E a' none) * (evalAlgebraic v f / evalAlgebraic v (m o)) := fun v f o q => by
    rw [e0, ← Finset.mul_prod_erase _ m (Finset.mem_univ o), show E f o = _ from Finset.prod_update_of_mem (Finset.mem_univ o) m f,
      Finset.sdiff_singleton_eq_erase, map_mul, map_mul]
    field_simp
  have nz : ∀ v, evalAlgebraic v (E a' none * E a' none) ≠ 0 ↔ ∀ o, evalAlgebraic v (m o) ≠ 0 := fun v => by
    rw [map_mul, mul_self_ne_zero, e0, map_prod, Finset.prod_ne_zero_iff]; simp only [Finset.mem_univ, true_imp_iff]
  have hEvalProductIdentities : ∀ v, (∀ o, evalAlgebraic v (m o) ≠ 0) → ∀ o, evalAlgebraic v (E (ν o) o * E a' none) = evalAlgebraic v (E a' none * E a' none) * β v o ∧
      evalAlgebraic v (E a none * E (ν o) o * (E a' none * E a' none) ^ k) = evalAlgebraic v (E a' none * E a' none) ^ (k + 1) * (evalAlgebraic v a / evalAlgebraic v a' * β v o) :=
    fun v q o => by
      have : evalAlgebraic v (ν o) / evalAlgebraic v (m o) = β v o := by cases o; exacts [div_self (q none), rfl]
      simp only [map_mul, map_pow, hEvalEQuotient v (ν o) o (q o), hEvalEQuotient v a none (q none), this]
      exact ⟨by ring, by simp only [m, Option.elim]; ring⟩
  have mω : ∀ o, evalAlgebraic ω (m o) ≠ 0 := fun o => by cases o; exacts [a0, (hbStep _).2.2]
  have le : Y * Y + Y * Y ≤ Y * (Y * Y + Y * Y) := Nat.le_mul_of_pos_left _ (by omega)
  have hYLeScaledSum : Y ≤ Y * (Y * Y + Y * Y) := ((Nat.le_mul_self Y).trans (Nat.le_add_left _ _)).trans le
  have l1 : Y * Y + Y * Y + k * (Y * Y + Y * Y) ≤ Y * (Y * Y + Y * Y) := by rw [← one_add_mul]; gcongr; omega
  choose d d0 d1 d2 using fun o => core κ Λ ω j _ (k + 1) k' (E a none * E (ν o) o * (E a' none * E a' none) ^ k) p h
    (fun o => E (ν o) o * E a' none) (hOptionCardLeY.trans hYLeScaledSum) k.succ_pos (by omega) hi
    (fun o => let ⟨R, r1, r2, hRBound18, hTail16⟩ := (hr o).1; ⟨R, r1, by omega, fun m => ⟨(hRBound18 m).1.trans (by omega), (hRBound18 m).2⟩, hTail16⟩)
    (fun o => let ⟨P, p1, p2, hStep16⟩ := (hr o).2; ⟨P, p1, p2, fun σ v t q => (hStep16 σ v t q).trans (by
      gcongr; exacts [y2.trans (Nat.cast_le.2 hYLeScaledSum), le_add_of_nonneg_right (norm_nonneg _), by omega])⟩)
    (SizeAtMost2.mono (SizeAtMost2.mul (SizeAtMost2.mul (hESizeBound _ _ haStep) (hESizeBound _ _ (hNuSizeBound o))) (by
      simpa only [Finset.prod_const, Finset.card_range] using SizeAtMost2.abelianProd (s := .range k) fun _ => SizeAtMost2.mul (hESizeBound _ none sa') (hESizeBound _ none sa')))
      (by exact_mod_cast l1) l1) (fun o => SizeAtMost2.mono (SizeAtMost2.mul (hESizeBound _ _ (hNuSizeBound o)) (hESizeBound _ _ sa')) (by exact_mod_cast le) le)
    ((nz ω).2 mω) p0 (fun i => by
      obtain ⟨l, l', hQLe19, hIndexPairRelation⟩ := hx i
      refine ⟨some l, some l', ?_⟩
      rw [map_sub, map_mul _ _ (X _), map_sub, eval₂Hom_X', (hEvalProductIdentities ω mω _).1, (hEvalProductIdentities ω mω _).1]
      exact ⟨mul_ne_zero ((nz ω).2 mω) (div_ne_zero hQLe19 (mω (some l'))), by rw [← mul_sub, mul_assoc, sub_eq_zero]; exact congrArg _ hIndexPairRelation⟩)
    fun N₀ => by
      obtain ⟨N, n, K, K0, H⟩ := H N₀
      refine ⟨N, n, K, K0, fun v mv q q' ρ r => ?_⟩
      replace q : evalAlgebraic v (E a' none * E a' none) ≠ 0 := q
      have hQLe19 := (nz v).1 q
      replace r : ∀ l, ‖β v l‖ ≤ ρ := fun l => mul_div_cancel_left₀ (β v l) q ▸ (hEvalProductIdentities v hQLe19 l).1 ▸ r l
      have := H v mv (hQLe19 none) q' ρ (norm_one.ge.trans (r none)) fun l => ⟨hQLe19 (some l), r (some l)⟩
      simp only [show ν none = a' from rfl]
      rw [(hEvalProductIdentities v hQLe19 o).2, mul_div_cancel_left₀ _ (pow_ne_zero _ q), norm_mul, mul_pow, mul_right_comm]
      exact (mul_le_mul this (pow_le_pow_left₀ (norm_nonneg _) (r o) N) (by positivity) ((by positivity : _ ≤ _).trans this)).trans_eq (by ring)
  simp only [(hEvalProductIdentities ω mω _).1, (hEvalProductIdentities ω mω _).2] at d2
  have : (Fintype.card (Option Λ) : ℝ) * (rowSchedule e (Fintype.card κ) c (Y * (Y * Y + Y * Y)) : ℕ) ≤ (Q + B + 2) ^ (2 * c') := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hOptionCardLeY) (Nat.cast_nonneg _)).trans (Eq.trans_le (by simp [rowSchedule, inducedMap, b1, specializationGrowthFactor])
      ((le_abs_self _).trans ((hc _ ln Y Y.cast_nonneg).trans ?_)))
    rw [pow_mul]; gcongr
  exact ⟨∏ o, d o, Finset.prod_ne_zero_iff.2 fun o _ => d0 o, CramerKernelSpan.mono (CramerKernelSpan.abelianProd _ d _ fun o _ => d1 o) (by simpa using this),
    Le.mono (heightLe_prod_option ((nz ω).2 mω) rfl d1 d2) this⟩

end PureShimura2.ModelValuationsAndHeights.H.F
