/- Reading edition
Develops a dimension bound for spaces of functions restricted to a set, graded
multiplicative function families, and shows homogeneous integral dependence of theta
values lets one pick algebraically independent coordinates.
-/

import P.PureShimura.G.GradedFunctionDegreeBounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.OrbitClosuresAndStabilizers
open MvPolynomial hiding funext
open Module Submodule
variable {A ι τ : Type} {𝓕 : ℕ → Set (A → ℂ)} {X Z Z' : Set A} {V V' : Set (A → ℂ)} {m m' j k w : ℕ} {f g : A → ℂ}

theorem finrank_span_le_of_dimBound [Fintype ι] (h : DimensionAtMost V Z m) (f : ι → A → ℂ) (hf : ∀ i, f i ∈ V) :
    finrank ℂ (span ℂ (Set.range fun i (y : Z) => f i y)) ≤ m := by
  obtain ⟨κ, a, inj, sp, li⟩ := exists_linearIndependent' ℂ fun i (y : Z) => f i y
  haveI := Fintype.ofInjective a inj
  rw [← sp, finrank_span_eq_card li]
  by_contra c
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin (m + 1)).trans_le (not_le.1 c))
  obtain ⟨c, c0, hc⟩ := h (fun t => f (a (e t))) fun _ => hf _
  exact c0 (funext (Fintype.linearIndependent_iff.1 (li.comp e e.injective) c (funext fun y =>
    (Finset.sum_apply _ _ _).trans (hc y y.2))))
theorem exists_common_relation_of_card_gt [Fintype ι] [Fintype τ] (h : DimensionAtMost V Z m) (f : ι → τ → A → ℂ) (hf : ∀ i t, f i t ∈ V)
    (c : Fintype.card ι * m < Fintype.card τ) : ∃ a : τ → ℂ, a ≠ 0 ∧ ∀ i, ∀ y ∈ Z, ∑ t, a t * f i t y = 0 := by
  have r := finrank_span_le_of_dimBound h (fun p : ι × τ => f p.1 p.2) fun _ => hf _ _
  have mem : ∀ i t, (fun y : Z => f i t y) ∈ span ℂ (Set.range fun (p : ι × τ) (y : Z) => f p.1 p.2 y) := fun i t =>
    subset_span ⟨(i, t), rfl⟩
  haveI := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun (p : ι × τ) (y : Z) => f p.1 p.2 y)
  generalize span ℂ (Set.range fun (p : ι × τ) (y : Z) => f p.1 p.2 y) = S at *
  obtain ⟨a, a1, a2⟩ := Fintype.not_linearIndependent_iff.1 fun l : LinearIndependent ℂ fun t i => (⟨_, mem i t⟩ : S) =>
    c.not_ge (l.fintype_card_le_finrank.trans (by
      rw [finrank_pi_fintype, Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_left _ r))
  exact ⟨a, Function.ne_iff.2 a2, fun i y m => by simpa using congrArg (fun s : ι → S => (s i).1 ⟨y, m⟩) a1⟩
theorem dimBound_mono (h : DimensionAtMost V Z m) (a : V' ⊆ V) (b : Z' ⊆ Z) (c : m ≤ m') : DimensionAtMost V' Z' m' := fun f hf =>
  (exists_common_relation_of_card_gt h (fun _ : Unit => f) (fun _ t => a (hf t)) (by simpa using Nat.lt_succ_of_le c)).imp fun _ x =>
    ⟨x.1, fun y m => x.2 () y (b m)⟩
theorem indep_card_le_of_dependent (h : hControl4 V Z m) (h' : DimensionAtMost V Z m') : m ≤ m' := by_contra fun c =>
  let ⟨f, a, b⟩ := h
  let ⟨s, s0, e⟩ := exists_common_relation_of_card_gt h' (fun _ : Unit => f) (fun _ => a) (by simpa using c)
  s0 (b s (e ()))
theorem closed_iff : Siegel2.F.Closed2 X V Z ↔ Z ⊆ X ∧ ∀ y ∈ X, y ∉ Z → ∃ f ∈ V, (∀ x ∈ Z, f x = 0) ∧ f y ≠ 0 := by
  refine ⟨?_, fun h => ⟨{f ∈ V | ∀ x ∈ Z, f x = 0}, fun _ a => a.1, Set.ext fun y => ⟨fun a => ⟨h.1 a, fun f b => b.2 y a⟩,
    fun a => by_contra fun n => let ⟨f, b, c, d⟩ := h.2 y a.1 n; d (a.2 f ⟨b, c⟩)⟩⟩⟩
  rintro ⟨T, t, rfl⟩
  refine ⟨fun _ a => a.1, fun y m n => by_contra fun c => n ⟨m, fun f a => by_contra fun d => c ⟨f, t a, fun x b => b.2 f a, d⟩⟩⟩
theorem degree_scaleCols_le {K R : Type} [CommRing K] [CommRing R] [Algebra K R] {P : MvPolynomial ι K} (h : P.IsHomogeneous k) (c : R)
    (u : ι → R) : aeval (c • u) P = c ^ k * aeval u P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d a => ?_
  rw [← h (mem_support_iff.1 a), Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, mul_left_comm,
    ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by simp [mul_pow])
theorem sc₂ {R : Type} [CommRing R] [Algebra ℂ R] {P : Polynomial (MvPolynomial ι ℂ)}
    (h : ∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) (c : R) (u : ι → R) (a : R) :
    P.eval₂ (aeval (c • u)).toRingHom (c ^ k * a) = c ^ (P.natDegree * k) * P.eval₂ (aeval u).toRingHom a := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m s => ?_
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (Finset.mem_range.1 s))
  refine (congrArg (· * _) (degree_scaleCols_le (h m) c u)).trans ?_
  change _ = _ * (aeval u (P.coeff m) * _)
  rw [e, Nat.add_sub_cancel_left]
  ring

section
variable (G : IsGradedFunctionAlgebra 𝓕)
def sub2 (k : ℕ) : Submodule ℂ (A → ℂ) :=
  ⟨⟨⟨𝓕 k, fun a b => G.add k _ a _ b⟩, G.zero k⟩, fun c _ h => zero_add k ▸ G.mul 0 k _ (G.constantLift c) _ h⟩
include G
theorem mul (h : f ∈ 𝓕 j) (h' : g ∈ 𝓕 k) (e : j + k = m) : (fun y => f y * g y) ∈ 𝓕 m := e ▸ G.mul _ _ _ h _ h'
theorem abelianProd (s : Finset ι) {f : ι → A → ℂ} {w : ι → ℕ} (h : ∀ i ∈ s, f i ∈ 𝓕 (w i)) :
    (fun y => ∏ i ∈ s, f i y) ∈ 𝓕 (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact G.constantLift 1
  | insert i s n ih =>
    simp only [Finset.prod_insert n, Finset.sum_insert n]
    exact mul G (h i (Finset.mem_insert_self _ _)) (ih fun j a => h j (Finset.mem_insert_of_mem a)) rfl
theorem scale2 (h : f ∈ 𝓕 w) (n : ℕ) : (fun y => f y ^ n) ∈ 𝓕 (w * n) := by
  simpa [mul_comm n] using abelianProd G (Finset.range n) fun _ _ => h
theorem trivial_of_quartic_vanish (s : Finset ι) (a : ι → ℂ) {f : ι → A → ℂ} (h : ∀ i ∈ s, f i ∈ 𝓕 k) : (fun y => ∑ i ∈ s, a i * f i y) ∈ 𝓕 k :=
  Set.mem_of_eq_of_mem (funext fun y => (Finset.sum_apply y s fun i => a i • f i).symm)
    ((sub2 G k).sum_mem fun i m => (sub2 G k).smul_mem (a i) (h i m))
theorem det [Fintype ι] [DecidableEq ι] {f : ι → ι → A → ℂ} (h : ∀ i j, f i j ∈ 𝓕 k) :
    (fun y => (Matrix.of fun i j => f i j y).det) ∈ 𝓕 (∑ _ : ι, k) :=
  Set.mem_of_eq_of_mem (funext fun y => Matrix.det_apply' _) (trivial_of_quartic_vanish G _ _ fun σ _ => abelianProd G _ fun i _ => h (σ i) i)
theorem doubleCoverPoly {π : A → ι → ℂ} (h : ∀ i, (π · i) ∈ 𝓕 w) {P : MvPolynomial ι ℂ} (hP : P.IsHomogeneous k) :
    (fun y => eval (π y) P) ∈ 𝓕 (w * k) :=
  Set.mem_of_eq_of_mem (funext fun y => eval_eq _ _) (trivial_of_quartic_vanish G _ _ fun d a => by
    have := abelianProd G d.support fun i _ => scale2 G (h i) (d i)
    rwa [← Finset.mul_sum, show ∑ i ∈ d.support, d i = k by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hP (mem_support_iff.1 a)] at this)
theorem exists_homogenization5 {π : A → ι → ℂ} (h : ∀ i, (π · i) ∈ 𝓕 w) (c : ι) (P : MvPolynomial ι ℂ) : ∃ N, ∃ f ∈ 𝓕 (w * N),
    ∀ y, π y c ≠ 0 → f y = π y c ^ N * eval (Siegel2.F.embed2 π c y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, _, G.constantLift a, fun y _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨N, f, a, b⟩ := hp
    obtain ⟨N', f', a', b'⟩ := hq
    exact ⟨N + N', _, G.add _ _ (mul G a (scale2 G (h c) N') (mul_add _ _ _).symm) _ (mul G (scale2 G (h c) N) a' (mul_add _ _ _).symm),
      fun y n => by rw [Pi.add_apply, b y n, b' y n, map_add]; ring⟩
  | mul_X p i hp =>
    obtain ⟨N, f, a, b⟩ := hp
    exact ⟨N + 1, _, mul G a (h i) rfl, fun y n => by
      rw [b y n, map_mul, eval_X, Siegel2.F.embed2, pow_succ, mul_mul_mul_comm, mul_div_cancel₀ _ n]⟩
theorem exists_function_vanishing_on_union {𝒞 : Set (Set A)} (h : 𝒞.Finite) {y : A} (a : ∀ W ∈ 𝒞, ∃ j, ∃ f ∈ 𝓕 j, (∀ x ∈ W, f x = 0) ∧ f y ≠ 0) :
    ∃ j, ∃ f ∈ 𝓕 j, (∀ x ∈ ⋃₀ 𝒞, f x = 0) ∧ f y ≠ 0 := by
  choose! j f a b c using a
  exact ⟨_, _, abelianProd G h.toFinset fun W m => a W (h.mem_toFinset.1 m), fun x ⟨W, m, n⟩ => Finset.prod_eq_zero
    (h.mem_toFinset.2 m) (b W m x n), Finset.prod_ne_zero_iff.2 fun W m => c W (h.mem_toFinset.1 m)⟩
theorem dimBound_of_scaled_weight (i : IsIntegralZeroSet 𝓕 Z) (w0 : 0 < w) (h : DimensionAtMost (𝓕 (w * k)) Z m) : DimensionAtMost (𝓕 k) Z m := fun f hf => by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w0.ne'
  obtain ⟨a, a0, e⟩ := h (fun t y => f t y * f 0 y ^ w) fun t => mul G (hf t) (scale2 G (hf 0) w) (by ring)
  refine (i.2 _ _ _ (trivial_of_quartic_vanish G Finset.univ a fun t _ => hf t) _ (scale2 G (hf 0) w) fun y m => ?_).elim (fun x => ⟨a, a0, x⟩)
    fun x => ⟨Pi.single 0 1, by simp, fun y m => ?_⟩
  · simpa only [Finset.sum_mul, mul_assoc] using e y m
  · simp [Pi.single_apply, eq_zero_of_pow_eq_zero (x y m)]
end

theorem exists_indices_algebraically_independent {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] {n K : ℕ} (z : ι → R) (θ : Fin n → R) (w0 : 0 < w) (K0 : 0 < K)
    (h : ∀ j (P : MvPolynomial (Fin n) ℂ), P.IsHomogeneous j → aeval θ P = 0 → P = 0)
    (a : ∀ j, ∃ P : Polynomial (MvPolynomial ι ℂ), P.Monic ∧ (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * K)) ∧
      P.eval₂ (aeval z).toRingHom (θ j ^ w) = 0) :
    ∃ I : Fin n → ι, ∀ j (P : MvPolynomial (Fin n) ℂ), P.IsHomogeneous j → aeval (z ∘ I) P = 0 → P = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : R →ₐ[ℂ] Polynomial R, ∀ r, c r = Polynomial.C r := ⟨Polynomial.CAlgHom, fun _ => rfl⟩
  have e : ∀ {σ : Type} (u : σ → R) (P : MvPolynomial σ ℂ), aeval (c ∘ u) P = c (aeval u P) := fun u P =>
    (comp_aeval_apply u c P).symm
  have hAlgIndep : AlgebraicIndependent ℂ ((Polynomial.X ^ K : Polynomial R) • c ∘ θ) := algebraicIndependent_iff.2 fun P s => by
    rw [← P.sum_homogeneousComponent, map_sum] at s
    simp only [degree_scaleCols_le (homogeneousComponent_isHomogeneous _ P), e, hc, ← pow_mul] at s
    refine P.sum_homogeneousComponent.symm.trans (Finset.sum_eq_zero fun d m =>
      h d _ (homogeneousComponent_isHomogeneous _ P) ?_)
    have := congrArg (Polynomial.coeff · (K * d)) s
    simpa only [Polynomial.finset_sum_coeff, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, mul_right_inj' K0.ne', ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, if_pos m, Polynomial.coeff_zero] using this
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (Polynomial.X ^ w : Polynomial R) • c ∘ z := ⟨_, rfl⟩
  obtain ⟨J, hBasis⟩ := (AlgebraicIndependent.matroid ℂ (Polynomial R)).exists_isBasis' (Set.range Y)
  have le := (Matroid.Indep.encard_le_eRk_of_subset (M := AlgebraicIndependent.matroid ℂ (Polynomial R)) hAlgIndep.to_subtype_range
    (Set.range_subset_iff.2 fun j => show _ ∈ (AlgebraicIndependent.matroid ℂ (Polynomial R)).closure (Set.range Y) by
      obtain ⟨P, p1, p2, hPSpec⟩ := a j
      rw [AlgebraicIndependent.matroid_closure_eq, Algebra.adjoin_range_eq_range_aeval]
      refine IsAlgebraic.of_pow w0 (IsIntegral.isAlgebraic ⟨P.map (aeval Y).rangeRestrict.toRingHom, p1.map _, ?_⟩)
      rw [Polynomial.eval₂_map]
      change P.eval₂ (aeval Y).toRingHom ((Polynomial.X ^ K * c (θ j)) ^ w) = 0
      rw [hY, mul_pow, pow_right_comm, sc₂ p2, ← map_pow, show (aeval (c ∘ z)).toRingHom =
        c.toRingHom.comp (aeval z).toRingHom from RingHom.ext (e z)]
      exact mul_eq_zero_of_right _ ((Polynomial.hom_eval₂ P _ c.toRingHom _).symm.trans
        ((congrArg _ hPSpec).trans (map_zero _))))).trans_eq ((Matroid.eRk_closure_eq _ _).trans hBasis.encard_eq_eRk.symm)
  obtain ⟨s, s1, s2⟩ := (Set.finite_range _).exists_injOn_of_encard_le le
  choose I hI using fun j => hBasis.subset (s1 ⟨j, rfl⟩)
  have hIndepComp : AlgebraicIndependent ℂ (Y ∘ I) := by
    rw [show Y ∘ I = _ from funext hI]
    exact AlgebraicIndependent.comp (AlgebraicIndependent.matroid_indep_iff.1 hBasis.indep) (fun j => ⟨_, s1 ⟨j, rfl⟩⟩)
      fun a b x => hAlgIndep.injective (s2 ⟨a, rfl⟩ ⟨b, rfl⟩ (congrArg Subtype.val x))
  refine ⟨I, fun j P p x => algebraicIndependent_iff.1 hIndepComp P ?_⟩
  rw [hY]
  exact (degree_scaleCols_le p _ (c ∘ z ∘ I)).trans (by rw [e, x, map_zero, mul_zero])

end PureShimura2.GeometricPointStabilizers.OrbitClosuresAndStabilizers
