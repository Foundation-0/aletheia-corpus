/- Reading edition
Proves the positivity cone is closed, convex under nonnegative combinations, and locally
stable, and that the Cartan-twisted form and involution are equivariant under the
exponential action.
-/

import P.PureShimura.O.OrthogonalSl2TripleStructure

set_option autoImplicit false

noncomputable section
namespace PureShimura2.N.A
open Module Submodule Filter Topology
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]

structure firstRadius {Φ : Type} (ρ : Φ → G →+ G) (φ₁ : Φ) : Prop where
  r1 : ∀ (S : Submodule ℝ G) x, (∀ φ, ρ φ x ∈ S) → x ∈ S
  r2 : ∀ φ ψ u x, ρ φ ⁅ρ ψ u, x⁆ = ⁅ρ ψ u, ρ φ x⁆
  hAbsorb : ∀ ψ u, ρ φ₁ (ρ ψ u) = ρ ψ u
def IsInvariantSubmodule {Φ : Type} (ρ : Φ → G →+ G) (S : Submodule ℝ G) : Prop := ∀ φ, ∀ x ∈ S, ρ φ x ∈ S

theorem map_mem_of_iSup {κ : Sort _} {S : κ → Submodule ℝ G} {P : Submodule ℝ G} (f : G →+ G) (h : ∀ i, ∀ x ∈ S i, f x ∈ P) :
    ∀ x ∈ ⨆ i, S i, f x ∈ P := fun _ hx =>
  iSup_induction S (motive := fun x => f x ∈ P) hx h (by simp) fun x y a b => by simpa using add_mem a b

namespace firstRadius
variable {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : firstRadius ρ φ₁) {W : ℤ → Submodule ℝ G} {H : G}
include R
theorem weightLevelSet : IsLatticeClosed (IsInvariantSubmodule ρ) := by
  refine ⟨fun S a φ x h => (mem_iInf _).2 fun i => a i φ x ((mem_iInf _).1 h i),
    fun S a φ => map_mem_of_iSup _ fun i x h => mem_iSup_of_mem i (a i φ x h), fun S a φ x h => mem_centralizer_iff2.2 fun s m => ?_,
    fun S a φ => map_mem_of_iSup _ fun s => map_mem_of_iSup _ fun m => ?_⟩
  · rw [← lie_skew, neg_eq_zero]
    refine R.r1 (LinearMap.ker (ad (ρ φ x))) s fun ψ => ?_
    show ⁅ρ φ x, ρ ψ s⁆ = 0
    rw [← lie_skew, ← R.r2, mem_centralizer_iff2.1 h _ (a ψ s m), map_zero, neg_zero]
  · rintro _ ⟨x, rfl⟩
    refine R.r1 ⟨⟨⟨{s | ∀ x : G, ρ φ ⁅s, x⁆ ∈ bracketImage S}, fun a b x => by rw [add_lie, map_add]; exact add_mem (a x) (b x)⟩,
      fun x => by simp⟩, fun c s a x => by simpa using a (c • x)⟩ s (fun ψ x => ?_) x
    rw [R.r2]
    exact mem_iSup_of_mem _ (mem_iSup_of_mem (a ψ s m) ⟨_, rfl⟩)
theorem exists_iterated_contraction (h : ∀ b, IsInvariantSubmodule ρ (W b)) (s : IsGradingElement W H) : IsGradingElement W (ρ φ₁ H) := fun b x m =>
  R.r1 ((W (b + 1)).comap (ad (ρ φ₁ H) - (b : ℝ) • (1 : End ℝ G) :)) x fun ψ => by
    have := h _ φ₁ _ (s b _ (h b ψ x m))
    rwa [map_sub, ← lie_skew, map_neg, R.r2, lie_skew, Int.cast_smul_eq_zsmul, map_zsmul, R.hAbsorb,
      ← Int.cast_smul_eq_zsmul ℝ] at this
theorem norm_charpoly_root_le (F : TriBits W) (s : IsGradingElement W (ρ φ₁ H)) (c : ℝ) : IsInvariantSubmodule ρ (ev (ρ φ₁ H) c) := fun φ x m => mem_realSpan_adjoin.2 (by
  by_cases n : x = 0
  · simp [n]
  obtain ⟨b, rfl, -⟩ := F.indexWeight s n (mem_realSpan_adjoin.1 m)
  rw [← R.r2, mem_realSpan_adjoin.1 m, Int.cast_smul_eq_zsmul, map_zsmul, Int.cast_smul_eq_zsmul])
theorem ideal_bounded [FiniteDimensional ℝ G] (F : TriBits W) (h : ∀ b, IsInvariantSubmodule ρ (W b)) {r : ℕ} {e f : Fin r → G} (E : Frame2 e f) {l : Fin r → ℝ}
    (lie_sub_eq_zero : ∀ i, 0 < l i) (hAnalytic2 : StrictAnti l) (s : IsGradingElement W (Frame2.weightedProductSum e f l)) {t : Finset (Fin r)} (up : ∀ i ∈ t, ∀ j ∉ t, i < j) :
    (∀ z ∈ W 0, IsAdInvariant z (ev (Frame2.corootSum e f t) 2)) ∧ IsInvariantSubmodule ρ (ev (Frame2.corootSum e f t) 2) := by
  have st : ∀ z ∈ W 0, IsAdInvariant z (ev (Frame2.corootSum e f t) 2) := fun z => E.diagonal_equalizer_stable lie_sub_eq_zero (fun i a j b => hAnalytic2 (up i a j b))
    (fun i => F.degree_closure_realization (F.w0 s (E.weightedCoroot_lie_coroot_comm l i)) 0) fun x m n c k => by
      obtain ⟨b, rfl, q⟩ := F.indexWeight s n k
      exact_mod_cast (q 0).1 m
  have s' := R.exists_iterated_contraction h s
  obtain ⟨u, h1, h2, h3⟩ := F.conj s s'
  have := E.embed2 lie_sub_eq_zero hAnalytic2 (R.weightLevelSet.map u h1) (fun c => by
    convert R.norm_charpoly_root_le F s' c using 1
    ext x
    obtain ⟨x, rfl⟩ := u.surjective x
    rw [mem_map_equiv, u.symm_apply_apply, mem_realSpan_adjoin, mem_realSpan_adjoin, ← h2, ← map_smul, u.injective.eq_iff]) t
  exact ⟨st, h3 _ (st _ (F.w0 s (lie_self _))) (st _ (F.w0 s' (lie_self _))) ▸ this⟩
end firstRadius

variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ}
section
variable {θ : G →ₗ[ℝ] G} {y w N N' : G} {a b : ℝ}
variable (κ θ y) in
def EmbeddingData (u : G) : G →ₗ[ℝ] ℝ := ⟨⟨fun N => cartanInnerProduct κ θ ⁅twistBracket y N, u⁆ u, fun a b => by
  simp only [twistBracket, add_lie, smul_add, map_add, LinearMap.add_apply]⟩, fun c a => by
  simp only [twistBracket, smul_lie, map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
  ring⟩
theorem cone_add_smul (h : N ∈ ArithmeticComputability κ θ y w a) (h' : N' ∈ ArithmeticComputability κ θ y w b) {s : ℝ} (s0 : 0 ≤ s) : N + s • N' ∈ ArithmeticComputability κ θ y w (a + s * b) :=
  ⟨add_mem h.1 (smul_mem _ _ h'.1), fun u m => by
    show _ ≤ EmbeddingData κ θ y u _
    rw [map_add, map_smul, add_mul, mul_assoc]
    exact add_le_add (h.2 u m) (mul_le_mul_of_nonneg_left (h'.2 u m) s0)⟩
theorem cone_sum_nonneg {ι : Type} [Fintype ι] {N : ι → G} {t : ι → ℝ} (h : ∀ j, N j ∈ ArithmeticComputability κ θ y w 0) (t0 : ∀ j, 0 ≤ t j) :
    ∑ j, t j • N j ∈ ArithmeticComputability κ θ y w 0 := ⟨sum_mem fun j _ => smul_mem _ _ (h j).1, fun u m => by
  show _ ≤ EmbeddingData κ θ y u _
  rw [map_sum, zero_mul]
  exact Finset.sum_nonneg fun j _ => (mul_nonneg (t0 j) ((zero_mul _).ge.trans ((h j).2 u m))).trans_eq
    ((EmbeddingData κ θ y u).map_smul _ _).symm⟩
theorem cone_mono_zero (C : IsZeroWeightSupported κ θ) (a0 : 0 ≤ a) (h : N ∈ ArithmeticComputability κ θ y w a) : N ∈ ArithmeticComputability κ θ y w 0 :=
  ⟨h.1, fun u m => (mul_le_mul_of_nonneg_right a0 (C.nonneg8 u)).trans (h.2 u m)⟩
end

variable [TopologicalSpace G]
structure IsLimitData (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ ex : G → G →ₗ[ℝ] G) (X : Set G) (p : G → ∀ r, (Fin r → G) → Prop)
    (T : G → G → G → Prop) : Prop where
  cartanDecompositionPoint : ∀ y ∈ X, IsCartanDecompositionPoint κ (θ y) y (p y)
  exceptionRateNNReal : ∀ y v, θ y v = v + (2 : ℝ) • ⁅y, ⁅y, v⁆⁆
  wt : ∀ y ∈ X, ∀ r e, p y r e → ∀ (m : Fin r → ℝ) (x : G), x ≠ 0 → (∀ i, ⁅logHeight2 e (θ y ∘ e) i, x⁆ = m i • x) →
    ∑ i, |m i| ≤ 2 ∧ ∀ i, ∃ k : ℤ, m i = k
  algebraic_of_fiber_relation : ∀ y ∈ X, ∀ r e (t : Fin r → ℝ), p y r e → (∀ i, 0 < t i) →
    T (∑ i, (-2 * (t i - 1)) • e i) y (y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • θ y (e i)))
  lie : ∀ Z x y, ex Z ⁅x, y⁆ = ⁅ex Z x, ex Z y⁆
  iso : ∀ Z x y, κ (ex Z x) (ex Z y) = κ x y
  mem : ∀ Z, ∀ y ∈ X, ex Z y ∈ X
  inv : ∀ Z v, ex Z (ex (-Z) v) = v
  norm_charpoly_root_le : ∀ Z (c : ℝ) v, ⁅Z, v⁆ = c • v → ex Z v = Real.exp c • v
  degree_closure_realization : ∀ Z S, IsAdInvariant Z S → ∀ v ∈ S, ex Z v ∈ S
  cont : ∀ v, Continuous fun Z => ex Z v
  sigma_equivariant : ∀ Z Y x y, T Y x y → T (ex Z Y) (ex Z x) (ex Z y)
  cl : IsClosed X
  lt : ∀ S : Submodule ℝ G, (∀ y ∈ X, ∀ v, ∃ s ∈ S, ⁅y, v - s⁆ = 0) →
    (∀ y ∈ X, ∀ O ∈ 𝓝 (0 : G), ∀ᶠ x in 𝓝[X] y, ∃ Z ∈ S, Z ∈ O ∧ x = ex Z y) ∧
    ∀ q : G → Prop, (∀ x ∈ X, ∀ Z ∈ S, q x → q (ex Z x)) → ∀ x ∈ X, ∀ y ∈ X, q x → q y

variable {θ ex : G → G →ₗ[ℝ] G} {X : Set G} {p : G → ∀ r, (Fin r → G) → Prop} {T : G → G → G → Prop}
  {W : ℤ → Submodule ℝ G} {y E w N Z : G}
namespace IsLimitData
variable (M : IsLimitData κ θ ex X p T)
include M
theorem theta_exp_equivariant (Z y v : G) : θ (ex Z y) (ex Z v) = ex Z (θ y v) := by simp only [M.exceptionRateNNReal, map_add, map_smul, M.lie]
theorem cartanForm_exp_invariant (Z y u v : G) : cartanInnerProduct κ (θ (ex Z y)) (ex Z u) (ex Z v) = cartanInnerProduct κ (θ y) u v := by
  rw [IsZeroWeightSupported.mk_eq_of_eventuallyEq, IsZeroWeightSupported.mk_eq_of_eventuallyEq, M.theta_exp_equivariant, M.iso]
theorem exp_zero_apply (v : G) : ex 0 v = v := by simpa using M.norm_charpoly_root_le 0 0 v (by simp)
theorem exp_mem_graded (st : ∀ b, IsAdInvariant Z (W b)) {b : ℤ} {x : G} (h : x ∈ inducedMap W (θ y) b) : ex Z x ∈ inducedMap W (θ (ex Z y)) b :=
  ⟨M.degree_closure_realization _ _ (st _) _ h.1, mem_comap.2 (M.theta_exp_equivariant Z y x ▸ M.degree_closure_realization _ _ (st _) _ h.2)⟩
end IsLimitData

variable [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [T2Space G] [FiniteDimensional ℝ G]
theorem continuous_quadratic (B : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) : Continuous fun v => B v v := by
  have : ∀ v, B v v = ∑ i, (finBasis ℝ G).coord i v * B (finBasis ℝ G i) v := fun v => by
    nth_rw 1 [← (finBasis ℝ G).sum_repr v]
    simp [-Basis.sum_repr]
  rw [funext this]
  exact continuous_finset_sum _ fun i _ => (LinearMap.continuous_of_finiteDimensional _).mul
    (LinearMap.continuous_of_finiteDimensional _)
theorem isClosed_cone {θ : G →ₗ[ℝ] G} {c : ℝ} : IsClosed (ArithmeticComputability κ θ y w c) := by
  refine (ev w 2).closed_of_finiteDimensional.inter (s₂ := {N | ∀ u ∈ ev w 2, c * cartanInnerProduct κ θ u u ≤ EmbeddingData κ θ y u N}) ?_
  simp only [Set.setOf_forall]
  exact isClosed_biInter fun u _ => isClosed_le continuous_const (LinearMap.continuous_of_finiteDimensional _)
theorem eventually_mem_cone_zero {θ : G →ₗ[ℝ] G} {p : ∀ r, (Fin r → G) → Prop} (P : IsCartanDecompositionPoint κ θ y p) {c : ℝ} (c0 : 0 < c)
    (h : N ∈ ArithmeticComputability κ θ y w c) : ∀ᶠ N' in 𝓝 N, N' ∈ ev w 2 → N' ∈ ArithmeticComputability κ θ y w 0 := by
  have : Continuous fun N' => 16 * (cartanInnerProduct κ θ (N' - N) (N' - N) * cartanInnerProduct κ θ y y) :=
    continuous_const.mul (((continuous_quadratic _).comp (continuous_sub_right N)).mul continuous_const)
  filter_upwards [(this.tendsto' N 0 (by simp)).eventually_lt_const (pow_pos c0 2)] with N' d m
  exact cone_mono_zero P.toIsZeroWeightSupported (half_pos c0).le (mem_cone_half_of_close P c0 h m d)

namespace IsLimitData
variable (M : IsLimitData κ θ ex X p T) (hy : y ∈ X) (shift_invariant_of_le : IsSplitGadget (θ y) y E w)
include M hy shift_invariant_of_le
theorem cone2 (st : IsAdInvariant Z (ev w 2)) (h : N ∈ ArithmeticComputability κ (θ y) y w 0) : ex Z N ∈ ArithmeticComputability κ (θ y) y w 0 := by
  have P := M.cartanDecompositionPoint y hy
  have st' : ∀ t : ℝ, ∀ v ∈ ev w 2, ex (t • Z) v ∈ ev w 2 := fun t => M.degree_closure_realization _ _ fun v m => by
    rw [smul_lie]
    exact smul_mem _ _ (st v m)
  have k : ∀ N c, 0 < c → N ∈ ArithmeticComputability κ (θ y) y w c → ex Z N ∈ ArithmeticComputability κ (θ y) y w 0 := fun N c c0 h => by
    have height_bound_of_offdiag : Continuous fun t : ℝ => ex (t • Z) N := (M.cont N).comp (continuous_id.smul continuous_const)
    have : IsClopen {t : ℝ | ex (t • Z) N ∈ ArithmeticComputability κ (θ y) y w 0} := ⟨isClosed_cone.preimage height_bound_of_offdiag, isOpen_iff_mem_nhds.2 fun t ht => by
      obtain ⟨c', c1, k⟩ := shift_invariant_of_le.tripleUltrafilter P ht fun u m => by
        obtain ⟨v, q⟩ := shift_invariant_of_le.mem_doubleBracketSet P c0 h _ (st' (-t) u m)
        exact ⟨ex (t • Z) v, by rw [← M.lie, ← M.lie, ← q, neg_smul, M.inv]⟩
      exact ((height_bound_of_offdiag.tendsto t).eventually (eventually_mem_cone_zero P c1 k)).mono fun t' q => q (st' _ _ h.1)⟩
    simpa using (this.eq_univ ⟨0, by simpa [M.exp_zero_apply] using cone_mono_zero P.toIsZeroWeightSupported c0.le h⟩).ge (Set.mem_univ 1)
  have height_bound_of_offdiag : Continuous fun s : ℝ => ex Z (N + s • (-2 : ℝ) • E) := (LinearMap.continuous_of_finiteDimensional _).comp
    (continuous_const.add (continuous_id.smul continuous_const))
  exact isClosed_cone.mem_of_tendsto (b := 𝓝[>] 0) ((height_bound_of_offdiag.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun s (q : 0 < s) => k _ _ (by positivity) (cone_add_smul h (shift_invariant_of_le.scaleParameter P) q.le))

theorem curve_point_gives_solution (F : TriBits W) (D : Dual κ W) (st : ∀ z ∈ W 0, IsAdInvariant z (ev w 2)) : ∃ B, ∀ x ∈ X, ∀ N ∈ ArithmeticComputability κ (θ y) y w 0,
    ∃ y', T N x y' ∧ cartanInnerProduct κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ B := by
  have P := M.cartanDecompositionPoint y hy
  refine ⟨2 * cartanInnerProduct κ (θ y) (y - θ y E) (y - θ y E) + 2 * cartanInnerProduct κ (θ y) E E, fun x hx =>
    (M.lt (W 0) fun y h => exists_decomp4 (M.cartanDecompositionPoint y h) F D).2 (fun x => ∀ N ∈ ArithmeticComputability κ (θ y) y w 0, ∃ y', T N x y' ∧
      cartanInnerProduct κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ _) (fun x _ Z m h N k => ?_) y hy x hx fun N k => ?_⟩
  · obtain ⟨y', a, b⟩ := h _ (M.cone2 hy shift_invariant_of_le (st _ (neg_mem m)) k)
    have := M.sigma_equivariant Z _ _ _ a
    rw [← M.cartanForm_exp_invariant Z, map_add (ex Z), map_smul (ex Z)] at b
    rw [M.inv] at this b
    exact ⟨_, this, b⟩
  · obtain ⟨r, e, t, hTSpec, -, a1, a2, a3, -, -, hSplitTail⟩ := shift_invariant_of_le.split P le_rfl k
    refine ⟨_, a3 ▸ M.algebraic_of_fiber_relation y hy r e t hTSpec fun i => by linarith [(a1 i).1], ?_⟩
    have : y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • θ y (e i)) + (2 : ℝ)⁻¹ • N =
        y - θ y E + θ y (∑ k, (t k)⁻¹ • e k) := by
      rw [a3, a2, map_sum, map_sum, Finset.smul_sum, add_assoc, sub_add, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [map_smul]; module)
    rw [this]
    rw [← P.cartanForm_theta_invariant] at hSplitTail
    generalize θ y (∑ k, (t k)⁻¹ • e k) = v at hSplitTail ⊢
    generalize y - θ y E = u
    have := P.nonneg8 (u - v)
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at this ⊢
    linarith
end IsLimitData

end PureShimura2.N.A
