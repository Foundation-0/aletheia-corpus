/- Reading edition
Defines the weight filtration from eigenvalues of an integrally graded element, proves its
bounds, duality and stability, and gives a trace formula and cone membership criterion
near a split element.
-/

import P.PureShimura.B.BasisFiltrationCartanEstimates

set_option autoImplicit false
noncomputable section
namespace PureShimura2.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G} {W : ℤ → Submodule ℝ G}
  {y E w x z : G} {p : ∀ r, (Fin r → G) → Prop}

theorem IsZeroWeightSupported.vanish_of_weight_sum (C : IsZeroWeightSupported κ θ) {a b : ℝ} (h : ⁅w, x⁆ = a • x) (k : ⁅w, z⁆ = b • z) (n : a + b ≠ 0) : κ x z = 0 := by
  have := C.inv2 w x z
  simp only [h, k, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
  exact (mul_eq_zero.1 (by linarith : (a + b) * κ x z = 0)).resolve_left n

theorem TriBits.top (F : TriBits W) (n : x ≠ 0) : ∃ b, x ∈ W b ∧ ∀ c, x ∈ W c → c ≤ b :=
  let ⟨B, h1, h2⟩ := F.extremes
  Int.exists_greatest_of_bdd (P := fun b => x ∈ W b) ⟨B, fun _ hb => le_of_not_ge fun k => n (h1.le (F.anti k hb))⟩
    ⟨-B, h2.ge trivial⟩

def weightFiltration7 (w : G) (m : ℤ) : Submodule ℝ G := ⨆ ν : ℝ, ⨆ _ : (m : ℝ) ≤ ν, ev w ν
def HasIntegralEigenvalues (w : G) : Prop := ∀ (c : ℝ) (x : G), x ≠ 0 → ⁅w, x⁆ = c • x → ∃ k : ℤ, c = k
theorem mem_weightFiltration_of_eigen {m : ℤ} {c : ℝ} (l : m ≤ c) (h : ⁅w, x⁆ = c • x) : x ∈ weightFiltration7 w m := mem_iSup_of_mem c (mem_iSup_of_mem l (mem_realSpan_adjoin.2 h))
theorem weightFiltration_le (i : HasIntegralEigenvalues w) {m : ℤ} {P : Submodule ℝ G} (h : ∀ k : ℤ, m ≤ k → ∀ x, x ≠ 0 → ⁅w, x⁆ = (k : ℝ) • x → x ∈ P) :
    weightFiltration7 w m ≤ P := iSup₂_le fun c l x e => by
  by_cases n : x = 0
  · exact n ▸ zero_mem _
  obtain ⟨k, rfl⟩ := i c x n (mem_realSpan_adjoin.1 e)
  exact h k (Int.cast_le.1 l) x n (mem_realSpan_adjoin.1 e)
theorem weightFiltration_contracts (i : HasIntegralEigenvalues w) : IsGradingElement (weightFiltration7 w) w := fun b _ m => mem_comap.1 <|
  weightFiltration_le i (P := (weightFiltration7 w (b + 1)).comap (ad w - (b : ℝ) • LinearMap.id)) (fun k l x _ e => by
    show ⁅w, x⁆ - (b : ℝ) • x ∈ weightFiltration7 w (b + 1)
    rw [e, ← sub_smul]
    rcases l.eq_or_lt with rfl | l
    · simp
    · exact smul_mem _ _ (mem_weightFiltration_of_eigen (Int.cast_le.2 l) e)) m
theorem iSup_eigen_eq_weightFiltration_double (i : HasIntegralEigenvalues ((2 : ℝ) • w)) (μ : ℝ) : ⨆ ν ≥ μ, ev w ν = weightFiltration7 ((2 : ℝ) • w) ⌈2 * μ⌉ := by
  refine le_antisymm (iSup₂_le fun c l x e => ?_) (weightFiltration_le i fun k l x _ e => mem_iSup_of_mem (k / 2 : ℝ) (mem_iSup_of_mem
    (by linarith [Int.ceil_le.1 l]) (mem_realSpan_adjoin.2 ?_)))
  · by_cases n : x = 0
    · exact n ▸ zero_mem _
    have k : ⁅(2 : ℝ) • w, x⁆ = (2 * c) • x := by rw [smul_lie, mem_realSpan_adjoin.1 e, smul_smul]
    obtain ⟨j, r⟩ := i _ x n k
    exact mem_weightFiltration_of_eigen (r ▸ Int.cast_le.2 (Int.ceil_le.2 (by linarith))) k
  · rw [smul_lie] at e
    linear_combination (norm := module) (2 : ℝ)⁻¹ • e

theorem mem_cone_of_close_to_E (P : IsCartanDecompositionPoint κ θ y p) (T : IsSplitGadget θ y E w) [FiniteDimensional ℝ G] {s : ℝ} (s0 : 0 < s) (m : x ∈ ev w 2)
    (d : 4 * (cartanInnerProduct κ θ (x - (-2 * s) • E) (x - (-2 * s) • E) * cartanInnerProduct κ θ y y) < s ^ 2) : x ∈ ArithmeticComputability κ θ y w 0 ∧ (E ≠ 0 → x ≠ 0) := by
  have a := cone_add_smul (N := 0) (a := 0) ⟨zero_mem _, fun u _ => by simp [twistBracket]⟩ (T.scaleParameter P) s0.le
  rw [zero_add, zero_add, smul_smul, mul_comm s (-2)] at a
  have b := mem_cone_half_of_close P (by linarith) a m (by linarith)
  refine ⟨cone_mono_zero P.toIsZeroWeightSupported (by linarith) b, fun n z => ?_⟩
  have := b.2 E (mem_realSpan_adjoin.2 T.top)
  simp only [z, twistBracket, zero_lie, smul_zero, map_zero, LinearMap.zero_apply] at this
  nlinarith [mul_pos s0 (P.cartanForm_pos n)]

theorem IsSplitGadget.expMap (P : IsCartanDecompositionPoint κ θ y p) (T : IsSplitGadget θ y E w) : cartanInnerProduct κ θ E E ≤ cartanInnerProduct κ θ y y := by
  have a := P.orthogonal_of_distinct_eigen (T.neg2 P) T.top (P.theta_eigen_neg (T.neg2 P) T.top) (by norm_num)
  have b := P.orthogonal_of_distinct_eigen (T.neg2 P) T.top (T.mid.trans (zero_smul ℝ _).symm) two_ne_zero
  have c := P.nonneg8 (y - E)
  simp only [map_sub, map_add, LinearMap.sub_apply, P.cartanForm_symm y E] at b c
  linarith

theorem exists_ad_eigenvector_decomp (P : IsCartanDecompositionPoint κ θ y p) {ι : Type} [Fintype ι] {τ : ι → ℝ} {k : ι → G} (hK6 : ∀ j, θ (k j) = -k j)
    (k1_2 : ∀ j, ⁅k j, ⁅k j, ⁅k j, y⁆⁆⁆ = ⁅k j, y⁆) (k2 : ∀ i j, i ≠ j → ⁅k i, k j⁆ = 0 ∧ ⁅k i, ⁅k j, y⁆⁆ = 0) : ∃ e : ι → G,
      (∀ j, ⁅∑ i, τ i • k i, e j⁆ = τ j • e j ∧ e j - θ (e j) = ⁅k j, y⁆) ∧
        ⁅∑ i, τ i • k i, y - (∑ j, e j + θ (∑ j, e j))⁆ = 0 := by
  have a : ∀ j (v : G), (∀ i, i ≠ j → ⁅k i, v⁆ = 0) → ⁅∑ i, τ i • k i, v⁆ = τ j • ⁅k j, v⁆ := fun j v h => by
    rw [sum_lie, Finset.sum_eq_single j (fun i _ n => by rw [smul_lie, h i n, smul_zero]) (by simp), smul_lie]
  have b := fun j => a j ⁅k j, ⁅k j, y⁆⁆ fun i n => by rw [leibniz_lie, (k2 i j n).1, (k2 i j n).2, zero_lie, lie_zero, add_zero]
  have t : ∀ j, θ ((2 : ℝ)⁻¹ • (⁅k j, y⁆ + ⁅k j, ⁅k j, y⁆⁆)) = (2 : ℝ)⁻¹ • (-⁅k j, y⁆ + ⁅k j, ⁅k j, y⁆⁆) := fun j => by
    simp only [map_smul, map_add, P.lie, hK6, P.fix, neg_lie, lie_neg, neg_neg]
  refine ⟨fun j => (2 : ℝ)⁻¹ • (⁅k j, y⁆ + ⁅k j, ⁅k j, y⁆⁆), fun j => ⟨?_, ?_⟩, ?_⟩
  · rw [lie_smul, lie_add, a j _ fun i n => (k2 i j n).2, b, k1_2]
    module
  · rw [t]
    module
  · have u : ∀ j, (2 : ℝ)⁻¹ • (⁅k j, y⁆ + ⁅k j, ⁅k j, y⁆⁆) + θ ((2 : ℝ)⁻¹ • (⁅k j, y⁆ + ⁅k j, ⁅k j, y⁆⁆)) = ⁅k j, ⁅k j, y⁆⁆ :=
      fun j => by rw [t]; module
    rw [map_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => u j, lie_sub, lie_sum,
      Finset.sum_congr rfl fun j _ => b j, sum_lie]
    simp only [k1_2, smul_lie, sub_self]

variable [FiniteDimensional ℝ G]
theorem Frame2.hPairIndep {r : ℕ} {e f : Fin r → G} (F : Frame2 e f) (s : Finset (Fin r)) : HasIntegralEigenvalues (Frame2.corootSum e f s) := fun c x n h => by_contra fun q =>
  n (F.indicator2 (S := ev (Frame2.corootSum e f s) c) (P := ⊥) (fun i => isStable_eigenspace_of_commute (F.corootSum_lie_coroot_comm s i) c) (fun m x a b d => by
    choose k hk using (F.wt m x b d).2
    exact absurd ⟨∑ i ∈ s, k i, (eigenvalue_unique b (mem_realSpan_adjoin.1 a) (Frame2.lie_corootSum_eigen d s)).trans (by simp [hk])⟩ q) (mem_realSpan_adjoin.2 h))

theorem TriBits.empty2 (F : TriBits W) {f : End ℝ G} (h : ∀ b, ∀ x ∈ W b, f x ∈ W (b + 1)) : f ^ finrank ℝ G = 0 := by
  obtain ⟨B, h1, h2⟩ := F.extremes
  have : ∀ (k : ℕ) x, (f ^ k) x ∈ W (-B + k) := fun k x => by
    induction k with
    | zero => exact F.anti (by omega) (h2.ge trivial)
    | succ k ih => exact pow_succ' f k ▸ F.anti (by omega) (h _ _ ih)
  exact LinearMap.ext fun x => End.ker_pow_le_ker_pow_finrank f (2 * B).toNat (h1.le (F.anti (by omega) (this _ x)))

theorem TriBits.commutant_bound_of_pow_sub (F : TriBits W) (s : IsGradingElement W w) {Δ : ℝ} (d : Δ ≠ 0) (m : z ∈ W 0) {N : ℕ} (n : ad z ^ N = 0) (b : ℤ) :
    W (b + 1) = (W b).map ((ad (Δ • w + z) - (b * Δ) • LinearMap.id) ^ N) := by
  obtain ⟨f, hf⟩ : ∃ f : ℤ → End ℝ G, ∀ b : ℤ, ad (Δ • w + z) - (b * Δ) • LinearMap.id = f b := ⟨_, fun _ => rfl⟩
  have e : ∀ b x, f b x = Δ • (⁅w, x⁆ - (b : ℝ) • x) + ⁅z, x⁆ := fun b x => by
    rw [← hf]
    show ⁅Δ • w + z, x⁆ - (b * Δ) • x = _
    rw [add_lie, smul_lie]
    module
  have st : ∀ b c, ∀ x ∈ W c, f b x ∈ W c := fun b c x k =>
    e b x ▸ add_mem (smul_mem _ _ (sub_mem (F.degree_closure_realization (F.w0 s (lie_self w)) c x k) (smul_mem _ _ k))) (F.degree_closure_realization m c x k)
  have up : ∀ b, ∀ x ∈ W b, (f b ^ N) x ∈ W (b + 1) := fun b x k => by
    have : ∀ j : ℕ, (f b ^ j) x - (ad z ^ j) x ∈ W (b + 1) := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        convert add_mem (st b _ _ ih) (smul_mem _ Δ (s b _ (End.pow_apply_mem_of_forall_mem (f' := ad z) j (F.degree_closure_realization m b) x k))) using 1
        rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, map_sub, e b ((ad z ^ j) x), LieAlgebra.ad_apply]
        abel
    simpa [n] using this N
  have hSurj := (LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero ((f b).restrict (st b (b + 1)))).2
    fun v hvZero => Subtype.ext (by_contra fun v0 => by
      obtain ⟨c, c1, c2⟩ := F.top v0
      have hImage := c2 _ v.2
      have hK6 : f b v = 0 := congrArg Subtype.val hvZero
      have k1_2 : f c v = ((b - c) * Δ) • v.1 := by
        rw [e] at hK6 ⊢
        linear_combination (norm := module) hK6
      have k2 := up c v c1
      rw [End.HasEigenvector.pow_apply ⟨End.mem_eigenspace_iff.2 k1_2, v0⟩, smul_mem_iff _ (pow_ne_zero _ (mul_ne_zero
        (sub_ne_zero.2 (Int.cast_injective.ne (by omega))) d))] at k2
      have := c2 _ k2
      omega)))
  rw [hf]
  refine le_antisymm (fun x k => ?_) (map_le_iff_le_comap.2 (up b))
  have : ∀ j : ℕ, ∃ v ∈ W (b + 1), (f b ^ j) v = x := fun j => by
    induction j with
    | zero => exact ⟨x, k, rfl⟩
    | succ j ih =>
      obtain ⟨v, a, rfl⟩ := ih
      obtain ⟨u, r⟩ := hSurj ⟨v, a⟩
      exact ⟨u, u.2, by rw [pow_succ, End.mul_apply, show f b u = v from congrArg Subtype.val r]⟩
  exact (this N).imp fun v a => ⟨F.anti (by omega) a.1, a.2⟩

variable (P : IsCartanDecompositionPoint κ θ y p) (T : IsSplitGadget θ y E w) (i : HasIntegralEigenvalues w)
include P T i
theorem weightFiltration_bounds : (∀ m, 3 ≤ m → weightFiltration7 w m = ⊥) ∧ (∀ m, m ≤ -2 → weightFiltration7 w m = ⊤) ∧ weightFiltration7 w 2 = ev w 2 := by
  have b : ∀ (c : ℝ) (x : G), x ≠ 0 → ⁅w, x⁆ = c • x → -2 ≤ c ∧ c ≤ 2 := fun c x n e =>
    abs_le.1 (le_of_not_gt fun k => n (T.hundred_le_lam c x k e))
  have b' : ∀ (k : ℤ) (x : G), x ≠ 0 → ⁅w, x⁆ = (k : ℝ) • x → k ≤ 2 := fun k x n e => by exact_mod_cast (b k x n e).2
  refine ⟨fun m l => le_bot_iff.1 (weightFiltration_le i fun k r x n e => absurd (b' k x n e) (by omega)), fun m l => top_le_iff.1
    (le_of_nonzero_eigen_mem (P.isDiagonalizable (T.neg2 P)) (fun _ _ => trivial) fun c x _ n e => mem_weightFiltration_of_eigen (le_trans (by exact_mod_cast l) (b c x n e).1) e),
    le_antisymm (weightFiltration_le i fun k r x n e => ?_) fun x e => mem_weightFiltration_of_eigen (by norm_num) (mem_realSpan_adjoin.1 e)⟩
  obtain rfl := le_antisymm r (b' k x n e)
  exact mem_realSpan_adjoin.2 (by exact_mod_cast e)

theorem weightFiltration_filtered_dual : TriBits (weightFiltration7 w) ∧ Dual κ (weightFiltration7 w) := by
  obtain ⟨a, b, -⟩ := weightFiltration_bounds P T i
  refine ⟨⟨fun _ _ l => weightFiltration_le i fun k r x _ e => mem_weightFiltration_of_eigen (Int.cast_le.2 (l.trans r)) e, ⟨3, a 3 le_rfl, b _ (by norm_num)⟩,
    fun b c x m z r => ?_⟩, fun b x => ⟨fun m u r => weightFiltration_le i (P := LinearMap.ker (κ u)) (fun k l x _ e =>
      weightFiltration_le i (P := LinearMap.ker (κ.flip x)) (fun j l' u _ e' => P.vanish_of_weight_sum e' e (by exact_mod_cast (by omega : j + k ≠ 0))) r) m,
        fun h => ?_⟩⟩
  · refine weightFiltration_le i (P := (weightFiltration7 w (b + c)).comap (ad x)) (fun k l z _ e => ?_) r
    show ⁅x, z⁆ ∈ weightFiltration7 w (b + c)
    rw [← lie_skew, neg_mem_iff]
    exact weightFiltration_le i (P := (weightFiltration7 w (b + c)).comap (ad z)) (fun j l' x _ e' => mem_weightFiltration_of_eigen (by exact_mod_cast (by omega : b + c ≤ k + j))
      (lie_eigen_add e e')) m
  · have m : ∀ x, x ∈ ⨅ u ∈ weightFiltration7 w (b + 1), LinearMap.ker (κ u) ↔ ∀ u ∈ weightFiltration7 w (b + 1), κ u x = 0 := by simp
    refine le_of_nonzero_eigen_mem (P.isDiagonalizable (T.neg2 P)) (fun x r => (m _).2 fun u q => ?_) (fun c x r n e => ?_) ((m x).2 h)
    · exact neg_eq_zero.1 ((P.inv2 w u x).symm.trans ((m _).1 r _ (isStable_iSup (fun c => fun v q => by
        by_cases l : ((b + 1 : ℤ) : ℝ) ≤ c
        · rw [iSup_pos l] at q ⊢
          exact isStable_eigenspace_of_commute (lie_self w) c v q
        · rw [iSup_neg l] at q ⊢
          rw [show v = 0 from q, lie_zero]
          rfl) u q)))
    · obtain ⟨k, rfl⟩ := i c x n e
      refine mem_weightFiltration_of_eigen (Int.cast_le.2 (le_of_not_gt fun l => n (P.eq_zero_of_self_eq_zero ?_))) e
      rw [IsZeroWeightSupported.mk_eq_of_eventuallyEq, ← P.iso, (m _).1 r _ (mem_weightFiltration_of_eigen (by exact_mod_cast (by omega : b + 1 ≤ -k)) (P.theta_eigen_neg (T.neg2 P) e)), neg_zero]

theorem mem_weightFiltration_zero_iff : z ∈ weightFiltration7 w 0 ↔ IsAdInvariant z (ev w 2) := by
  obtain ⟨F, D⟩ := weightFiltration_filtered_dual P T i
  refine ⟨fun m => (weightFiltration_bounds P T i).2.2 ▸ F.degree_closure_realization m 2, fun s => (D 0 z).2 fun u m =>
    weightFiltration_le i (P := LinearMap.ker (κ.flip z)) (fun k l x _ e => ?_) m⟩
  have k1_2 : (1 : ℝ) ≤ k := by exact_mod_cast l
  have a := T.hundred_le_lam _ _ (lt_abs.2 (.inl (by linarith))) (lie_eigen_add T.top e)
  have b := P.vanish_of_weight_sum (lie_eigen_add (P.theta_eigen_neg (T.neg2 P) T.top) e) (mem_realSpan_adjoin.1 (s E (mem_realSpan_adjoin.2 T.top))) (by linarith)
  have c := congrArg (κ · z) e
  rw [← lie_skew z, map_neg, ← P.inv2] at b
  simp only [T.eq, smul_lie, lie_lie, a, lie_zero, sub_zero, map_smul, LinearMap.smul_apply, b, smul_zero] at c
  exact (mul_eq_zero.1 c.symm).resolve_left (by linarith)

theorem weightFiltration_stable {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : firstRadius ρ φ₁) (hKerStable : ∀ φ ψ u x, κ (ρ ψ u) x = 0 → κ (ρ ψ u) (ρ φ x) = 0)
    (hPolyEv : IsInvariantSubmodule ρ (ev w 2)) (m : ℤ) : IsInvariantSubmodule ρ (weightFiltration7 w m) := by
  obtain ⟨a, b, c⟩ := weightFiltration_bounds P T i
  have D := (weightFiltration_filtered_dual P T i).2
  have q : ∀ b, IsInvariantSubmodule ρ (weightFiltration7 w (b + 1)) → IsInvariantSubmodule ρ (weightFiltration7 w (-b)) := fun b h φ x k => (D b _).2 fun u r =>
    R.r1 (LinearMap.ker (κ.flip (ρ φ x))) u fun ψ => hKerStable φ ψ u x ((D b x).1 k _ (h ψ u r))
  have hBase : IsInvariantSubmodule ρ (weightFiltration7 w 0) := fun φ z k => (mem_weightFiltration_zero_iff P T i).2 fun x r => R.r1 ((ev w 2).comap (ad (ρ φ z))) x fun ψ => by
    show ⁅ρ φ z, ρ ψ x⁆ ∈ ev w 2
    rw [← lie_skew, neg_mem_iff, ← R.r2, ← lie_skew]
    exact hPolyEv φ _ (neg_mem ((mem_weightFiltration_zero_iff P T i).1 k _ (hPolyEv ψ x r)))
  rw [← c] at hPolyEv
  rcases (by omega : 3 ≤ m ∨ m ≤ -2 ∨ m = 2 ∨ m = 1 ∨ m = 0 ∨ m = -1) with l | l | rfl | rfl | rfl | rfl
  · rw [a m l]
    exact fun φ x k => (congrArg (ρ φ) (show x = 0 from k)).trans (map_zero _)
  · rw [b m l]
    exact fun _ _ _ => trivial
  · exact hPolyEv
  · simpa only [neg_neg] using q (-1) (by rwa [neg_add_cancel])
  · exact hBase
  · exact q 1 (by rwa [one_add_one_eq_two])

theorem killing_trace_formula {π : ℤ → End ℝ G} (h : ∀ m v, π m v ∈ weightFiltration7 w m ∧ (v ∈ weightFiltration7 w m → π m v = v)) (m : z ∈ weightFiltration7 w 0) :
    κ z w = LinearMap.trace ℝ G (ad z * (π 2 + π 1 + π 0 + π (-1) - 1 - 1)) := by
  obtain ⟨a, b, -⟩ := weightFiltration_bounds P T i
  have F := (weightFiltration_filtered_dual P T i).1
  rw [P.tr, ← sub_eq_zero, ← map_sub, ← mul_sub]
  refine (LinearMap.isNilpotent_trace_of_isNilpotent ⟨_, F.empty2 fun c x k => F.degree_closure_realization m _ _ ?_⟩).eq_zero
  show ⁅w, x⁆ - (π 2 x + π 1 x + π 0 x + π (-1) x - x - x) ∈ weightFiltration7 w (c + 1)
  have q : ∀ j, π j x - (if j ≤ c then x else 0) ∈ weightFiltration7 w (c + 1) := fun j => by
    split_ifs with l
    · rw [(h j x).2 (F.anti l k), sub_self]
      exact zero_mem _
    · rw [sub_zero]
      exact F.anti (by omega) (h j x).1
  have s := sub_mem (weightFiltration_contracts i c x k) (add_mem (add_mem (add_mem (q 2) (q 1)) (q 0)) (q (-1)))
  rcases (by omega : 3 ≤ c ∨ c ≤ -3 ∨ c = 2 ∨ c = 1 ∨ c = 0 ∨ c = -1 ∨ c = -2) with l | l | l
  · simp [show x = 0 from (a c l).le k]
  · exact (b _ (by omega)).ge trivial
  convert s using 1
  rcases l with rfl | rfl | rfl | rfl | rfl <;> norm_num only [if_true, if_false] <;> module

end PureShimura2.N.A
