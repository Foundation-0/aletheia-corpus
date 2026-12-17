/- Reading edition
Develops properties of orthogonal families of commuting sl2 triples built from a Cartan
involution, including coroot negation, eigenvalue formulas for coroot sums, nilpotency of
brackets, and stability of filtrations.
-/

import P.PureShimura.U.UltrafilterWeightedBasisFiltration

set_option autoImplicit false

noncomputable section
namespace PureShimura2.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]
variable [FiniteDimensional ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G} {y : G} {p : ∀ r, (Fin r → G) → Prop} {r : ℕ}
  {e : Fin r → G} {W : ℤ → Submodule ℝ G}

omit [FiniteDimensional ℝ G] in
theorem IsZeroWeightSupported.theta_coroot_neg (C : IsZeroWeightSupported κ θ) (i : Fin r) : θ (logHeight2 e (θ ∘ e) i) = -logHeight2 e (θ ∘ e) i := by
  rw [logHeight2, map_smul, C.lie, Function.comp_apply, C.sq, ← lie_skew, smul_neg]

theorem Or.survives (C : IsZeroWeightSupported κ θ) (O : Or θ y e) (wt : ∀ (m : Fin r → ℝ) (x : G), x ≠ 0 →
    (∀ i, ⁅logHeight2 e (θ ∘ e) i, x⁆ = m i • x) → ∑ i, |m i| ≤ 2 ∧ ∀ i, ∃ k : ℤ, m i = k) : Frame2 e (θ ∘ e) :=
  ⟨O.hIdem4, fun i j => (C.lie _ _).symm.trans (by rw [O.hIdem4, map_zero]), O.hBracketEF, O.he,
    fun i => C.theta_eigen_neg (C.theta_coroot_neg i) (O.he i), fun i => C.isDiagonalizable (C.theta_coroot_neg i), wt⟩

omit [FiniteDimensional ℝ G] in
theorem Or.lie_corootSum_e (O : Or θ y e) (s : Finset (Fin r)) (j : Fin r) :
    ⁅Frame2.corootSum e (θ ∘ e) s, e j⁆ = (if j ∈ s then (2 : ℝ) else 0) • e j := by
  simpa using Frame2.lie_corootSum_eigen (fun i => O.coroot_lie_e_eq_ite i j) s

theorem Or.degree_blockSum_ge (P : IsCartanDecompositionPoint κ θ y p) (O : Or θ y e) (F : Frame2 e (θ ∘ e)) (s : Finset (Fin r)) :
    IsSplitGadget θ y (∑ i ∈ s, e i) (Frame2.corootSum e (θ ∘ e) s) := by
  have n : θ (Frame2.corootSum e (θ ∘ e) s) = -Frame2.corootSum e (θ ∘ e) s := by simp [Frame2.corootSum, P.theta_coroot_neg]
  refine ⟨by simpa [-map_sum, Frame2.corootSum] using (O.smul_lie_theta_sum s 1 1).symm, ?_, ?_, fun c x h k => F.hundred_le_lam h k⟩
  · rw [lie_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j h => by rw [O.lie_corootSum_e, if_pos h]
  · have : y - (∑ i ∈ s, e i + θ (∑ i ∈ s, e i)) = y - ∑ j, (e j + θ (e j)) + ∑ j ∈ sᶜ, (e j + θ (e j)) := by
      rw [← Finset.sum_add_sum_compl s, map_sum, Finset.sum_add_distrib (s := s)]
      abel
    rw [this, lie_add, Frame2.lie_corootSum_eigen (m := 0) (by simpa [-lie_sub] using O.projective_height_properties P), lie_sum, Finset.sum_eq_zero (s := sᶜ)
      fun j h => by rw [lie_add, P.theta_eigen_neg n (O.lie_corootSum_e s j), O.lie_corootSum_e, if_neg (Finset.mem_compl.1 h)]; simp]
    simp

theorem IsSplitGadget.ResidueVector {E w : G} (P : IsCartanDecompositionPoint κ θ y p) (T : IsSplitGadget θ y E w) {a b c : G} (ha : a ∈ ev w 2) (hb : b ∈ ev w 2)
    (hc : c ∈ ev w 2) (x : G) : ⁅a, ⁅b, ⁅c, x⁆⁆⁆ = 0 :=
  le_of_nonzero_eigen_mem (S := ⊤) (P := LinearMap.ker (ad a * ad b * ad c)) (P.isDiagonalizable (T.neg2 P)) (fun _ _ => trivial) (fun m x _ n h =>
    T.hundred_le_lam _ _ (lt_abs.2 (.inl (by linarith [(abs_le.1 (le_of_not_gt fun k => n (T.hundred_le_lam m x k h))).1])))
      (lie_eigen_add (mem_realSpan_adjoin.1 ha) (lie_eigen_add (mem_realSpan_adjoin.1 hb) (lie_eigen_add (mem_realSpan_adjoin.1 hc) h)))) mem_top

theorem Frame2.top_le_of_eigen_mem {f : Fin r → G} (F : Frame2 e f) (s : Finset (Fin r)) {P : Submodule ℝ G}
    (h : ∀ (c : ℝ) (x : G), c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅Frame2.corootSum e f s, x⁆ = c • x → x ∈ P) : ⊤ ≤ P :=
  F.indicator2 (fun _ _ _ => trivial) fun m x _ n b => h _ x (by
    rcases integer_vector_abs_sum_le_two (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, -, hSupport33, -⟩
    · simp [z]
    · rw [hSupport33]
      rcases s1 with rfl | rfl <;> rcases s2 with rfl | rfl | rfl <;> split_ifs <;> norm_num) (Frame2.lie_corootSum_eigen b s)

theorem isStable_filtration_of_graded_eigen (C : IsZeroWeightSupported κ θ) (F : TriBits W) (D : Dual κ W) {H : G} {ψ : ℤ → ℝ} (h : ∀ b, ∀ x ∈ inducedMap W θ b, ⁅H, x⁆ = ψ b • x)
    (b : ℤ) : IsAdInvariant H (W b) := by
  obtain ⟨H', a1, a2, -⟩ := exists_grading_element3 C F D
  refine fun _ m => le_of_nonzero_eigen_mem (P := (W b).comap (ad H)) (F.isDiagonalizable a2) (F.degree_closure_realization (F.w0 a2 (lie_self _)) b) (fun c x m n k => ?_) m
  obtain ⟨c, rfl, -⟩ := F.indexWeight a2 n k
  exact (congrArg (· ∈ W b) (h c x (mem_graded_of_eigen C F a2 a1 k))).mpr (smul_mem _ _ m)

theorem exists_decomp4 (P : IsCartanDecompositionPoint κ θ y p) (F : TriBits W) (D : Dual κ W) (v : G) : ∃ s ∈ W 0, ⁅y, v - s⁆ = 0 := by
  have : ⊤ ≤ W 0 ⊔ LinearMap.ker (ad y) := (iSup_graded_eq_top P.toIsZeroWeightSupported F D).ge.trans (iSup_le fun b x h => by
    rcases le_total 0 b with k | k
    · exact mem_sup_left (F.anti k h.1)
    · exact mem_sup.2 ⟨-θ x, neg_mem (F.anti (neg_nonneg.2 k) h.2), x + θ x,
        P.lieCenter _ (by rw [map_add, P.sq, add_comm]), by abel⟩)
  obtain ⟨s, a, t, b, rfl⟩ := mem_sup.1 (this (mem_top (x := v)))
  exact ⟨s, a, by rwa [add_sub_cancel_left]⟩

theorem rel (C : IsZeroWeightSupported κ θ) {S : Submodule ℝ G} (st : ∀ x ∈ S, θ x ∈ S) : ∃ q : G →ₗ[ℝ] G, (∀ x, q x = 0 ↔ x ∈ S) ∧
    ∀ θ, IsZeroWeightSupported κ θ → (∀ x ∈ S, θ x ∈ S) → ∀ x, q (θ x) = θ (q x) ∧ cartanInnerProduct κ θ (q x) (q x) ≤ cartanInnerProduct κ θ x x := by
  let T := ⨅ u ∈ S, LinearMap.ker (κ u)
  have hTMem : ∀ x, x ∈ T ↔ ∀ u ∈ S, κ u x = 0 := by simp [T]
  have h : IsCompl T S := ⟨disjoint_def.2 fun x a b => C.eq_zero_of_self_eq_zero (by rw [IsZeroWeightSupported.mk_eq_of_eventuallyEq, ← C.iso, (hTMem x).1 a _ (st x b), neg_zero]),
    codisjoint_iff_le_sup.2 fun x _ => by
      obtain ⟨r, a, b⟩ := C.proj S x
      refine mem_sup.2 ⟨x - r, (hTMem _).2 fun u m => ?_, r, a, by abel⟩
      have := b _ (st u m)
      rwa [IsZeroWeightSupported.mk_eq_of_eventuallyEq, C.iso, C.sq, neg_eq_zero] at this⟩
  obtain ⟨q, cartanForm_map_one, complement_mul_add⟩ : ∃ q : G →ₗ[ℝ] G, (∀ x ∈ T, q x = x) ∧ ∀ x ∈ S, q x = 0 :=
    ⟨LinearMap.ofIsCompl h T.subtype 0, fun x a => LinearMap.ofIsCompl_apply_left h ⟨x, a⟩,
      fun x a => LinearMap.ofIsCompl_apply_right h ⟨x, a⟩⟩
  refine ⟨q, fun x => ⟨fun z => ?_, complement_mul_add x⟩, fun θ C st x => ?_⟩ <;>
    obtain ⟨t, a, s, b, rfl⟩ := mem_sup.1 (h.sup_eq_top.ge (mem_top (x := x)))
  · rw [map_add, cartanForm_map_one t a, complement_mul_add s b, add_zero] at z
    rwa [z, zero_add]
  · have a' := (hTMem (θ t)).2 fun u m => by rw [← C.iso]; exact (hTMem t).1 a _ (st u m)
    have o : cartanInnerProduct κ θ s t = 0 := neg_eq_zero.2 ((hTMem _).1 a' s b)
    simp [cartanForm_map_one t a, complement_mul_add s b, cartanForm_map_one _ a', complement_mul_add _ (st s b), C.cartanForm_symm t s, o, C.nonneg8]

theorem apply_eq_zero_of_isolated_component (C : IsZeroWeightSupported κ θ) (F : TriBits W) (D : Dual κ W) (fix : θ y = y) {q : G →ₗ[ℝ] G} (cartanForm_map_one : ∀ x, q (θ x) = θ (q x))
    (complement_mul_add : ∀ b, ∀ x ∈ W b, q x ∈ W b) (hQyMem : q y ∈ W 0) {ι : Type} {s : Finset ι} {b : ι → ℤ} {v : ι → G}
    (hWitness : ∀ i, v i ∈ inducedMap W θ (b i)) (e : y = ∑ i ∈ s, v i) {i : ι} (m : i ∈ s) (n : b i ≠ 0)
    (u : ∀ j ∈ s, j ≠ i → b j ≠ b i) : q (v i) = 0 := by
  have g : ∀ i, q (v i) ∈ inducedMap W θ (b i) := fun i => ⟨complement_mul_add _ _ (hWitness i).1, mem_comap.2 (cartanForm_map_one _ ▸ complement_mul_add _ _ (hWitness i).2)⟩
  have k := gradedPieces_orthogonal C F D (g i) (c := 0) ⟨hQyMem, mem_comap.2 (by rwa [← cartanForm_map_one, fix])⟩ n.symm
  rw [e, map_sum, map_sum, Finset.sum_eq_single_of_mem i m fun j a c => gradedPieces_orthogonal C F D (g i) (g j) (u j a c)] at k
  exact C.eq_zero_of_self_eq_zero k

end PureShimura2.N.A
