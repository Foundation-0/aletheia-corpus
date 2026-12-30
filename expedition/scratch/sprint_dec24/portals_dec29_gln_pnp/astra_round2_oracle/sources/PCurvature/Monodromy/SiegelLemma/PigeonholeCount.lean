import PCurvature.Hull.Steps.Forms
import PCurvature.Monodromy.Slice.Coordinates
namespace PCurvatureTheory.Monodromy.Siegel
open Module Hull Steps Filter NumberField
open Fintype (card)
variable {F : Type} [Field F] [NumberField F] (ι : F →+* ℂ)

theorem pigeon {α β : Type} [Fintype α] [Fintype β] {T : ℕ} (hT : 3 ≤ T) (f : α → β → ℝ) (y : β → ℕ) (le : ∀ a b, |f a b| ≤ T ^ y b)
    (inj : ∀ a a', (∀ b, |f a b - f a' b| < 1) → a = a') : card α ≤ T ^ ∑ b, (y b + 1) := by
  classical
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun b => .Icc (-T ^ y b : ℤ) (T ^ y b)) (fun a b => ⌊f a b⌋)
    (fun a _ => Fintype.mem_piFinset.2 fun b => ?_) fun a _ a' _ h => inj a a' fun b => Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h b)).trans ?_
  · have := abs_le.1 (le a b)
    rw [Finset.mem_Icc, Int.le_floor, Int.floor_le_iff]; push_cast
    constructor <;> linarith [this.1, this.2]
  rw [Fintype.card_piFinset, ← Finset.prod_pow_eq_pow_sum]
  gcongr with b
  have : (0 : ℤ) < T ^ y b := by positivity
  rw [Int.card_Icc, Int.toNat_le, pow_succ]; push_cast; nlinarith

variable (F) in
theorem exists_basis : ∃ (I : Type) (_ : Fintype I) (b : Basis I ℚ F) (c : ℝ), (∀ k, IsIntegral ℤ (b k)) ∧
    ∀ y k, (IsIntegral ℤ y → ∃ z : ℤ, z = b.repr y k) ∧ |(b.repr y k : ℝ)| ≤ c * house y := by
  let e := (canonicalEmbedding.latticeBasis F).equivFunL.toContinuousLinearMap
  refine ⟨_, inferInstance, integralBasis F, ‖e‖, fun k => integralBasis_apply F k ▸ RingOfIntegers.isIntegral_coe _, fun y k =>
    ⟨fun h => ⟨_, (integralBasis_repr_apply F ⟨y, h⟩ k).symm⟩, le_trans ?_ ((norm_le_pi_norm _ k).trans (e.le_opNorm _))⟩⟩
  simp [e, canonicalEmbedding.integralBasis_repr_apply]

theorem norm_dot_le {κ : Type} [Fintype κ] {T : ℕ} (hκ : card κ ≤ T) {h : ℕ} {ℓ : κ → F} (low : Low (T ^ h) ℓ) (x : κ → ℂ) :
    ‖(ι ∘ ℓ) ⬝ᵥ x‖ ≤ T ^ (h + 1) * ‖x‖ := by
  refine (norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le (house_le.1 (low k).2 ι) (norm_le_pi_norm x k)).trans ?_
  grw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hκ, pow_succ', mul_assoc]

theorem count : ∀ᶠ T : ℕ in atTop, ∀ {κ σ β : Type} [Fintype κ] [Fintype σ] [Fintype β] (a m : ℕ) (y : σ → κ → F) (e : β → κ → ℂ), card κ ≤ T →
    (∀ s, Low (T ^ a) (y s)) → (∀ i, ‖e i‖ ≤ 1) → card κ ≤ finrank F (Submodule.span F
      {ℓ | Low (T ^ (a + 5)) ℓ ∧ (∀ s, y s ⬝ᵥ ℓ = 0) ∧ ∀ i, T ^ m * ‖(ι ∘ ℓ) ⬝ᵥ e i‖ ≤ 2}) + 2 * card σ + 2 * (m + a + 7) * card β := by
  classical
  obtain ⟨I, _, b, c, int, coord⟩ := exists_basis F
  filter_upwards [eventually_ge_atTop 3, tendsto_natCast_atTop_atTop.eventually_ge_atTop c,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (∑ k, house (b k))] with T hT hc hb κ σ β _ _ _ a m y e hκ hy he
  generalize hW : Submodule.span F (_ : Set (κ → F)) = W
  obtain ⟨s, p, hp⟩ := exists_coords W
  let n (v : ↥sᶜ × I → Fin (T ^ (a + 4))) (q : κ × I) : ℤ := if h : q.1 ∈ s then 0 else v (⟨_, h⟩, q.2)
  have bound v q : 0 ≤ (n v q : ℝ) ∧ (n v q : ℝ) ≤ T ^ (a + 4) := by
    unfold n; split
    exacts [by simp, ⟨by positivity, mod_cast Fin.is_le'⟩]
  have low v : Low (T ^ (a + 5)) (comb b (n v)) :=
    low_mono (low_comb int hb (by positivity) fun q => (abs_of_nonneg (bound v q).1).trans_le (bound v q).2) (pow_succ' ..).ge
  let w v i : ℂ := T ^ m * ((ι ∘ comb b (n v)) ⬝ᵥ e i)
  have hw v i : ‖w v i‖ ≤ T ^ (m + a + 6) := by
    grw [norm_mul, norm_pow, Complex.norm_natCast, norm_dot_le ι hκ (low v), he]
    apply le_of_eq; ring
  have key := pigeon hT (fun v => Sum.elim (fun q : σ × I => (b.repr (y q.1 ⬝ᵥ comb b (n v)) q.2 : ℝ)) (Sum.elim (fun i => (w v i).re) fun i => (w v i).im))
    (Sum.elim (fun _ => 2 * a + 7) fun _ => m + a + 6) ?_ fun v v' h => ?_
  · rw [Fintype.card_fun, Fintype.card_fin, ← pow_mul, Nat.pow_le_pow_iff_right (by omega)] at key
    simp only [Fintype.card_prod, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_sum] at key
    have := b.index_nonempty
    have pos : 0 < (a + 4) * card I := Nat.mul_pos (by omega) Fintype.card_pos
    have : card ↥sᶜ ≤ 2 * card σ + 2 * (m + a + 7) * card β :=
      le_of_mul_le_mul_left (by linarith [Nat.le_mul_of_pos_left (2 * (m + a + 7) * card β) pos]) pos
    rw [Fintype.card_compl_set] at this
    rw [p.finrank_eq, finrank_pi]; omega
  · rintro v (⟨j, k⟩ | i | i)
    · have := house_nonneg (y j ⬝ᵥ comb b (n v))
      have le : house (y j ⬝ᵥ comb b (n v)) ≤ _ := (low_mulVec (M := .of y) hy (low v) j).2
      simp only [Sum.elim_inl]
      grw [(coord _ k).2, hc, le, hκ]
      apply le_of_eq; ring
    exacts [(Complex.abs_re_le_norm _).trans (hw v i), (Complex.abs_im_le_norm _).trans (hw v i)]
  have low : Low (T ^ (a + 5)) (comb b (n v - n v')) := low_mono (low_comb int hb (by positivity) fun q => by
    simpa using abs_sub_le_of_nonneg_of_le (bound v q).1 (bound v q).2 (bound v' q).1 (bound v' q).2) (pow_succ' ..).ge
  have mem : comb b (n v - n v') ∈ W := by
    refine hW ▸ Submodule.subset_span ⟨low, fun j => b.ext_elem fun k => ?_, fun i => ?_⟩
    · obtain ⟨z, hz⟩ := (coord (y j ⬝ᵥ comb b (n v - n v')) k).1 (low_mulVec (M := .of y) hy low j).1
      have : |((z : ℚ) : ℝ)| < 1 := by rw [hz]; simpa using h (.inl (j, k))
      rw [← hz, Int.abs_lt_one_iff.1 (mod_cast this : |z| < 1)]; simp
    have : ‖w v i - w v' i‖ ≤ 1 + 1 := (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h (.inr (.inl i))).le (h (.inr (.inr i))).le)
    simpa [w, ← mul_sub, dotProduct, sub_mul, one_add_one_eq_two] using this
  have zero : (⟨_, mem⟩ : W) = 0 := p.map_eq_zero_iff.1 (funext fun k => by simp [hp, comb_apply, n])
  ext ⟨k, i⟩
  have := Fintype.linearIndependent_iff.1 b.linearIndependent _ congr($(zero).1 k.1) i
  simpa [n, show k.1 ∉ s from k.2, sub_eq_zero] using this

end PCurvatureTheory.Monodromy.Siegel
