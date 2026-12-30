import GaussianModel.Foundations.Existence.TracialUltrapower.Limit
import GaussianModel.Foundations.Existence.VonNeumannAlgebra.PartialTrace

noncomputable section
namespace GaussianFoundations.Existence
open Filter Topology Equiv Set
variable {N N' : Type} [Hermitian N] [Hermitian N'] {U : Ultrafilter ℕ} {S R : Set Site} {a : ℕ → N} {x : N'} {c p q : ℝ}

theorem Model.exists_move_off_seq (a : ℕ → N) (c : S.Countable) (c' : R.Countable) (d : Disjoint S R) :
    ∃ g : Perm Site, (∀ s ∈ S, g s = s) ∧ ∀ n, move g (a n) ∈ alg Rᶜ := by
  obtain ⟨T, k, m⟩ := exists_alg_family a
  obtain ⟨g, f, e⟩ := exists_copy c (k.mono (sdiff_subset (t := S))) c' disjoint_sdiff_right
  exact ⟨g, f, fun n => alg_mono (by rintro _ ⟨s, h, rfl⟩; by_cases s ∈ S <;> grind) (move_mem (m n) g)⟩

theorem Model.cfc_clamp {N : Type} [TracialVonNeumannAlgebra N] {x : N} (lo : algebraMap ℝ N p ≤ x) (hi : x ≤ algebraMap ℝ N q) : cfc (fun t => max p (min t q)) x = x := by
  have s : IsSelfAdjoint x := .of_ge lo (.algebraMap _ (.all p))
  refine (cfc_congr fun t m => ?_).trans (cfc_id ℝ x)
  simp [(algebraMap_le_iff_le_spectrum s).1 lo t m, (le_algebraMap_iff_spectrum_le s).1 hi t m]

namespace Ultrapower

protected theorem Lim.expect {u : Ultrapower N N' U} (h : u.Lim a x) (S) : u.Lim (fun n => expect (alg S) (a n)) (expect (alg S) x) := by
  obtain ⟨c, B⟩ := h.bounded
  have k := u.lim_spec fun n => (norm_expect_le (alg S) _).trans (B n)
  convert k
  refine expect_eq (k.mem_alg (by simp)) fun z ⟨T, l, c, e⟩ => ?_
  obtain ⟨R, c', m⟩ := exists_alg_family a
  obtain ⟨b, t⟩ := u.exists_seq z
  obtain ⟨g, f, o⟩ := Model.exists_move_off_seq b c (c'.mono (sdiff_subset (t := S))) (disjoint_sdiff_right.mono_left l)
  replace t := e g f ▸ t.move g
  refine tendsto_nhds_unique (t.mul h).τ ((t.mul k).τ.congr fun n => ?_)
  rw [expect_congr (R := (R \ S)ᶜ) (m n) (by grind), τ_mul_expect (o n)]

variable (u : Ultrapower N N' U) (m : x ∈ alg S)
include m

theorem exists_mem : ∃ a, u.Lim a x ∧ ∀ n, a n ∈ alg S := (u.exists_seq x).elim fun _ h => ⟨_, expect_of_mem m ▸ h.expect S, by simp⟩

theorem exists_norm_le : ∃ a, u.Lim a x ∧ ∀ n, a n ∈ alg S ∧ ‖a n‖ ≤ ‖x‖ := by
  obtain rfl | z := eq_or_ne x 0
  · exact ⟨_, .zero, by simp⟩
  obtain ⟨a, h, m⟩ := u.exists_mem m
  have p t : 0 < max ‖x‖ √t := by positivity
  let f t := ‖x‖ / max ‖x‖ √t
  have k : Continuous f := continuous_const.div (by fun_prop) fun t => (p t).ne'
  have e : cfc f (star x * x) = 1 := by
    refine (cfc_congr fun t m => ?_).trans (cfc_one ℝ (star x * x))
    have := (le_abs_self t).trans (spectrum.norm_le_norm_of_mem m)
    simp [f, show √t ≤ ‖x‖ by rwa [Real.sqrt_le_left (by simp), sq, ← CStarRing.norm_star_mul_self], z]
  refine ⟨_, by simpa [e] using h.mul ((h.star.mul h).cfc (fun _ => .star_mul_self _) f),
    fun n => ⟨mul_mem (m n) (IsVonNeumannSubalgebra.cfc f (mul_mem (star_mem (m n)) (m n))), ?_⟩⟩
  have : star (a n * cfc f (star (a n) * a n)) * (a n * cfc f (star (a n) * a n)) = cfc (fun t => f t * t * f t) (star (a n) * a n) := by
    rw [cfc_mul (fun t => f t * t) f _ (k.mul continuous_id).continuousOn k.continuousOn, cfc_mul f (fun t => t) _ k.continuousOn,
      cfc_id' ℝ _ (.star_mul_self (a n)), star_mul, IsSelfAdjoint.cfc.star_eq]
    simp only [mul_assoc]
  rw [mul_self_le_mul_self_iff (by simp) (by simp), ← CStarRing.norm_star_mul_self, this]
  refine norm_cfc_le (by positivity) fun t m => ?_
  have n := spectrum_nonneg_of_nonneg (star_mul_self_nonneg _) m
  have : f t * √t ≤ ‖x‖ := by rw [div_mul_eq_mul_div, div_le_iff₀ (p t)]; gcongr; simp
  rw [Real.norm_of_nonneg (by positivity)]
  exact le_of_eq_of_le (by grind) (mul_self_le_mul_self (by positivity) this)

theorem exists_selfAdjoint (s : IsSelfAdjoint x) : ∃ a, u.Lim a x ∧ ∀ n, a n ∈ alg S ∧ IsSelfAdjoint (a n) ∧ ‖a n‖ ≤ ‖x‖ := by
  obtain ⟨a, h, m⟩ := u.exists_norm_le m
  refine ⟨fun n => (2⁻¹ : ℂ) • (a n + star (a n)), ?_, fun n => ⟨SMulMemClass.smul_mem _ (add_mem (m n).1 (star_mem (m n).1)), ?_, ?_⟩⟩
  · convert (h.add h.star).smul 2⁻¹ using 1; rw [s.star_eq]; module
  · simp [IsSelfAdjoint, add_comm]
  · grw [norm_smul, norm_add_le, norm_star, (m n).2]; norm_num; linarith

theorem exists_between (lo : algebraMap ℝ N' p ≤ x) (hi : x ≤ algebraMap ℝ N' q) :
    ∃ a, u.Lim a x ∧ ∀ n, a n ∈ alg S ∧ algebraMap ℝ N p ≤ a n ∧ a n ≤ algebraMap ℝ N q := by
  obtain ⟨a, h, m⟩ := u.exists_selfAdjoint m (.of_ge lo (.algebraMap _ (.all p)))
  have l : p ≤ q := by simpa [Algebra.algebraMap_eq_smul_one] using tr_mono (lo.trans hi)
  refine ⟨_, Model.cfc_clamp lo hi ▸ h.cfc (fun n => (m n).2.1) fun t => max p (min t q), fun n => ?_⟩
  have := (m n).2.1
  exact ⟨IsVonNeumannSubalgebra.cfc _ (m n).1, algebraMap_le_cfc _ _ _ (by simp), cfc_le_algebraMap _ _ _ (by simp [l])⟩

theorem exists_isProj (p : IsStarProjection x) : ∃ a, u.Lim a x ∧ ∀ n, a n ∈ alg S ∧ IsStarProjection (a n) := by
  obtain ⟨a, h, m⟩ := u.exists_selfAdjoint m p.2
  have e (f : ℝ → ℝ) (k : Continuous f) (z : f 0 = 0) (o : f 1 = 1) : u.Lim (fun n => cfc f (a n)) x := by
    convert h.cfc (fun n => (m n).2.1) f
    refine (cfc_id ℝ x p.2).symm.trans (cfc_congr fun t m => ?_)
    obtain rfl | rfl := p.1.spectrum_subset ℝ m <;> simp [z, o]
  have f := e (fun t => max (2 * t - 1) 0) (by fun_prop) (by simp) (by norm_num)
  have g := e (fun t => min (2 * t) 1) (by fun_prop) (by simp) (by simp)
  have k := u.lim_spec fun n => (isProj_supp (cfc (fun t : ℝ => max (2 * t - 1) 0) (a n))).norm_le
  refine ⟨_, ?_, fun n => ⟨supp_mem (IsVonNeumannSubalgebra.cfc (fun t => max (2 * t - 1) 0) (m n).1), isProj_supp _⟩⟩
  have e₁ := (k.mul f).eq f (by simp)
  have e₂ := (g.mul k).eq (Lim.one.mul k) (.of_forall fun n => mul_supp_eq.2 (by
    rw [one_mul, ← cfc_mul ..]; exact cfc_congr fun _ _ => by grind))
  convert k
  simpa [p.2.star_eq, (k.isProj (by simp [isProj_supp])).2.star_eq, e₂] using congrArg star e₁.symm

end Ultrapower
end GaussianFoundations.Existence
