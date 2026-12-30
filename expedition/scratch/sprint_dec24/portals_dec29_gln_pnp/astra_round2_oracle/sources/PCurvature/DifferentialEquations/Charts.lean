import PCurvature.DifferentialEquations.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Convex

noncomputable section
namespace PCurvatureTheory
open Complex Matrix Metric Filter Topology
variable {P : Finset ℂ} {G G' V : Type*} {z w : ℂ}

namespace Chart

theorem isOpen (i : Chart P) : IsOpen i.set := by
  rw [set, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun s => isOpen_lt continuous_const (by fun_prop)

theorem convex (i : Chart P) : Convex ℝ i.set := by
  intro x hx y hy a b ha hb hab s
  have := convex_halfSpace_re_gt 0 (hx s) (hy s) ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have e : (a • x + (1 - a) • y - s) / I ^ (i s : ℕ) = a • ((x - s) / I ^ (i s : ℕ)) + (1 - a) • ((y - s) / I ^ (i s : ℕ)) := by
    simp only [real_smul]; push_cast; ring
  rwa [e]

theorem notMem {i : Chart P} (h : z ∈ i.set) : z ∉ P := fun m => by simpa using h ⟨z, m⟩

theorem mem_at_of_lt (h : ∀ s ∈ P, ‖w - z‖ < ‖z - s‖ / 2) : w ∈ (Chart.at P z).set := fun s => by
  have h₁ : ‖z - s‖ / 2 ≤ ((z - s) / I ^ (Chart.at P z s : ℕ)).re := (exists_side (z - s)).choose_spec
  have h₂ := abs_re_le_norm ((w - z) / I ^ (Chart.at P z s : ℕ))
  rw [norm_div, norm_pow, norm_I, one_pow, div_one] at h₂
  rw [← sub_add_sub_cancel w z s, add_div, add_re]
  linarith [h s s.2, (abs_le.1 h₂).1]

theorem mem_at (h : z ∉ P) : z ∈ (Chart.at P z).set :=
  mem_at_of_lt fun s hs => by simpa [sub_eq_zero] using fun e : z = s => h (e ▸ hs)

theorem mem_nhds {i : Chart P} (h : z ∈ i.set) : i.set ∈ 𝓝 z := i.isOpen.mem_nhds h

end Chart

theorem two_le_far (z : ℂ) : 2 ≤ far z := le_add_of_nonneg_right (norm_nonneg _)

theorem one_le_far (z : ℂ) : 1 ≤ far z := one_le_two.trans (two_le_far z)

theorem far_pos (z : ℂ) : 0 < far z := one_pos.trans_le (one_le_far z)

theorem norm_le_far (z : ℂ) : ‖z‖ ≤ far z := le_add_of_nonneg_left two_pos.le

@[fun_prop] theorem continuous_far : Continuous far := by unfold far; fun_prop

theorem far_le_pole (P : Finset ℂ) (z : ℂ) : far z ≤ pole P z :=
  le_mul_of_one_le_right (far_pos z).le (Finset.one_le_prod₀ fun _ _ => le_add_of_nonneg_right (by positivity))

theorem two_le_pole (P : Finset ℂ) (z : ℂ) : 2 ≤ pole P z := (two_le_far z).trans (far_le_pole P z)

theorem one_le_pole (P : Finset ℂ) (z : ℂ) : 1 ≤ pole P z := one_le_two.trans (two_le_pole P z)

theorem pole_pos (P : Finset ℂ) (z : ℂ) : 0 < pole P z := one_pos.trans_le (one_le_pole P z)

theorem continuousAt_pole (h : z ∉ P) : ContinuousAt (pole P) z :=
  continuous_far.continuousAt.mul <| tendsto_finsetProd _ fun s hs =>
    (continuousAt_const.add ((continuousAt_id.sub continuousAt_const).norm.inv₀ (by simpa [sub_eq_zero] using fun e : z = s => h (e ▸ hs))))

theorem eval_punctures (P : Finset ℂ) (z : ℂ) : (punctures P).eval z = ∏ s ∈ P, (z - s) := by simp [punctures, Polynomial.eval_prod]

theorem eval_punctures_eq_zero : (punctures P).eval z = 0 ↔ z ∈ P := by simp [eval_punctures, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem norm_punctures_mul_pole (h : z ∉ P) : ‖(punctures P).eval z‖ * pole P z = far z * ∏ s ∈ P, (‖z - s‖ + 1) := by
  rw [eval_punctures, norm_prod, pole, mul_left_comm, ← Finset.prod_mul_distrib]
  congr! 2 with s hs
  have : ‖z - s‖ ≠ 0 := by simpa [sub_eq_zero] using fun e : z = s => h (e ▸ hs)
  field_simp

theorem one_le_punctures_mul_pole (h : z ∉ P) : 1 ≤ ‖(punctures P).eval z‖ * pole P z := by
  rw [norm_punctures_mul_pole h]
  exact one_le_mul_of_one_le_of_one_le (one_le_far z) (Finset.one_le_prod₀ fun _ _ => le_add_of_nonneg_left (norm_nonneg _))

theorem natCast_le_far_pow (C : ℕ) (z : ℂ) : (C : ℝ) ≤ far z ^ C :=
  le_trans (mod_cast C.lt_two_pow_self.le) (pow_le_pow_left₀ two_pos.le (two_le_far z) C)

theorem exists_punctures_mul_pole_le (P : Finset ℂ) : ∃ C : ℕ, ∀ z ∉ P, ‖(punctures P).eval z‖ * pole P z ≤ far z ^ C := by
  refine ⟨∑ s ∈ P, (⌈‖s‖⌉₊ + 1 + 1) + 1, fun z h => ?_⟩
  rw [norm_punctures_mul_pole h, pow_succ', ← Finset.prod_pow_eq_pow_sum]
  have := far_pos z
  gcongr with s
  have h₁ := natCast_le_far_pow (⌈‖s‖⌉₊ + 1) z
  have h₂ := Nat.le_ceil ‖s‖
  push_cast at h₁
  calc _ ≤ (‖s‖ + 1) * far z := by unfold far; nlinarith [norm_sub_le z s, norm_nonneg z, norm_nonneg s]
    _ ≤ _ := by rw [pow_succ]; gcongr; linarith

section
variable [Monoid G] [Monoid G'] {M : Cochain P G} {e : ℕ}

@[simp] theorem holonomy_nil : holonomy M [] = 1 := rfl

@[simp] theorem holonomy_cons (p γ) : holonomy M (p :: γ) = M p.1 p.2 * holonomy M γ := rfl

@[simp] theorem holonomy_append (γ γ') : holonomy M (γ ++ γ') = holonomy M γ * holonomy M γ' := by simp [holonomy]

theorem holonomy_map {F : Type*} [FunLike F G G'] [MonoidHomClass F G G'] (f : F) (γ) : holonomy (fun i j => f (M i j)) γ = f (holonomy M γ) := by
  induction γ <;> simp [*]

theorem IsCocycle.inv (h : IsCocycle M) {i j : Chart P} (hi : z ∈ i.set) (hj : z ∈ j.set) : M i j * M j i = 1 := (h.trans hi hj hi).trans (h.refl i)

theorem IsCocycle.map {F : Type*} [FunLike F G G'] [MonoidHomClass F G G'] (h : IsCocycle M) (f : F) : IsCocycle fun i j => f (M i j) :=
  ⟨fun i => by simp [h.refl], fun hi hj hk => by simp [← map_mul, h.trans hi hj hk]⟩

theorem IsRep.map {F : Type*} [FunLike F G G'] [MonoidHomClass F G G'] (h : IsRep e M) (f : F) : IsRep e fun i j => f (M i j) :=
  ⟨h.toIsCocycle.map f, fun c => by simp [holonomy_map, ← map_pow, h.turn]⟩

theorem IsRep.dvd (h : IsRep e M) {e' : ℕ} (d : e ∣ e') : IsRep e' M :=
  ⟨h.toIsCocycle, fun c => by obtain ⟨k, rfl⟩ := d; simp [pow_mul, h.turn]⟩

variable [NormedAddCommGroup V] {f g : Chart P → ℂ → V}

theorem AtMost.mono {w w' : ℂ → ℝ} (h : AtMost f w) (le : ∀ z ∉ P, w z ≤ w' z) : AtMost f w' :=
  fun i z hz => (h i z hz).trans (le z (Chart.notMem hz))

variable [NormedSpace ℂ V] [DistribMulAction G V]

theorem NormLE.mono {Λ Λ' : ℝ} (h : NormLE V M Λ) (le : Λ ≤ Λ') : NormLE V M Λ' := fun i j v => (h i j v).trans (by gcongr)

theorem IsSection.zero : IsSection M (0 : Chart P → ℂ → V) := ⟨fun _ _ _ _ _ => by simp, fun _ => differentiableOn_const 0⟩

theorem IsSection.add (hf : IsSection M f) (hg : IsSection M g) : IsSection M (f + g) :=
  ⟨fun _ _ _ hi hj => by simp [← hf.glued hi hj, ← hg.glued hi hj], fun i => (hf.holo i).add (hg.holo i)⟩

theorem IsSection.sub (hf : IsSection M f) (hg : IsSection M g) : IsSection M (f - g) :=
  ⟨fun _ _ _ hi hj => by simp [smul_sub, ← hf.glued hi hj, ← hg.glued hi hj], fun i => (hf.holo i).sub (hg.holo i)⟩

theorem IsSection.smul [SMulCommClass G ℂ V] (hf : IsSection M f) {h : ℂ → ℂ} (hh : ∀ z ∉ P, DifferentiableAt ℂ h z) :
    IsSection M fun i z => h z • f i z :=
  ⟨fun _ _ _ hi hj => by rw [hf.glued hi hj]; exact (smul_comm _ _ _).symm,
    fun i z hz => (hh z (Chart.notMem hz)).differentiableWithinAt.smul (hf.holo i z hz)⟩

end

theorem Chart.loop_overlap (c : Option P) (k : Fin 4) : ((loop c k).set ∩ (loop c (k + 1)).set).Nonempty := by
  obtain ⟨u, hu⟩ : ∃ u : ℂ, ∀ l : Fin 4, l = k ∨ l = k + 1 → (u / I ^ (l : ℕ)).re = 1 :=
    ⟨(1 + I) * I ^ (k : ℕ), by rintro l (h | h) <;> rw [h] <;> fin_cases k <;> simp [pow_succ, div_neg]⟩
  suffices ∃ F : Filter ℂ, F.NeBot ∧ ∀ l : Fin 4, (u / I ^ (l : ℕ)).re = 1 → (loop c l).set ∈ F from
    let ⟨F, _, h⟩ := this; F.nonempty_of_mem (inter_mem (h _ (hu _ (.inl rfl))) (h _ (hu _ (.inr rfl))))
  rcases c with _ | s
  · refine ⟨map (fun t : ℝ => t * u) atTop, inferInstance, fun l h => mem_map.2 <| eventually_all.2 fun s => ?_⟩
    filter_upwards [eventually_gt_atTop ((s : ℂ) / I ^ (l : ℕ)).re] with t ht
    simpa only [loop, sub_div, sub_re, mul_div_assoc, re_ofReal_mul, h, mul_one, sub_pos]
  · refine ⟨map (fun t : ℝ => s + t * u) (𝓝[>] 0), inferInstance, fun l h => mem_map.2 <| eventually_all.2 fun s' => ?_⟩
    obtain rfl | ne := eq_or_ne s' s
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simpa only [loop, Function.update_self, add_sub_cancel_left, mul_div_assoc, re_ofReal_mul, h, mul_one]
    · simp only [loop, Function.update_of_ne ne]
      refine (continuousAt_const.eventually_lt (by fun_prop) ?_).filter_mono nhdsWithin_le_nhds
      rw [ofReal_zero, zero_mul, add_zero]
      exact lt_of_lt_of_le (by simpa [sub_eq_zero] using ne.symm) (exists_side (s - s')).choose_spec

section
variable [Monoid G] {M M' : Cochain P G} {e : ℕ}

theorem holonomy_turn (M : Cochain P G) (c) : holonomy M (Chart.turn c) =
    M (.loop c 0) (.loop c 1) * (M (.loop c 1) (.loop c 2) * (M (.loop c 2) (.loop c 3) * M (.loop c 3) (.loop c 0))) := by
  simp [Chart.turn]

theorem IsCocycle.congr (h : IsCocycle M) (h₁ : ∀ i, M' i i = 1) (h₂ : ∀ i j : Chart P, (i.set ∩ j.set).Nonempty → M' i j = M i j) : IsCocycle M' :=
  ⟨h₁, fun hi hj hk => by rw [h₂ _ _ ⟨_, hi, hj⟩, h₂ _ _ ⟨_, hj, hk⟩, h₂ _ _ ⟨_, hi, hk⟩, h.trans hi hj hk]⟩

theorem IsRep.congr (h : IsRep e M) (h₁ : ∀ i, M' i i = 1) (h₂ : ∀ i j : Chart P, (i.set ∩ j.set).Nonempty → M' i j = M i j) : IsRep e M' :=
  ⟨h.toIsCocycle.congr h₁ h₂, fun c => by
    simpa only [holonomy, Chart.turn, List.map_map, Function.comp_def, h₂ _ _ (Chart.loop_overlap c _)] using h.turn c⟩

theorem IsCocycle.conj (h : IsCocycle M) (g : Chart P → Gˣ) : IsCocycle fun i j => (g i).val * M i j * (g j)⁻¹.val :=
  ⟨fun i => by simp [h.refl], fun hi hj hk => by simp [← h.trans hi hj hk, mul_assoc]⟩

theorem holonomy_conj_turn (M : Cochain P G) (g : Chart P → Gˣ) (c) : holonomy (fun i j => (g i).val * M i j * (g j)⁻¹.val) (Chart.turn c) =
    (g (.loop c 0)).val * holonomy M (Chart.turn c) * (g (.loop c 0))⁻¹.val := by
  simp [holonomy_turn, mul_assoc]

theorem IsRep.conj (h : IsRep e M) (g : Chart P → Gˣ) : IsRep e fun i j => (g i).val * M i j * (g j)⁻¹.val :=
  ⟨h.toIsCocycle.conj g, fun c => by rw [holonomy_conj_turn, Units.conj_pow, h.turn]; simp⟩

theorem IsCocycle.op (h : IsCocycle M) : IsCocycle fun i j => MulOpposite.op (M j i) :=
  ⟨fun i => by simp [h.refl], fun hi hj hk => by simp [← h.trans hk hj hi]⟩

theorem IsRep.op (h : IsRep e M) : IsRep e fun i j => MulOpposite.op (M j i) := by
  refine ⟨h.toIsCocycle.op, fun c => ?_⟩
  have H (k l) (e : k + 1 = l) (x) : M (.loop c k) (.loop c l) * (M (.loop c l) (.loop c k) * x) = x := by
    obtain ⟨z, a, b⟩ := Chart.loop_overlap c k
    rw [← e, ← mul_assoc, h.inv a b, one_mul]
  have : holonomy M (Chart.turn c) * ((holonomy (fun i j => MulOpposite.op (M j i)) (Chart.turn c)).unop * 1) = 1 := by
    simp only [holonomy_turn, MulOpposite.unop_mul, MulOpposite.unop_op, mul_assoc, H 0 1 rfl, H 1 2 rfl, H 2 3 rfl, H 3 0 rfl]
  exact MulOpposite.unop_injective (by simpa [h.turn] using pow_mul_pow_eq_one e this)

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] {M : Cochain P (Matrix ι ι R)}

theorem IsCocycle.dual (h : IsCocycle M) : IsCocycle fun i j => (M j i)ᵀ := h.op.map (transposeRingEquiv ι R).symm

theorem IsRep.dual (h : IsRep e M) : IsRep e fun i j => (M j i)ᵀ := h.op.map (transposeRingEquiv ι R).symm

end

theorem NormLE.of_entries {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Cochain P (Matrix ι ι ℂ)} {Λ : ℝ} (h : ∀ i j a b, ‖M i j a b‖ ≤ Λ) (h₀ : 0 ≤ Λ) :
    NormLE (ι → ℂ) M (Fintype.card ι * Λ) := fun i j v => by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (norm_sum_le_of_le _ (n := fun _ => Λ * ‖v‖) fun b _ => ?_).trans (by simp [mul_assoc])
  exact norm_mul_le_of_le (h i j a b) (norm_le_pi_norm v b)

end PCurvatureTheory
