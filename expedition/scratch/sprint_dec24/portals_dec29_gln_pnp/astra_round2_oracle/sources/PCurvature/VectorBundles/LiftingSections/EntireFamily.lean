import PCurvature.VectorBundles.LiftingSections.SmoothSplitting
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Lp.lpSpace

noncomputable section

namespace PCurvatureTheory
open Filter Metric Topology
open scoped PowerSeries ENNReal

variable {P : Finset ℂ} {e : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

structure IsFamily (e : ℕ) (M : ℂ → Cochain P (Matrix ι ι ℂ)) (n : ℕ) : Prop where
  rep (t) : IsRep e (M t)
  holo (i j a b) : Differentiable ℂ (M · i j a b)
  norm_le (t) : ‖t‖ ≤ 1 → ∀ i j a b, ‖M t i j a b‖ ≤ 2 ^ n

structure GermFamily (M : ℂ → Cochain P (Matrix ι ι ℂ)) (r : ℝ) (w : ℂ → ℝ) (Y : ℂ → ι → ℂ⟦X⟧) : Prop where
  holo (a j) : DifferentiableOn ℂ (fun t => PowerSeries.coeff j (Y t a)) (ball 0 r)
  mem : ∀ t ∈ ball 0 r, Y t ∈ germs (M t) w

namespace Lift

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (E) in
def hardy : Submodule ℂ (lp (fun _ : ℂ => E) ∞) where
  carrier := {f | DifferentiableOn ℂ (f : ℂ → E) (ball 0 1)}
  zero_mem' := differentiableOn_const 0
  add_mem' := DifferentiableOn.add
  smul_mem' c _ h := DifferentiableOn.const_smul h c

instance [CompleteSpace E] : CompleteSpace (hardy E) := by
  refine IsClosed.completeSpace_coe (hs := IsSeqClosed.isClosed fun f g hf h => ?_)
  refine (TendstoUniformlyOn.tendstoLocallyUniformlyOn (p := atTop) (F := fun n t => f n t) ?_).differentiableOn (.of_forall hf) isOpen_ball
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => (Metric.tendsto_nhds.1 h ε hε).mono fun n hn t _ => lt_of_le_of_lt ?_ hn
  rw [dist_comm, dist_eq_norm, dist_eq_norm]
  exact lp.norm_apply_le_norm (by simp) (f n - g) t

theorem norm_apply_le (f : hardy E) (t : ℂ) : ‖f.1 t‖ ≤ ‖f‖ := lp.norm_apply_le_norm (by simp) f.1 t

def value (t : ℂ) : hardy E →L[ℂ] E :=
  LinearMap.mkContinuous ⟨⟨(·.1 t), fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1 fun f => (norm_apply_le f t).trans (one_mul _).ge

theorem exists_map (T : ℂ → F →ₗ[ℂ] E) {c : ℝ} (le : ∀ v t, ‖T t v‖ ≤ c * ‖v‖) (holo : ∀ v, DifferentiableOn ℂ (T · v) (ball 0 1)) :
    ∃ S : F →L[ℂ] hardy E, (∀ v, ‖S v‖ ≤ c * ‖v‖) ∧ ∀ v t, value t (S v) = T t v :=
  let S : F →ₗ[ℂ] hardy E :=
    { toFun v := ⟨⟨(T · v), memℓp_infty ⟨_, Set.forall_mem_range.2 (le v)⟩⟩, holo v⟩
      map_add' v w := Subtype.ext (lp.ext (funext fun t => (T t).map_add v w))
      map_smul' c v := Subtype.ext (lp.ext (funext fun t => (T t).map_smul c v)) }
  have h (v) : ‖S v‖ ≤ c * ‖v‖ := lp.norm_le_of_forall_le' (f := (S v).1) _ (le v)
  ⟨S.mkContinuous c h, h, fun _ _ => rfl⟩

variable (E) in
theorem exists_hardy [CompleteSpace E] : ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℂ V) (_ : CompleteSpace V) (ev : ℂ → V →L[ℂ] E),
    (fun v t => ev t v).Injective ∧ (∀ v t, ‖ev t v‖ ≤ ‖v‖) ∧ (∀ v, DifferentiableOn ℂ (ev · v) (ball 0 1)) ∧
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (T : ℂ → F →ₗ[ℂ] E) (c : ℝ), (∀ v t, ‖T t v‖ ≤ c * ‖v‖) →
      (∀ v, DifferentiableOn ℂ (T · v) (ball 0 1)) → ∃ S : F →L[ℂ] V, (∀ v, ‖S v‖ ≤ c * ‖v‖) ∧ ∀ v t, ev t (S v) = T t v :=
  ⟨hardy E, inferInstance, inferInstance, inferInstance, value, fun _ _ h => Subtype.ext (lp.ext h), norm_apply_le, (·.2), fun _ _ _ T _ => exists_map T⟩

theorem coeff_series [CompleteSpace E] {f : ℂ → E} (h : AnalyticAt ℂ f 0) (j : ℕ) :
    ∃ v, ∀ l : E →L[ℂ] ℂ, PowerSeries.coeff j (series fun z => l (f z)) = l v := by
  refine ⟨(j.factorial : ℂ)⁻¹ • iteratedDeriv j f 0, fun l => ?_⟩
  have := l.iteratedFDeriv_comp_left (h.contDiffAt (n := j)) le_rfl
  simp only [Function.comp_def] at this
  simp only [series, PowerSeries.coeff_mk, map_smul, iteratedDeriv, this]; rfl

end Lift

open Lift in
theorem exists_germFamily (h₀ : 0 ∉ P) (he : 0 < e) (ι : Type) [Fintype ι] [DecidableEq ι] : ∃ C : ℕ,
    ∀ (M : ℂ → Cochain P (Matrix ι ι ℂ)) (n k : ℕ), IsFamily e M n → 0 < n → C * n ≤ k →
    ∀ y ∈ germs (M 0) (far · ^ k), ∃ Y, Y 0 = y ∧ GermFamily M 1 (C ^ k * far · ^ k) Y := by
  obtain ⟨C, lift⟩ := exists_lift P he
  refine ⟨C * (Fintype.card ι + 1), fun M n k hM hn hk y ⟨f', hf', le', hy⟩ => ?_⟩
  obtain ⟨τ, hτ, fix⟩ : ∃ τ : ℂ → ℂ, (∀ t, ‖τ t‖ ≤ 1) ∧ ∀ t ∈ ball 0 1, τ t = t :=
    ⟨fun t => if ‖t‖ ≤ 1 then t else 0, fun t => by beta_reduce; split_ifs <;> simp [*], fun t h => by simp [(mem_ball_zero_iff.1 h).le]⟩
  have norm (t) (h : ‖t‖ ≤ 1) : NormLE (ι → ℂ) (M t) (2 ^ ((Fintype.card ι + 1) * n)) := by
    refine (NormLE.of_entries (hM.norm_le t h) (by positivity)).mono ?_
    rw [add_mul, one_mul, pow_add]; gcongr
    exact_mod_cast (Nat.le_mul_of_pos_right _ hn).trans Nat.lt_two_pow_self.le
  obtain ⟨V, _, _, _, ev, inj, ev_le, holo, map⟩ := exists_hardy (ι → ℂ)
  have act (i j) := map V (fun t => (M (τ t) i j).mulVecLin ∘ₗ (ev t).1) (2 ^ ((Fintype.card ι + 1) * n))
    (fun v t => (norm _ (hτ t) i j _).trans (mul_le_mul_of_nonneg_left (ev_le v t) (by positivity)))
    fun v => DifferentiableOn.congr (f := fun t a => ∑ b, M t i j a b * ev t v b)
      (differentiableOn_pi.2 fun a => .fun_sum fun b _ => (hM.holo i j a b).differentiableOn.mul (differentiableOn_pi.1 (holo v) b))
      fun t h => by rw [fix t h]; rfl
  choose N normN hN using act
  obtain ⟨s, norms, hs⟩ := map (ι → ℂ) (fun _ => .id) 1 (by simp) fun v => differentiableOn_const _
  obtain ⟨f, hf, le, eq⟩ := lift _ V _ (ι → ℂ) N (M 0) (ev 0) s _ k (isRep_of_eval (fun t => hM.rep (τ t)) _ inj hN) (hM.rep 0) normN (norm 0 (by simp))
    (fun v => (norms v).trans (one_mul _).le) (hs · 0) (fun i j v => (hN i j v 0).trans (by rw [fix 0 (by simp)]; rfl)) (by positivity)
    (by rwa [← mul_assoc]) f' hf' le'
  have near := Chart.mem_nhds (Chart.mem_at h₀)
  refine ⟨fun t a => series fun z => ev t (f (.at P 0) z) a, funext fun a => ?_, fun a j => ?_, fun t ht => ?_⟩
  · have : (fun z => ev 0 (f (.at P 0) z) a) =ᶠ[𝓝 0] (f' (.at P 0) · a) := mem_of_superset near fun z h => congrFun (eq _ z h) a
    simp only [hy, series, this.iteratedDeriv_eq]
  · obtain ⟨v, hv⟩ := Lift.coeff_series ((hf.holo _).analyticAt near) j
    exact (differentiableOn_pi.1 (holo v) a).congr fun t _ => hv ((.proj a : (ι → ℂ) →L[ℂ] ℂ) ∘L ev t)
  · refine ⟨fun i z => ev t (f i z), ⟨fun i j z hi hj => ?_, fun i => (ev t).differentiable.comp_differentiableOn (hf.holo i)⟩,
      fun i z h => (ev_le _ t).trans ((le i z h).trans ?_), fun _ => rfl⟩
    · exact (congrArg _ (hf.glued hi hj)).trans ((hN i j _ t).trans (by rw [fix t ht]; rfl))
    · have := far_pos z
      beta_reduce; gcongr; exact Nat.le_mul_of_pos_right _ (by omega)

end PCurvatureTheory
