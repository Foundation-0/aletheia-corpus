module

public import AbcConjecture.Foundations.HarderNarasimhan.CurveLattice.GenericPoint

@[expose] public section

open Filter Topology
noncomputable section
namespace AbcFoundations
namespace HarderNarasimhan
namespace CurveLattice
open ValLat
variable {K : Type} [Field K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

theorem isCurvePoint_const (S : M.Sub Unit) : IsCurvePoint Λ fun _ => S := by
  have e : (Subbundle₂.const S).at Λ 0 = fun _ => S := funext fun s => Subbundle₂.const_fib S _
  exact e ▸ Cv.isCurve_at (Subbundle₂.const_finDeg S).1 0

theorem rk_strict : StrictMono (Cv.rk : Cv Λ M → ℝ) := fun x y h => by
  have hle : x.rk ≤ y.rk := val_mono (h.le OnePoint.infty)
  refine hle.lt_of_ne fun e => h.ne (Cv.ext fun s => eq_of_le_of_val_le (h.le s) ?_)
  rw [val_ev, val_ev, e]

theorem isCurve_of_tendsto_rank {g : OnePoint K → M.Sub Unit} {a : ℕ → Cv Λ M}
    (lim : ∀ s, Tendsto (fun n => (a n).rk) atTop (𝓝 (val (g s))))
    (h : ∀ n s, d1 (g s) ((a n).1 s) = |val (g s) - (a n).rk|) : IsCurvePoint Λ g := isCurve_of_approx fun ε hε => by
  have h₀ : Tendsto (fun n => |val (g OnePoint.infty) - (a n).rk|) atTop (𝓝 0) := by
    simpa using ((lim OnePoint.infty).const_sub (val (g OnePoint.infty))).abs
  obtain ⟨n, hn⟩ := (h₀.eventually_lt_const hε).exists
  exact ⟨a n, fun s => by rw [h, tendsto_nhds_unique (lim s) (lim OnePoint.infty)]; exact hn.le⟩

theorem rk_up (a : ℕ → Cv Λ M) (h : Monotone a) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => (a n).rk) atTop (𝓝 b.rk) := by
  have le : ∀ n s, (a n).1 s ≤ ⨆ n, (a n).1 s := fun n s => le_iSup (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).rk) atTop (𝓝 (val (⨆ n, (a n).1 s))) := fun s => by
    simpa only [val_ev] using RkLat.tendsto_val_iSup (a := fun n => (a n).1 s) fun _ _ hmn => h hmn s
  refine ⟨⟨_, isCurve_of_tendsto_rank lim fun n s => ?_⟩, le, lim OnePoint.infty⟩
  rw [d1_comm, d1_of_le (le n s), ← val_ev (a n) s, abs_of_nonneg (sub_nonneg.2 (val_mono (le n s)))]

theorem rk_down (a : ℕ → Cv Λ M) (h : Antitone a) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => (a n).rk) atTop (𝓝 b.rk) := by
  have le : ∀ n s, ⨅ n, (a n).1 s ≤ (a n).1 s := fun n s => iInf_le (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).rk) atTop (𝓝 (val (⨅ n, (a n).1 s))) := fun s => by
    simpa only [val_ev] using RkLat.tendsto_val_iInf (a := fun n => (a n).1 s) fun _ _ hmn => h hmn s
  refine ⟨⟨_, isCurve_of_tendsto_rank lim fun n s => ?_⟩, le, lim OnePoint.infty⟩
  rw [d1_of_le (le n s), ← val_ev (a n) s, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (val_mono (le n s)))]

theorem tendsto_val_of_d1 {c : Cv Λ M} {g : OnePoint K → M.Sub Unit}
    (h : Tendsto (fun s => d1 (c.1 s) (g s)) cofinite (𝓝 0)) : Tendsto (fun s => val (g s)) cofinite (𝓝 c.rk) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun s => by
    rw [Real.dist_eq, abs_sub_comm, ← val_ev c s]
    exact abs_val_sub_le _ _) h)

private theorem rel_le_d1 {L : Type*} [Lattice L] [ValLat L] (a b : L) : rel a b ≤ d1 a b := by
  linarith [d1_eq a b, rel_nonneg b a]

variable [Infinite K]

section Bundles
variable {𝔞 𝔟 : Subbundle₂ M} (ha : 𝔞.FinDeg) (hb : 𝔟.FinDeg) (f : ℕ)
include ha hb

theorem tendsto_at_inf :
    Tendsto (fun s => d1 ((𝔞.inf 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have le : ∀ s, (𝔞.inf 𝔟).at Λ f s ≤ 𝔞.at Λ f s ⊓ 𝔟.at Λ f s := fun s =>
    le_inf (Subbundle₂.fib_mono (Subbundle₂.le_def.2 fun _ => inf_le_left) _) (Subbundle₂.fib_mono (Subbundle₂.le_def.2 fun _ => inf_le_right) _)
  simpa only [d1_of_le (le _), val_at, sub_self] using
    (tendsto_val_inf_at (Λ := Λ) ha hb f).sub_const (𝔞.inf 𝔟).rk

theorem tendsto_at_join :
    Tendsto (fun s => d1 ((𝔞.join 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have le : ∀ s, 𝔞.at Λ f s ⊔ 𝔟.at Λ f s ≤ (𝔞.join 𝔟).at Λ f s := fun s =>
    sup_le (Subbundle₂.fib_mono Subbundle₂.le_join_left _) (Subbundle₂.fib_mono Subbundle₂.le_join_right _)
  have e : ∀ s, d1 ((𝔞.join 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.inf 𝔟).rk := fun s => by
    have := modular (𝔞.at Λ f s) (𝔟.at Λ f s)
    rw [val_at, val_at] at this
    rw [d1_comm, d1_of_le (le s), val_at]
    linarith [Subbundle₂.rk_join ha hb]
  simpa only [e, sub_self] using (tendsto_val_inf_at (Λ := Λ) ha hb f).sub_const (𝔞.inf 𝔟).rk
end Bundles

theorem exists_meet (x y : Cv Λ M) : ∃ m : Cv Λ M, Tendsto (fun s => d1 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) :=
  exists_generic fun ε hε => by
    obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := exists_near_pair x y (ε := ε / 3) (by positivity)
    refine ⟨Cv.gen Λ f _ (ha.1.inf hb.1), ?_⟩
    filter_upwards [(tendsto_at_inf (Λ := Λ) ha.1 hb.1 f).eventually_lt_const (u := ε / 3) (by positivity)] with s hs
    have h₁ := d1_triangle ((𝔞.inf 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) (x.1 s ⊓ y.1 s)
    have h₂ := d1_inf_inf_le (x.1 s) (𝔞.at Λ f s) (y.1 s) (𝔟.at Λ f s)
    rw [d1_comm] at h₂
    exact h₁.trans (by linarith [ha.2 s, hb.2 s])

theorem exists_join (x y : Cv Λ M) : ∃ j : Cv Λ M, Tendsto (fun s => d1 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) :=
  exists_generic fun ε hε => by
    obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := exists_near_pair x y (ε := ε / 3) (by positivity)
    refine ⟨Cv.gen Λ f _ (ha.1.join hb.1), ?_⟩
    filter_upwards [(tendsto_at_join (Λ := Λ) ha.1 hb.1 f).eventually_lt_const (u := ε / 3) (by positivity)] with s hs
    have h₁ := d1_triangle ((𝔞.join 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) (x.1 s ⊔ y.1 s)
    have h₂ := d1_sup_sup_le (x.1 s) (𝔞.at Λ f s) (y.1 s) (𝔟.at Λ f s)
    rw [d1_comm] at h₂
    exact h₁.trans (by linarith [ha.2 s, hb.2 s])

theorem isGLB_of_tendsto {x y m : Cv Λ M} (h : Tendsto (fun s => d1 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0)) :
    IsGLB {x, y} m := by
  refine ⟨fun z hz => le_of_tendsto_rel h fun s => (rel_anti_right _ ?_).trans (rel_le_d1 _ _),
    fun w hw => le_of_tendsto_rel h fun s => ?_⟩
  · rcases hz with rfl | rfl
    exacts [inf_le_left, inf_le_right]
  · rw [d1_comm]
    exact (rel_mono_left (le_inf (hw (by simp) s) (hw (by simp) s)) _).trans (rel_le_d1 _ _)

theorem isLUB_of_tendsto {x y j : Cv Λ M} (h : Tendsto (fun s => d1 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0)) :
    IsLUB {x, y} j := by
  refine ⟨fun z hz => le_of_tendsto_rel h fun s => ?_,
    fun w hw => le_of_tendsto_rel h fun s => (rel_anti_right _ ?_).trans (rel_le_d1 _ _)⟩
  · rw [d1_comm]
    refine (rel_mono_left ?_ _).trans (rel_le_d1 _ _)
    rcases hz with rfl | rfl
    exacts [le_sup_left, le_sup_right]
  · exact sup_le (hw (by simp) s) (hw (by simp) s)

theorem tendsto_of_isGLB {x y m : Cv Λ M} (h : IsGLB {x, y} m) :
    Tendsto (fun s => d1 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨m', hm⟩ := exists_meet x y
  rwa [h.unique (isGLB_of_tendsto hm)]

theorem tendsto_of_isLUB {x y j : Cv Λ M} (h : IsLUB {x, y} j) :
    Tendsto (fun s => d1 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨j', hj⟩ := exists_join x y
  rwa [h.unique (isLUB_of_tendsto hj)]

theorem rk_modular {x y j m : Cv Λ M} (hj : IsLUB {x, y} j) (hm : IsGLB {x, y} m) :
    j.rk + m.rk = x.rk + y.rk := by
  have h := (tendsto_val_of_d1 (tendsto_of_isLUB hj)).add (tendsto_val_of_d1 (tendsto_of_isGLB hm))
  simp only [modular, val_ev] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem exists_isLUB (S : Set (Cv Λ M)) : ∃ b, IsLUB S b := by
  choose j hj using fun x y : Cv Λ M => (exists_join x y).imp fun _ => isLUB_of_tendsto
  choose m hm using fun x y : Cv Λ M => (exists_meet x y).imp fun _ => isGLB_of_tendsto
  let : Lattice (Cv Λ M) :=
    { (inferInstance : PartialOrder (Cv Λ M)) with
      sup := j
      le_sup_left := fun x y => (hj x y).1 (by simp)
      le_sup_right := fun x y => (hj x y).1 (by simp)
      sup_le := fun x y z hx hy => (hj x y).2 (by simp [upperBounds, hx, hy])
      inf := m
      inf_le_left := fun x y => (hm x y).1 (by simp)
      inf_le_right := fun x y => (hm x y).1 (by simp)
      le_inf := fun x y z hx hy => (hm y z).2 (by simp [lowerBounds, hx, hy]) }
  let : BoundedOrder (Cv Λ M) :=
    { top := ⟨_, isCurvePoint_const ⊤⟩, le_top := fun _ _ => le_top, bot := ⟨_, isCurvePoint_const ⊥⟩, bot_le := fun _ _ => bot_le }
  let : ValLat (Cv Λ M) :=
    ⟨Cv.rk, fun x y => rk_modular (hj x y) (hm x y), rk_strict, fun a h _ => rk_up a h, fun a h _ => rk_down a h⟩
  exact exists_isLUB_of_bounded S

end CurveLattice
end HarderNarasimhan
end AbcFoundations
