import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.Statement

open Filter Topology
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.WittJets AbcNumberFields.DegreeFree

variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

private theorem keepsSub_iInf (n : Lvl M) {ι : Type} (S : ι → M.Sub Unit) (h : ∀ i, n.KeepsSub (S i)) :
    n.KeepsSub (⨅ i, S i) := by
  obtain ⟨C, -, -, keeps⟩ := n.exists_cells
  refine (keeps _).1 (keepsSub_of_stab fun E _ => ?_)
  refine le_iInf fun i => (PP.Sub.mapEnd_mono _ (iInf_le S i)).trans ?_
  exact stab_cellCalculus ((keeps (S i)).2 (h i)) _

private theorem step_eq_iInf {L : Type} [RkLat L] (z : ℕ → Fil L) (w : Fil L) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (near : ∀ D, Near (z D) w (e D)) (a : ℝ) :
    w.step a = ⨅ D, (z D).step (a - e D) := by
  refine le_antisymm (le_iInf fun D => (near D).2 a) ?_
  rw [w.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨D, hD⟩ := (he.eventually (gt_mem_nhds (half_pos (sub_pos.2 (Set.mem_Iio.1 hb))))).exists
  refine (iInf_le _ D).trans (((near D).1 (a - e D)).trans (w.anti ?_))
  linarith

private theorem keeps_of_tendsNear {p : ℕ} (hp : 1 < p) (n : Lvl M) {z : ℕ → M.F} {w : M.F}
    (hz : ∀ D, n.Keeps (z D)) (lim : TendsNear p z w) : n.Keeps w := by
  obtain ⟨c, hc⟩ := lim
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.1 hc
  have pos : (1 : ℝ) < p := by exact_mod_cast hp
  have he : Tendsto (fun D : ℕ => |c| / (p : ℝ) ^ (D + D₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt pos).comp (tendsto_add_atTop_nat D₀))
  have near : ∀ D, Near (z (D + D₀)) w (|c| / (p : ℝ) ^ (D + D₀)) := fun D =>
    (hD₀ _ (Nat.le_add_left D₀ D)).mono (div_le_div_of_nonneg_right (le_abs_self c) (by positivity))
  intro a
  rw [step_eq_iInf (fun D => z (D + D₀)) w _ he near a]
  exact keepsSub_iInf n _ fun D => hz (D + D₀) _

theorem overLimit : OverLimit := by
  intro p _ m Ω κ X 𝒩 x y hx lim M Φ h n hn
  obtain ⟨c, hc⟩ := lim
  exact keeps_of_tendsNear (Fact.out : p.Prime).one_lt n (fun D => hx D M Φ h n hn)
    ⟨c, hc.mono fun D hD => (near_homFiltration h).2 hD⟩

end AbcNumberFields.DegreeFree.Continued.Line
