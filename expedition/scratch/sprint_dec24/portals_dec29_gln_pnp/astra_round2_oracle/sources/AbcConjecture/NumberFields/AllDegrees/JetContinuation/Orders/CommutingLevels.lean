import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.LeafStatement


open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree

namespace LeafToriCarry
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem near_tor_inv {p D : ℕ} (hp : p ≠ 0) {N₁ N₂ : Lvl M}
    (hC : Fil.Comm (fun b : Bool => if b then N₂.up else N₁.up) (fun b => if b then N₂.dn else N₁.dn))
    {y : M.F} (hk : Fil.Keeps (N₁.up ⊞₂ N₂.up) (N₁.dn ⊞₂ N₂.dn) y) {c : ℝ} (hF : N₁.IsFinePeriodic p D c y) (t : Kˣ) :
    Near (ofUnit (N₁.tor p D t⁻¹) • y) (ofUnit (N₂.tor p D t) • y) ((c + c) / (p : ℝ) ^ D) := by
  obtain ⟨C, coord, -⟩ := hC.exists_cells
  have H₁ : IsL2 C fun q => q false :=
    ⟨measurable_pi_apply _, LevelFunctions.memLp_of_cells C (measurable_pi_apply _) fun a => (coord false a).1⟩
  have H₂ : IsL2 C fun q => q true :=
    ⟨measurable_pi_apply _, LevelFunctions.memLp_of_cells C (measurable_pi_apply _) fun a => (coord true a).1⟩
  have e₁ : cellLevel H₁ = N₁ := cellLevel_eq H₁ (fun a => (coord false a).1) fun a => (coord false a).2
  have e₂ : cellLevel H₂ = N₂ := cellLevel_eq H₂ (fun a => (coord true a).1) fun a => (coord true a).2
  have eL : (H₁.add H₂).mem.toLp (fun q => q false + q true) = H₁.mem.toLp _ + H₂.mem.toLp _ :=
    H₁.mem.toLp_add H₂.mem
  have up : (cellLevel (H₁.add H₂)).up = N₁.up ⊞₂ N₂.up := by
    rw [← e₁, ← e₂]
    show C.lev _ = C.lev _ ⊞₂ C.lev _
    rw [← C.lev_add]
    exact congrArg C.lev eL
  have dn : (cellLevel (H₁.add H₂)).dn = N₁.dn ⊞₂ N₂.dn := by
    rw [← e₁, ← e₂]
    show C.lev _ = C.lev _ ⊞₂ C.lev _
    rw [← C.lev_add, ← neg_add]
    exact congrArg (fun f => C.lev (-f)) eL
  have keeps : (cellLevel (H₁.add H₂)).Keeps y := by
    show Fil.Keeps _ _ y
    rw [up, dn]
    exact hk
  have F₀ : (cellLevel (H₁.add H₂)).IsFinePeriodic p D 0 y := Lvl.IsFinePeriodic.of_keeps keeps
  have F₁ : (cellLevel H₁).IsFinePeriodic p D c y := e₁ ▸ hF
  have F₂ : (cellLevel H₂).IsFinePeriodic p D c y := by
    intro f hf hper
    have back : ∀ a, f (a - 1 / (p : ℝ) ^ D) = f a := fun a => by
      rw [← hper (a - 1 / (p : ℝ) ^ D), sub_add_cancel]
    have sh := shifts_biperiodic H₁ (H₁.add H₂) F₁ F₀ (φ := fun q : ℝ × ℝ => f (q.2 - q.1))
      (hf.comp (measurable_snd.sub measurable_fst))
      (fun b a => by simp only; rw [sub_add_eq_sub_sub, back])
      (fun a b => by simp only; rw [add_sub_right_comm, hper])
    rw [add_zero] at sh
    rw [cellLevel_fn H₂ hf]
    convert sh using 2
    funext q
    simp
  have fix : ofUnit ((cellLevel (H₁.add H₂)).tor p D t) • y = y :=
    unit_smul_eq fun a => by rw [Lvl.tor_val]; exact Lvl.stab_fn (keeps a) _
  have near := near_tor_add H₁ H₂ hp F₁ F₂ t
  rw [fix, e₁, e₂, map_mul, mul_smul] at near
  have := near.symm.smul (ofUnit (N₁.tor p D t))⁻¹
  rw [inv_smul_smul, ← map_inv, ← map_inv] at this
  exact this.symm

end LeafToriCarry
end AbcNumberFields.DegreeFree.Continued
