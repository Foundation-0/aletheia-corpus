import AbcConjecture.NumberFields.AllDegrees.ContinuedJets

open Filter
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb ResData Core)

namespace RuleInclusion
variable {p : ℕ} [Fact p.Prime] {W : ResData p} (c : Core W) {n : ℕ}

theorem keepsLg_inc : FiniteLengthSystem.PreservesLength c.φ := c.lg

theorem inc_tor (N : Lvl c.W'.M) (D : ℕ) (t : (Kb p)ˣ) (x : c.W'.M.F) :
    c.inc (ofUnit (N.tor p D t) • x) = ofUnit ((N.map (keepsLg_inc c)).tor p D t) • c.inc x := by
  rw [← N.map_tor (keepsLg_inc c)]
  exact homFiltration_unit_smul (keepsLg_inc c) _ x

theorem inc_near {x y : c.W'.M.F} {δ : ℝ} : Near (c.inc x) (c.inc y) δ ↔ Near x y δ := near_homFiltration (keepsLg_inc c)

theorem inc_keeps (N : Lvl c.W'.M) {x : c.W'.M.F} (h : N.Keeps x) : (N.map (keepsLg_inc c)).Keeps (c.inc x) :=
  (JetTheory.keeps_mapFiltration_iff c.φ ((keepsLg_inc c) Unit)).2 h

theorem isTorusLevel_inc {ζ : Comb c.W' n} {ξ : CombOver c.W' n} {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → NameSampleSpace → ZMod (p ^ n)} {l : A} {N : Lvl c.W'.M} (h : IsTorusLevel ζ ξ Z l N) :
    IsTorusLevel (incComb c ζ) (fun Z w a => c.inc (ξ Z w a)) Z l (N.map (keepsLg_inc c)) := by
  refine ⟨fun a => inc_keeps c N (h.1 a), fun w a t hw => ?_⟩
  obtain ⟨C, hC⟩ := h.2 w a t hw
  refine ⟨C, hC.mono fun D hD => ?_⟩
  beta_reduce at hD ⊢
  rw [← inc_tor]
  exact (inc_near c).2 hD

variable [NeZero p]

theorem isTorusRule_inc {ζ : Comb c.W' n} {ξ : CombOver c.W' n} (h : IsTorusRule ζ ξ) :
    IsTorusRule (incComb c ζ) fun Z w a => c.inc (ξ Z w a) where
  base E a hE := congrArg c.inc (h.base E a hE)
  pull Z L w a hZ hL hw := congrArg c.inc (h.pull Z L w a hZ hL hw)
  torusRuleEquivariant Z w a g hZ hw := (c.inc_g g _).symm.trans (congrArg c.inc (h.torusRuleEquivariant Z w a g hZ hw))
  congr Z w w' a hZ hw hd := congrArg c.inc (h.congr Z w w' a hZ hw hd)
  torus Z l hZ := by
    obtain ⟨_, hN⟩ := h.torus Z l hZ
    exact ⟨_, isTorusLevel_inc c hN⟩
  fresh := by
    intro _ B _ _ _ _ Z Z' hZ hZ'
    obtain ⟨V, hV, hV', tor⟩ := h.fresh (B := B) Z Z' hZ hZ'
    refine ⟨V, hV, hV', fun b => ?_⟩
    obtain ⟨_, k, k'⟩ := tor b
    exact ⟨_, isTorusLevel_inc c k, isTorusLevel_inc c k'⟩
  shear E a α γ i χ ne hE hl := congrArg c.inc (h.shear E a α γ i χ ne hE hl)

omit [NeZero p] in
theorem filtrationMap_comp_inclusion {Ω : FiniteLengthSystem.{0} (Kb p)} {φ : Ω.toPP.Hom c.W'.M.toPP} (h : FiniteLengthSystem.PreservesLength φ) (x : Ω.F) :
    FiniteLengthSystem.mapFiltration₂ (c.φ.comp φ) (h.comp (keepsLg_inc c) Unit) x = c.inc (FiniteLengthSystem.mapFiltration₂ φ (h Unit) x) := Fil.ext rfl

def incBlocks {ζ : Comb c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → NameSampleSpace → ZMod (p ^ n)}
    (b : Blocks ζ κ j E) : Blocks (incComb c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  lg β := (b.lg β).comp (keepsLg_inc c)
  orth β β' N N' ne hN hN' := by
    rw [filtrationMap_comp_inclusion c (b.lg β), filtrationMap_comp_inclusion c (b.lg β'), (c.inner_norm_inclusion _ _).1, b.orth β β' N N' ne hN hN']
  lineZ β y i hi := by rw [filtrationMap_comp_inclusion c (b.lg β), b.lineZ β y i hi]; rfl
  lineX β i hi := by rw [filtrationMap_comp_inclusion c (b.lg β), b.lineX β i hi]; rfl

theorem hasWittAction_inc {ζ : Comb c.W' n} {ξ : CombOver c.W' n} {κ : ℝ} (h : HasWittAction ζ ξ κ) :
    HasWittAction (incComb c ζ) (fun Z w a => c.inc (ξ Z w a)) κ := by
  intro σ _ _ j hj E hE
  obtain ⟨b, hb⟩ := h j hj E hE
  refine ⟨incBlocks c b, fun β z => ?_⟩
  obtain ⟨C, hC⟩ := hb β z
  refine ⟨C, hC.mono fun D hD x hx => ?_⟩
  have key := (near_homFiltration (keepsLg_inc c)).2 (hD x hx)
  rw [homFiltration_unit_smul (keepsLg_inc c), map_wittUnipotent _ _ (keepsLg_inc c)] at key
  exact key

end RuleInclusion

theorem ruleInclusion : RuleInclusion := fun _ _ _ _ c _ _ _ _ =>
  ⟨RuleInclusion.isTorusRule_inc c, RuleInclusion.hasWittAction_inc c⟩

end AbcNumberFields.DegreeFree
