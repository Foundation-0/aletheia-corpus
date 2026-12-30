module
public import AbcConjecture.Foundations.WittJets.ExactJets.Gradings
public import AbcConjecture.Foundations.JetTheory.GradedPoints.Words
public import AbcConjecture.Foundations.JetTheory.DenseCore
import AbcConjecture.Foundations.WittJets.ExactJets.Words.Pullback
import all AbcConjecture.Foundations.JetTheory.DenseCore

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone JetTheory
variable {p m : ℕ} [Fact p.Prime]

theorem exists_inverseDoubleCosetSystem {M : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} {ζ : Sm p m → M.F} (h : ExactModuleLaws m κ ζ)
    (inv : GradedPoints.ValueInv (fun N : {N : Sm p m // IsAdmissibleModule N} => ζ N.1) fun (g : FinitaryGLZModPow p m) N => ⟨mv g N.1, N.2.mv g⟩)
    (rm : ∀ l j, j ≤ m + 1 → ∃ o, Fil.Opp (ζ (ln (JetTheory.fr (1 : FinitaryGLZModPow p m) l) j)) o ∧
      ∀ N, (∃ j' ≤ j, N = ln (JetTheory.fr (1 : FinitaryGLZModPow p m) l) j') ∨ LivesOffFrameVector 1 l N →
        Fil.Keeps (ζ (ln (JetTheory.fr (1 : FinitaryGLZModPow p m) l) j)) o (ζ N)) :
    ∃ (Ω : FiniteLengthSystem.{0} (Kb p)) (X : ExactModuleSystem m Ω κ) (φ : Ω.toPP.Hom M.toPP) (hφ : FiniteLengthSystem.PreservesLength φ),
      ∀ N, IsAdmissibleModule N → FiniteLengthSystem.mapFiltration₂ φ (hφ Unit) (X.ζ N) = ζ N := by
  classical
  obtain ⟨Ω, φ, hφ, a, x₀, mass, hx, move⟩ := GradedPoints.exists_act_words
    (σ := fun (g : FinitaryGLZModPow p m) (N : {N : Sm p m // IsAdmissibleModule N}) => ⟨mv g N.1, N.2.mv g⟩)
    (fun N => Subtype.ext (mv_one N.1)) (fun g g' N => Subtype.ext (mv_mul g g' N.1)) inv
    (o := ⟨⊥, .inl Submodule.fg_bot⟩) fun g => by simpa only [mv_bot] using h.bot
  let ζ₀ : Sm p m → Ω.F := fun N => if hN : IsAdmissibleModule N then x₀ ⟨N, hN⟩ else 0
  have ζ₀_eq : ∀ {N} (hN : IsAdmissibleModule N), ζ₀ N = x₀ ⟨N, hN⟩ := fun hN => dite_eq_left hN
  have e : ∀ N, IsAdmissibleModule N → FiniteLengthSystem.mapFiltration₂ φ (hφ Unit) (ζ₀ N) = ζ N := fun N hN => by rw [ζ₀_eq hN, hx]
  have equi : ∀ g N, IsAdmissibleModule N → a.fil g (ζ₀ N) = ζ₀ (mv g N) := fun g N hN => by
    rw [ζ₀_eq hN, ζ₀_eq (hN.mv g), move]
  refine ⟨Ω, ⟨⟨a.toAct, a.lg⟩, ζ₀, h.pull φ (hφ Unit) e mass, equi, fun g l j hj => ?_⟩, φ, hφ, e⟩
  have lg : FiniteLengthSystem.PreservesLength (φ.comp (a.hom g⁻¹)) := FiniteLengthSystem.PreservesLength.comp (a.lg g⁻¹) hφ
  have back : ∀ N, IsAdmissibleModule N → FiniteLengthSystem.mapFiltration₂ (φ.comp (a.hom g⁻¹)) (lg Unit) (ζ₀ N) = ζ (mv g⁻¹ N) := fun N hN => by
    rw [← e _ (hN.mv g⁻¹), ← equi g⁻¹ N hN]
    rfl
  have line : ∀ i, mv g⁻¹ (ln (JetTheory.fr g l) i) = ln (JetTheory.fr (1 : FinitaryGLZModPow p m) l) i := fun i => by
    rw [map_line₂, ← inv_mul_cancel g]
    rfl
  obtain ⟨o, opp, keeps⟩ := rm l j hj
  refine ⟨M, φ.comp (a.hom g⁻¹), lg, o, by rwa [back _ (.inl (fg_line _ _)), line], fun N hN => ?_⟩
  rw [back _ (.inl (fg_line _ _)), line]
  rcases hN with ⟨i, hi, rfl⟩ | hN
  · rw [back _ (.inl (fg_line _ _)), line]
    exact keeps _ (.inl ⟨i, hi, rfl⟩)
  · rw [back _ hN.adms]
    exact keeps _ (.inr (by simpa only [inv_mul_cancel] using hN.mv g⁻¹))

variable [NeZero p] {W : ResData p} (c : Core W) {n : ℕ}

def incComb (ζ : Heights.Comb c.W' n) : Heights.Comb W n := fun E a => c.inc (ζ E a)

omit [NeZero p] in
private theorem incComb_apply (ζ : Heights.Comb c.W' n) {σ : Type} [Fintype σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) (a) :
    incComb c ζ E a = c.inc (ζ E a) := rfl

omit [NeZero p] in
private theorem mapFiltration_comp_inclusion {Ω : FiniteLengthSystem.{0} (Kb p)} {φ : Ω.toPP.Hom c.W'.M.toPP} (h : FiniteLengthSystem.PreservesLength φ) (x : Ω.F) :
    FiniteLengthSystem.mapFiltration₂ (c.φ.comp φ) (h.comp c.lg Unit) x = c.inc (FiniteLengthSystem.mapFiltration₂ φ (h Unit) x) := Fil.ext rfl

omit [NeZero p] in
private theorem inc_lab_eq_lab (l : ℝ≥0) {Γ : Type} {Z : NameSampleSpace → Γ} (h : Loc Z) : c.inc (Heights.lab c.W' l Z) = Heights.lab W l Z :=
  (c.inc_smul l (FZ c.W' Z)).trans (congrArg (l • ·) (c.inclusion_variableFiltration h))

theorem isZeta_inc {ζ : Heights.Comb c.W' n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : Heights.IsZeta ζ κ κ₁ l) :
    Heights.IsZeta (incComb c ζ) κ κ₁ l where
  add E a b hE := by rw [incComb_apply, incComb_apply, incComb_apply, h.add E a b hE, c.inc_box]
  smul E t a hE := by rw [incComb_apply, incComb_apply, h.smul E t a hE, c.inc_smul]
  gram E a b hE := by rw [incComb_apply, incComb_apply, (c.inner_norm_inclusion _ _).1, h.gram E a b hE]
  sub E i a hE h0 := by rw [incComb_apply, incComb_apply, h.sub E i a hE h0]
  equi E a g hE := by rw [incComb_apply, incComb_apply, ← c.inc_g, h.equi E a g hE]
  shear E a α γ β χ ne hβ hE hl := by rw [incComb_apply, incComb_apply, h.shear E a α γ β χ ne hβ hE hl]
  shift_invariant E Z f a hE hZ ha := by
    rw [incComb_apply, incComb_apply, ← inc_lab_eq_lab c l hZ.2.1, ← c.inc_box, ← c.inc_box, h.shift_invariant E Z f a hE hZ ha]
  mod E E' a hE hE' := by
    rw [incComb_apply, incComb_apply, c.isometry_inc.dist_eq]
    exact h.mod E E' a hE hE'
  massF E Z a hE hZ := by
    rw [incComb_apply, ← inc_lab_eq_lab c 1 (hE.1.pair hZ.2.1), (c.inner_norm_inclusion _ _).1, h.massF E Z a hE hZ]
  inX E a _ := (c.range_inc _).1 ⟨_, rfl⟩
  prod E Z a b y y' hE hZ hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.fixed_iff_exists_core.1 hy
    obtain ⟨x', hx', rfl⟩ := c.fixed_iff_exists_core.1 hy'
    rw [incComb_apply, incComb_apply, ← c.inc_box, ← c.inc_box, c.isometry_inc.dist_eq, c.isometry_inc.dist_eq,
      c.isometry_inc.dist_eq, h.prod E Z a b x x' hE hZ hx hx']
  mean E a hE := by rw [incComb_apply, (c.inc_law _).2, h.mean E a hE]
  tail E a A hE := by
    rw [incComb_apply, ← c.inclusion_clip, c.isometry_inc.dist_eq, (c.inner_norm_inclusion _ 0).2]
    exact h.tail E a A hE

private def incBlocks {ζ : Heights.Comb c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → NameSampleSpace → ZMod (p ^ n)}
    (b : Blocks ζ κ j E) : Blocks (incComb c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  lg β := (b.lg β).comp c.lg
  orth β β' N N' ne hN hN' := by
    rw [mapFiltration_comp_inclusion c (b.lg β), mapFiltration_comp_inclusion c (b.lg β'), (c.inner_norm_inclusion _ _).1, b.orth β β' N N' ne hN hN']
  lineZ β y i hi := by rw [mapFiltration_comp_inclusion c (b.lg β), b.lineZ β y i hi, incComb_apply]
  lineX β i hi := by rw [mapFiltration_comp_inclusion c (b.lg β), b.lineX β i hi, incComb_apply]

theorem Exact.inc {ζ : Heights.Comb c.W' n} {κ : ℝ} (h : Exact ζ κ) : Exact (incComb c ζ) κ where
  pos := h.pos
  zeta := let ⟨κ₁, l, z⟩ := h.zeta; ⟨κ₁, l, isZeta_inc c z⟩
  normal E a hE := (normal_mapFiltration_iff c.φ (c.lg Unit)).2 (h.normal E a hE)
  blocks j E hj hE := (h.blocks j E hj hE).map (incBlocks c)

end AbcFoundations.WittJets
