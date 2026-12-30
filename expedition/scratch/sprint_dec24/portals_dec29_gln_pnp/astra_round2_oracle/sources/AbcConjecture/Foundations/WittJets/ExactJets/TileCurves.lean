module
public import AbcConjecture.Foundations.WittJets.Definitions.ExactModules
public import AbcConjecture.Foundations.JetTheory.WindowJets
import AbcConjecture.Foundations.WittJets.ExactJets.TileCurves.Plane

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone JetTheory
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W} [W.IsDense] {η l : ℝ}

def tileLabelsMiddleSum {n : ℕ} (x y : UniformVariablePoint W n) (X Y : NameSampleSpace → ZMod (p ^ n)) : OnePoint (Kb p) → W.M.F :=
  labelsAtZeroOneInfty (x X) (x (fun ω => X ω + Y ω) ⊞₂ y Y) (x Y)
def tileLabelsFirstSum {n : ℕ} (x y : UniformVariablePoint W n) (X Y : NameSampleSpace → ZMod (p ^ n)) : OnePoint (Kb p) → W.M.F :=
  labelsAtZeroOneInfty (x X ⊞₂ y Y) (x fun ω => X ω + Y ω) (x Y)
def fibV {n : ℕ} (x y : UniformVariablePoint W n) (X Y : NameSampleSpace → ZMod (p ^ n)) (s : ZMod p) : W.M.F :=
  (x X ⊞₂ x Y) ⊞₂ (x (fun ω => X ω + (s.val : ZMod (p ^ n)) * Y ω) ⊞₂ y Y)

omit [W.IsDense] in
private theorem g_labelsAtZeroOneInfty (σ : Ren) (a b c : W.M.F) (v : OnePoint (Kb p)) :
    σ • labelsAtZeroOneInfty a b c v = labelsAtZeroOneInfty (σ • a) (σ • b) (σ • c) v := by
  unfold labelsAtZeroOneInfty
  split_ifs <;> rfl

theorem tile_curve (h : JetTheory.Par p η l) (L : Levels D η l) (j : ℕ) {X Y : NameSampleSpace → ZMod (p ^ (j + 1))}
    (hE : Unif (pair X Y)) :
    let x := UniformVariablePoint.mul (lo η l).toNNReal (L.G (j + 1))
    let y := UniformVariablePoint.mul (lo η l).toNNReal ((L.G j).up (j + 1))
    hC p (nodes3 p) (tileLabelsMiddleSum x y X Y) = hC p (nodes3 p) (tileLabelsFirstSum x y X Y) ∧
      ∀ s : ZMod p, dist (hInf p (nodes3 p) (tileLabelsMiddleSum x y X Y) (rat p s)) (fibV x y X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * wd η := by
  intro x y
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hx : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • windowIndicator η l) x := by
    simpa using hG'.smul h hG (lo η l).toNNReal
  have ex := hx.isNormalPoint₂.eqv
  have ey : Eqv y := (O.lift_smul_G h hG _).isNormalPoint₂.eqv
  obtain ⟨σ, eX, eY⟩ := LiftCurves.exists_conj hE
  have sum : ∀ c : ZMod (p ^ (j + 1)), σ • x (fun ω => X ω + c * Y ω) =
      x fun ω => Tile.eX p j ω + c * Tile.eY p j ω := fun c => by
    rw [ex σ _ (hE.add_fun (c * ·)).fst, Tile.eX, Tile.eY, ← eX, ← eY]
    rfl
  have sum₁ := sum 1
  simp only [one_mul] at sum₁
  refine ⟨Tile.hC_eq_of_off fun s hs => MulAction.injective σ ?_, fun s => ?_⟩
  · obtain ⟨memA, grA⟩ := Tile.curveA h hG hx (.inl hs)
    obtain ⟨memB, grB⟩ := Tile.curveB h hG hx (.inl hs)
    simp only [Tile.g_hInf, tileLabelsMiddleSum, tileLabelsFirstSum, g_labelsAtZeroOneInfty, g_box, ex σ _ hE.fst, ex σ _ hE.snd, ey σ _ hE.snd, sum₁, eX, eY]
    exact O.eq_of_gr h hG memA memB (grA.trans grB.symm)
  · rw [← dist_smul σ]
    simp only [Tile.g_hInf, tileLabelsMiddleSum, fibV, g_labelsAtZeroOneInfty, g_box, ex σ _ hE.fst, ex σ _ hE.snd, ey σ _ hE.snd, sum₁, sum, eX, eY]
    exact Tile.dist_tileFiber h hG hx s

end AbcFoundations.WittJets
