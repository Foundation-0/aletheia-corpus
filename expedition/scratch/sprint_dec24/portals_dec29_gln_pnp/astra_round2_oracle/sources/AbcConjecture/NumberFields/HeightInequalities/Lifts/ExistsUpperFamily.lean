import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings

open scoped NNReal
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory

namespace ExistsUpper
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {Γ : Type} [Fintype Γ]

theorem isNormalPoint_congr {x y : (NameSampleSpace → Γ) → W.M.F} (h : ∀ E, Unif E → x E = y E) (hy : IsNormalPoint y) : IsNormalPoint x where
  eqv g E hE := by rw [h E hE, h _ (hE.variableMap₃ g), hy.eqv g E hE]
  inN E hE := h E hE ▸ hy.inN E hE

theorem le_congr [AddCommGroup Γ] {x y z : (NameSampleSpace → Γ) → W.M.F} (h : ∀ E, Unif E → x E = y E) (hy : ShiftLe y z) : ShiftLe x z :=
  fun E E' hE => by rw [h _ (show Unif fun ω => E ω + E' ω from (hE.add_fun id).fst), h E hE.fst, hy E E' hE]

theorem isNormalPoint_smul₃ {x : (NameSampleSpace → Γ) → W.M.F} (hx : IsNormalPoint x) (c : ℝ≥0) : IsNormalPoint fun E => c • x E where
  eqv g E hE := by rw [smul_comm, hx.eqv g E hE]
  inN E hE := (hx.inN E hE).smul c

theorem pre_one {j : ℕ} (x : UniformVariablePoint W j) : pre 1 x = fOf x :=
  funext fun L => by simp only [pre, fOf, one_smul]

theorem pre_smul {j : ℕ} (c : ℝ≥0) (x : UniformVariablePoint W j) : pre c (fun E => c • x E) = fun E => c • fOf x E :=
  funext fun L => by simp only [pre, fOf, HCone.smul_box]

theorem upper_succ {D : Digits W} {η l : ℝ} (L : Levels D η l) (i j : ℕ) :
    upper L (i + 1) (j + 1) = fOf (upper L i j) := by
  simp only [upper]

theorem upperFamily_isNormalPoint_and_le [NeZero p] [W.IsDense] (hPrefixOrder : PrefixOrder) {D : Digits W} {η l : ℝ} (hpar : JetTheory.Par p η l)
    (L : Levels D η l) : ∀ i j, IsNormalPoint (upper L i j) ∧ ShiftLe (upper L i j) (FZ W)
  | 0, j => ⟨(L.good j).isNormalPoint₂, (L.good j).le_F hpar⟩
  | i + 1, 0 => ⟨(L.good 0).isNormalPoint₂, (L.good 0).le_F hpar⟩
  | i + 1, j + 1 => by
    obtain ⟨hn, hle⟩ := upperFamily_isNormalPoint_and_le hPrefixOrder hpar L i j
    have h := hPrefixOrder (c := 1) hn (by simpa only [one_smul] using hle)
    simp only [pre_one, one_smul] at h
    rw [upper_succ]
    exact ⟨h.1, h.2.1⟩

end ExistsUpper

open ExistsUpper in
theorem existsUpper_of (hCutDatumUpper : CutDatumUpper) (hPrefixOrder : PrefixOrder)
    (hPrefixCutDatum : PrefixCutDatum) (hPrefixMeet : PrefixMeet) : ExistsUpper := by
  intro p _ _ W _ n i j l ρ t J η D L hN hpar hρ hij hjn
  induction i generalizing j with
  | zero => exact ⟨L.q j, hCutDatumUpper L hN hpar hjn hρ⟩
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨q, hq, hm, hle⟩ := ih (j := j) (by omega) (by omega)
    refine ⟨pre (hiN η l) q, hPrefixCutDatum hN.seven hN.sum hq, ?_⟩
    have eq := hPrefixMeet (hN.le.2.1.trans (le_mul_of_one_le_left (by positivity) hρ)) hq.isNormalPoint₂.2.2
    have hu := upperFamily_isNormalPoint_and_le hPrefixOrder hpar L i (j + 1)
    have h := hPrefixOrder hm (meet_le (hq.isNormalPoint₂.2.2.eqv.smul ρ) l)
    refine ⟨isNormalPoint_congr eq h.1, le_congr eq ?_⟩
    have := h.2.2 _ (isNormalPoint_smul₃ hu.1 l) hle
    rwa [pre_smul] at this

end AbcNumberFields.E.LiftsP
