import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app AdmissibleWeights)
open AbcNumberFields.G (Blk BlockVariableName)

variable {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem frW_of_off (hR : StandardRepLawsHold) (hF : RowFacts) {a : Anchor K dep τ} (hK : K.Nums)
    (V : a.Vals) {g : GG} {z : ι → K.C → ℤ} {s t : Blk dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : Off (mvF g a.F) (app (frV K dep z) a.F) K.π) :
    K.IsStandardRep a.F (frW K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.er 52)
      90 1 := by
  obtain ⟨h₀, -, -, hpull, -⟩ := (hF K).2 dep z 0
  rw [h₀, zero_add] at hpull
  have hoff' : Off (mvF g a.F) (app (frV K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have h₁ := (hR K hK a.F (K.rows (BlockVariableName dep))).carry a.F (frV K dep z) (frW K dep z) g
    (G.wt dep s t) (V.x s t) (K.er 60) 99 1 1 a.conf.1 hoff' hpull (V.rep s t hst).2.1
  have h₂ := (hR K hK a.F (frW K dep z)).mono _ _ _ _ _ 90 _ 1 h₁
    (hK.geomScale_antitone (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₂

private theorem track_step_of_representative (hS : TrackStep) {a : Anchor K dep τ} (hK : K.Nums)
    (hSh : Shape K dep τ) (V : a.Vals) {g : GG} {z : ι → K.C → ℤ} {s t : Blk dep → ℝ≥0} (l : ℤ)
    (hw : AdmissibleWeights s t)
    (h : K.IsStandardRep a.F (frW K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t)
      ((1 : ℕ) * K.er 52) 90 1) :
    a.WordReducesWithin (A.mvS g ((V.x s t).step l)) (stp K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK hSh 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁

theorem trackValOf : TrackValOf := by
  intro hR hF hP hS hO A n ι _ _ K dep τ a hK hSh V
  have moved : ∀ (g : GG) z s t (l : ℤ), AdmissibleWeights s t →
      Off (mvF g a.F) (app (frV K dep z) a.F) K.π →
      a.WordReducesWithin (A.mvS g ((V.x s t).step l)) (stp K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.WordReducesWithin (A.mvS g ((V.x s t).step l)) (stp K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := frW_of_off hR hF hK V hw.1 hoff
    refine ⟨track_step_of_representative hS hK hSh V l hw hrp, fun hle => track_step_of_representative hS hK hSh V l hw ?_⟩
    exact hP K hK a.F z 0 s t _ _ _ _ _ (fun β => Or.inl (hle β)) hrp
  have hadm : ∀ x, a.IsAdmissibleAtom x → IsAdmissibleNumerator K a.q a.Mx 2 x.y := fun x hx l I =>
    (hx.1 l I).trans (by gcongr; norm_num)
  refine ⟨moved, fun x hx => ⟨(moved (a.mv x.y) x.y x.s x.t _ hx.2 (a.mv_off x.y (hadm x hx))).1,
    ?_⟩⟩
  have hrp := frW_of_off hR hF hK V hx.2.1 (a.mv_off x.y (hadm x hx))
  have hwin := V.win x.s x.t x.β
  have hb : |((V.lev x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.sig| ≤ 2 * K.er 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [hwin.1, hwin.2]
  have h₁ := hS a hK hSh 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2 hrp hb
  have e : 2 * (2 * K.er 4) / K.lam = 4 / (K.Q : ℝ) ^ 4 := by
    rw [Ctx.Nums.geomScale_eq_div_pow]
    field_simp [hK.lam_pos.ne', (hK.pow_pos' 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.pow_pos' 4) (hK.pow_le_pow (by norm_num))
  have hle : 1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.er 4) / K.lam ≤ 5 / (K.Q : ℝ) ^ 4 := by
    rw [e]
    have : 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 := by ring
    linarith
  exact (hO a hK hSh _ (V.val x) _ (V.fine x) _ _ _ _ h₁).1 hle le_rfl

end AbcNumberFields.DegreeFree.Layer.Bounded
