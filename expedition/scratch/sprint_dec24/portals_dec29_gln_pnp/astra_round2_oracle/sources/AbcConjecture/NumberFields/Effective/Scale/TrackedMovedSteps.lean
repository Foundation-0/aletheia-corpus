import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

variable {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem Anchor.Vals.represents_frame_smul_of_eq_off (hR : EffectiveStandardRepLawsHold) {a : Anchor K dep τ} (hK : K.Nums) (V : a.Vals)
    {g : GG} {z : ι → ℤ} {s t : Blk dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : Off (mvF g a.F) (G.fr dep z a.F) K.π) :
    K.IsEffectiveStandardRep (G.fr dep z a.F) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.er 52) 90 1 := by
  have L := hR K hK (BlockVariableName dep)
  have h₁ := L.mv a.F _ _ _ _ _ g a.conf.1 (V.rep s t hst).2.1
  have h₂ := L.off _ _ _ _ _ 99 _ hoff h₁
  have h₃ := L.mono _ _ _ _ _ _ 90 _ 1 h₂ (hK.er_anti_of_le (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₃

theorem Anchor.Vals.tracks_step_of_stdRep (hS : TrackStep) {a : Anchor K dep τ} (hK : K.Nums)
    (hSh : Shape K dep τ) (V : a.Vals) {g : GG} {z : ι → ℤ} {s t : Blk dep → ℝ≥0} (l : ℤ)
    (hw : AdmissibleWeights s t)
    (h : K.IsEffectiveStandardRep (G.fr dep z a.F) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.er 52) 90 1) :
    a.WordReducesWithinAuxPrime (mvS A g ((V.x s t).step l)) (a.stp z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK hSh 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁

theorem trackValOf : TrackValOf := by
  intro _ hR hF hS hO A d n ι _ _ K dep τ a hK hSh V
  have moved : ∀ (g : GG) z s t (l : ℤ), AdmissibleWeights s t → Off (mvF g a.F) (G.fr dep z a.F) K.π →
      a.WordReducesWithinAuxPrime (mvS A g ((V.x s t).step l)) (a.stp z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.WordReducesWithinAuxPrime (mvS A g ((V.x s t).step l)) (a.stp 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := V.represents_frame_smul_of_eq_off hR hK hw.1 hoff
    refine ⟨V.tracks_step_of_stdRep hS hK hSh l hw hrp, fun hle => V.tracks_step_of_stdRep hS hK hSh l hw ?_⟩
    have h₀ := (hF K a.F z s t _ _ _ _ _ fun β => Or.inl (hle β)).1 hrp
    exact (hF K a.F 0 s t _ _ _ _ _ fun β => Or.inr rfl).2 h₀
  refine ⟨moved, fun x hx => ⟨(moved (a.mv x.y) x.y x.s x.t _ hx.2 (a.mv_off x.y hx.1)).1, ?_⟩⟩
  have hrp := V.represents_frame_smul_of_eq_off hR hK hx.2.1 (a.mv_off x.y hx.1)
  have hwin := V.win x.s x.t x.β
  have hb : |((V.lev x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.sig| ≤ 2 * K.er 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [hwin.1, hwin.2]
  have h₁ := hS a hK hSh 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2 hrp hb
  have e : 2 * (2 * K.er 4) / K.lam = 4 / (K.Q : ℝ) ^ 4 := by
    rw [Ctx.Nums.er_eq_lam_div_pow]
    field_simp [hK.lam_pos.ne', (hK.pow_pos' 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.pow_pos' 4) (hK.pow_le_pow (by norm_num))
  have hle : 1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.er 4) / K.lam ≤ 5 / (K.Q : ℝ) ^ 4 := by
    rw [e]
    have : 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 := by ring
    linarith
  exact (hO a hK hSh _ (V.val x) _ (V.fine x) _ _ _ _ h₁).1 hle le_rfl

end AbcNumberFields.E.Scale
