module

public import AbcConjecture.Foundations.WittJets.LengthDimension.CellOperators
import AbcConjecture.Foundations.WittJets.LengthDimension.TriangularImage.Triangularity

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary
open FiniteLengthSystem PP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace BlockActionData
variable (S : BlockActionData dep) (t : WittPolynomials.Var dep → ℕ)
theorem circ_inf (Z : S.Ω.Sub Unit) {Z' : S.Ω.Sub Unit} (h : S.X.O S.P ≤ Z') :
    S.circ t (Z ⊓ Z') = S.circ t Z ⊓ S.circ t Z' := by
  rw [circ, S.m.lift_inf Z Z' (S.K0_le_O.trans h), (TriangularImage.gc_mapMat S.Ψ).u_inf, inf_inf_distrib_left]
  rfl
theorem card_boundedDegreeExponent : (Fintype.card (BoundedDegreeExponent S.p dep S.P.N) : ℝ) =
    (pts (fun β : WittPolynomials.Var dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun _ => TriangularImage.mem_pts.symm))

private theorem Gen.nonneg {S : BlockActionData dep} {t : WittPolynomials.Var dep → ℕ} {C₀ : ℝ} (h : S.Gen t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos

private theorem length_lift_bounds₂ {Z : S.Ω.Sub Unit} (h : S.X.O S.P ≤ Z) :
    lg (Z ⊓ S.X.M S.P) - lg (S.X.K0 S.P) ≤ lg (S.m.lift Z) ∧
      lg (S.m.lift Z) ≤ lg (Z ⊓ S.X.M S.P) - lg (S.X.K0 S.P) + 2 * S.P.ε * S.X.l0 S.P := by
  have lower := S.m.lengthSubLeLengthLift Z
  have upper := S.m.lengthLiftLeSubAdd Z
  rw [inf_eq_right.2 (S.K0_le_O.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.Var dep)) ≤ S.P.ε * (2 * S.X.l0 S.P) :=
    mul_le_mul (by nlinarith [TriangularImage.ε_le_one S]) S.rΔ_le
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.Δ_ge]) _)) hε.le
  exact ⟨lower, by linarith⟩

private theorem l0_sub : S.X.l0 S.P = lg (S.X.M S.P) - lg (S.X.O S.P) := by
  rw [Geo.l0, ValLat.rel, inf_eq_right.2 S.O_le_M]
  rfl
end BlockActionData

theorem total (dep : ι → ℕ) (C₀ : ℝ) : HoldsUniformly dep fun S C => ∀ t, S.Gen t C₀ →
    |Fintype.card (BoundedDegreeExponent S.p dep S.P.N) * lg (S.cell t) - S.X.l0 S.P| ≤ C * S.P.ε * S.X.l0 S.P := by
  obtain ⟨C, hC, count⟩ := TriangularImage.count_all dep
  refine ⟨2 * (C + (1 + C) * |C₀| + 10 * Fintype.card (WittPolynomials.Var dep)), 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨low, up⟩ := count S
  have hC₀ := ht.nonneg
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.l0_near
  have rV := TriangularImage.mul_volume_simplex_le S
  have hε := S.ok.ε_pos
  have hε₁ := TriangularImage.ε_le_one S
  have hr := S.ok.r_pos
  have hm : 0 ≤ lg (S.cell t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.card_boundedDegreeExponent]
  set V := volume.real (Spx (WittPolynomials.Var dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have hE0 : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.BlockPowerProduct * lg (S.cell t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.BlockPowerProduct * lg (S.cell t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.BlockPowerProduct * lg (S.cell t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (WittPolynomials.Var dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (WittPolynomials.Var dep)) * (S.P.ε * (2 * S.X.l0 S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rV hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have low' := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith

private theorem coker (dep : ι → ℕ) (C₀ : ℝ) : HoldsUniformly dep fun S C => ∀ t, S.Gen t C₀ →
    lg (⊤ : S.m.N.Sub Unit) - lg (((S.cell t).pow _).mapMat S.Ψ ⊔ S.m.lift (S.X.O S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.l0 S.P := by
  obtain ⟨C, hC, count⟩ := TriangularImage.count_low dep
  refine ⟨2 * (C + 2 * |C₀| + 10 * Fintype.card (WittPolynomials.Var dep)) + 2, 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := ht.nonneg
  have image := TriangularImage.count_le_image S t ht.high
  have top := (S.length_lift_bounds₂ (le_top (a := S.X.O S.P))).2
  have bottom := (S.length_lift_bounds₂ le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.O_le_M] at bottom
  have l₂ := (abs_le.1 S.l0_near).2
  have rV := TriangularImage.mul_volume_simplex_le S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have hmk : 0 ≤ lg (S.cell t) - lg (S.cell t ⊓ S.ker) := sub_nonneg.2 (length_strictMono.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.BlockPowerProduct * (lg (S.cell t) - lg (S.cell t ⊓ S.ker)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (Spx (WittPolynomials.Var dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low hmk
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (WittPolynomials.Var dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (WittPolynomials.Var dep)) * (S.P.ε * (2 * S.X.l0 S.P)) := by gcongr
  linarith [S.l0_sub]

theorem abs_length_circ_sub_le (dep : ι → ℕ) (C₀ : ℝ) : HoldsUniformly dep fun S C => ∀ t, S.Gen t C₀ → ∀ Z, S.X.O S.P ≤ Z → Z ≤ S.X.M S.P →
    |lg (S.circ t Z) - (lg Z - lg (S.X.O S.P))| ≤ C * S.P.ε * S.X.l0 S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, tot⟩ := total dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, cok⟩ := coker dep C₀
  refine ⟨C₁ + C₂ + 2, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂, fun S hS t ht Z hO hM => ?_⟩
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot S (hS.trans (min_le_left ..)) t ht)
  have gap := cok S (hS.trans (min_le_right ..)) t ht
  have exch := TriangularImage.length_mapMat_exchange S.Ψ ((S.cell t).pow _) (S.m.lift Z)
  have below := length_strictMono.monotone (sup_le_sup_left (S.m.mono hO) (((S.cell t).pow _).mapMat S.Ψ))
  have above := length_strictMono.monotone (le_top (a := ((S.cell t).pow _).mapMat S.Ψ ⊔ S.m.lift Z))
  obtain ⟨u₁, u₂⟩ := S.length_lift_bounds₂ (le_top (a := S.X.O S.P))
  obtain ⟨z₁, z₂⟩ := S.length_lift_bounds₂ hO
  rw [S.m.lift_top, top_inf_eq] at u₁ u₂
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [length_pow₃] at exch
  have pos : 0 ≤ C₂ * S.P.ε * S.X.l0 S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.l0_pos.le
  rw [BlockActionData.circ, abs_le]
  constructor <;> linarith [S.l0_sub]

end AbcFoundations.WittJets.AutomorphicFormDictionary
