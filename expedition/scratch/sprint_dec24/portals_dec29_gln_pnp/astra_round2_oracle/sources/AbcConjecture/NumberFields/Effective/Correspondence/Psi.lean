import AbcConjecture.NumberFields.Effective.Correspondence.Statement
import AbcConjecture.Foundations.WittJets.LengthDimension.GeneratorCell.BoxLengths
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthBasic
import AbcConjecture.Foundations.WittJets.LengthDimension.TriangularImage.Triangularity

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.EffectiveCorrespondence
open AbcFoundations AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary
open FiniteLengthSystem PP

namespace GenCell
open AbcFoundations.WittJets.AutomorphicFormDictionary.GeneratorCell
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable (S : BlockActionData dep)

theorem gc_cell_le_of_mem {t t' : WittPolynomials.Var dep → ℕ} (ht : t ∈ cells (mesh S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ cells (mesh S) (3 * S.P.Δ) S.P.Δ) : lg (S.cell t) - lg (S.cell t ⊓ S.ker) ≤ lg (S.cell t') := by
  rw [mem_cells (one_le_mesh S)] at ht ht'
  have pos : ∀ β, 0 < mesh S β := fun β => one_pos.trans_le (one_le_mesh S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.cell_le t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.DegreeCeiling * mesh S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, Δ_le_N S, S.Δ_ge, show S.P.N ≤ S.DegreeCeiling from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.DegreeCeiling := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift

theorem gc_sum_mass (a : ℝ) :
    ∑ t ∈ cells (mesh S) a S.P.Δ, lg (S.cell t) = lg (S.m.a.G.sub (boxSet S a)) := by
  simpa only [top_inf_eq] using (length_inf_boxSet_eq_sum_cells (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

theorem gc_sum_ker : ∑ t ∈ cells (mesh S) (2 * S.P.Δ) S.P.Δ, lg (S.cell t ⊓ S.ker) ≤
    5 * Fintype.card (WittPolynomials.Var dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.Var dep)) := by
  simp only [inf_comm _ S.ker]
  rw [← length_inf_boxSet_eq_sum_cells S.graded_ker]
  refine le_trans (length_mono₂ (inf_le_inf_left _ (S.m.a.G.sub_mono ?_))) S.kernel
  intro d hd _ β
  linarith [(degree_bounds_of_mem_boxSet hd β).2, Δ_le_N S, S.Δ_ge, show S.P.N ≤ S.DegreeCeiling from Nat.le_ceil _]

theorem gc_card_le {a : ℝ} (ha : 0 ≤ a) : (cells (mesh S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (WittPolynomials.Var dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WittPolynomials.Var dep) * S.BlockPowerProduct := by
  refine (card_cells_le (one_le_mesh S) ha (by linarith [S.Δ_ge])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (add_pow_le (by linarith [S.Δ_ge]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.big]) (by linarith [card_mul_le S, card_mul_nonneg S, S.ok.ε_pos])) S.blockPowerProduct_pos.le

theorem gc_le_card {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (WittPolynomials.Var dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WittPolynomials.Var dep) * S.BlockPowerProduct ≤
      (cells (mesh S) a S.P.Δ).card := by
  refine le_trans ?_ (le_card_cells (one_le_mesh S) ha (by linarith [S.Δ_ge]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (le_sub_pow _ (by linarith [S.Δ_ge]) (by linarith [ε_le S])
    (by linarith [S.ok.big])) S.blockPowerProduct_pos.le

theorem gc_exists_cell {η : ℝ} (hη : η = (13 * Fintype.card (WittPolynomials.Var dep) + 1) * S.P.ε) :
    ∃ t ∈ cells (mesh S) (2 * S.P.Δ) S.P.Δ, |lg (S.cell t) - S.P.r / S.BlockPowerProduct| ≤ 5 * η * (S.P.r / S.BlockPowerProduct) ∧
      lg (S.cell t ⊓ S.ker) ≤ 5 * η * (S.P.r / S.BlockPowerProduct) := by
  have hΔ := S.Δ_ge
  have hN := Δ_le_N S
  have hb := card_mul_le S
  have hb₀ := card_mul_nonneg S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (WittPolynomials.Var dep) * S.BlockPowerProduct := mul_pos (pow_pos (by linarith) _) S.blockPowerProduct_pos
  have total : S.P.Δ ^ Fintype.card (WittPolynomials.Var dep) * S.BlockPowerProduct * (S.P.r / S.BlockPowerProduct) =
      S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.Var dep) := by field_simp [S.blockPowerProduct_pos.ne']
  have up : 1 + 2 * Fintype.card (WittPolynomials.Var dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (WittPolynomials.Var dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (WittPolynomials.Var dep) * S.BlockPowerProduct) ≤ (cells (mesh S) a S.P.Δ).card :=
    fun a ha => by linarith [gc_le_card S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine exists_good (T₂ := cells (mesh S) (3 * S.P.Δ) S.P.Δ) (m := fun t => lg (S.cell t))
    (k := fun t => lg (S.cell t ⊓ S.ker)) hV (div_pos S.ok.r_pos S.blockPowerProduct_pos) (by linarith) (by linarith) hε
    (by linarith) (fun _ => length_nonneg₃ _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => gc_cell_le_of_mem S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [gc_card_le S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, gc_sum_mass, hη]
    exact le_length_box le_rfl (by linarith)
  · rw [total, gc_sum_mass, hη]
    exact length_boxSet_le (by linarith) (by linarith)
  · rw [total]
    refine (gc_sum_ker S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end GenCell

theorem genE : GenE := by
  intro ι _ _ dep S _
  show ∃ t, S.Gen t (5 * (13 * (Fintype.card (WittPolynomials.Var dep) : ℝ) + 1))
  obtain ⟨t, ht, mass, ker⟩ := GenCell.gc_exists_cell S rfl
  rw [GeneratorCell.mem_cells (GeneratorCell.one_le_mesh S)] at ht
  have back : S.BlockPowerProduct * (S.P.r / S.BlockPowerProduct) = S.P.r := mul_div_cancel₀ _ S.blockPowerProduct_pos.ne'
  have bound : S.BlockPowerProduct * (5 * ((13 * Fintype.card (WittPolynomials.Var dep) + 1) * S.P.ε) * (S.P.r / S.BlockPowerProduct)) =
      5 * (13 * Fintype.card (WittPolynomials.Var dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.blockPowerProduct_pos, back]
    exact mul_le_mul_of_nonneg_left mass S.blockPowerProduct_pos.le
  · exact (mul_le_mul_of_nonneg_left ker S.blockPowerProduct_pos.le).trans_eq bound

section Psi
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem gen_nonneg {S : BlockActionData dep} {t : WittPolynomials.Var dep → ℕ} {C₀ : ℝ} (h : S.Gen t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos

theorem length_lift_bounds (S : BlockActionData dep) {Z : S.Ω.Sub Unit} (h : S.X.O S.P ≤ Z) :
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

theorem psi_l0_sub (S : BlockActionData dep) : S.X.l0 S.P = lg (S.X.M S.P) - lg (S.X.O S.P) := by
  rw [Geo.l0, ValLat.rel, inf_eq_right.2 S.O_le_M]
  rfl
end Psi

theorem totalE : TotalE := by
  intro count0 ι _ _ dep C₀ S _ t ht
  have count := count0 dep
  have hC : 0 ≤ cA (Fintype.card (WittPolynomials.Var dep)) := by unfold cA cV; positivity
  show |Fintype.card (BoundedDegreeExponent S.p dep S.P.N) * lg (S.cell t) - S.X.l0 S.P| ≤
    2 * (cA (Fintype.card (WittPolynomials.Var dep)) + (1 + cA (Fintype.card (WittPolynomials.Var dep))) * |C₀| +
      10 * Fintype.card (WittPolynomials.Var dep)) * S.P.ε * S.X.l0 S.P
  generalize cA (Fintype.card (WittPolynomials.Var dep)) = C at hC count ⊢
  obtain ⟨low, up⟩ := count S
  have hC₀ := gen_nonneg ht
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

theorem cokerE : CokerE := by
  intro count0 ι _ _ dep C₀ S _ t ht
  have count := count0 dep
  have hC : 0 ≤ cLo (Fintype.card (WittPolynomials.Var dep)) := by unfold cLo cV; positivity
  show lg (⊤ : S.m.N.Sub Unit) - lg (((S.cell t).pow _).mapMat S.Ψ ⊔ S.m.lift (S.X.O S.P) : S.m.N.Sub Unit) ≤
    (2 * (cLo (Fintype.card (WittPolynomials.Var dep)) + 2 * |C₀| + 10 * Fintype.card (WittPolynomials.Var dep)) + 2) *
      S.P.ε * S.X.l0 S.P
  generalize cLo (Fintype.card (WittPolynomials.Var dep)) = C at hC count ⊢
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := gen_nonneg ht
  have image := TriangularImage.count_le_image S t ht.high
  have top := (length_lift_bounds S (le_top (a := S.X.O S.P))).2
  have bottom := (length_lift_bounds S le_rfl).1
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
  linarith [psi_l0_sub S]

theorem circleLengthImplication_holds : CircleLengthImplication := by
  intro tot cok ι _ _ dep C₀ S hS t ht Z hO hM
  have hC₂ : 0 ≤ cokernelConst (nb dep) C₀ := by unfold cokernelConst cLo cV; positivity
  show |lg (S.circ t Z) - (lg Z - lg (S.X.O S.P))| ≤ (cTot (nb dep) C₀ + cokernelConst (nb dep) C₀ + 2) * S.P.ε * S.X.l0 S.P
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot dep C₀ S hS t ht)
  have gap := cok dep C₀ S hS t ht
  have exch := TriangularImage.length_mapMat_exchange S.Ψ ((S.cell t).pow _) (S.m.lift Z)
  have below := length_strictMono.monotone (sup_le_sup_left (S.m.mono hO) (((S.cell t).pow _).mapMat S.Ψ))
  have above := length_strictMono.monotone (le_top (a := ((S.cell t).pow _).mapMat S.Ψ ⊔ S.m.lift Z))
  obtain ⟨u₁, u₂⟩ := length_lift_bounds S (le_top (a := S.X.O S.P))
  obtain ⟨z₁, z₂⟩ := length_lift_bounds S hO
  rw [S.m.lift_top, top_inf_eq] at u₁ u₂
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [length_pow₃] at exch
  have pos : 0 ≤ cokernelConst (nb dep) C₀ * S.P.ε * S.X.l0 S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.l0_pos.le
  rw [BlockActionData.circ, abs_le]
  constructor <;> linarith [psi_l0_sub S]

end AbcNumberFields.E.EffectiveCorrespondence
