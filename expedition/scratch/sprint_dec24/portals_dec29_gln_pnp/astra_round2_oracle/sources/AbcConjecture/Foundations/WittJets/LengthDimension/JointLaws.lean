module

public import AbcConjecture.Foundations.WittJets.LengthDimension.Cells
import AbcConjecture.Foundations.WittJets.LengthDimension.JointLaw.NormalLaws
import AbcConjecture.Foundations.WittJets.LengthDimension.JointLaw.Modularity
import AbcConjecture.Foundations.WittJets.LengthDimension.JointLaw.FramePoints
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.LengthPreservingMaps
import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary
open FiniteLengthSystem PP
open HCone AbcFoundations.JetTheory
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ} {ζ : Heights.Comb W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → NameSampleSpace → ZMod (p ^ n)}

private theorem keepsSub_of_keeps_cells {Ω L : Type} [MeasurableSpace Ω] [RkLat L] (C : CellAlg Ω L) {x x' : Fil L}
    (o : Fil.Opp x x') (h : ∀ F, MeasurableSet F → Fil.KeepsSub x x' (C.cell F)) (c : ℝ) : C.KeepsSub (x.step c) := by
  refine (C.keepsSub_iff _).2 fun f => ((C.opp_lev f).keeps_iff x).2 ?_ c
  have keeps : ∀ g, ip x (C.lev g) + ip x' (C.lev g) = 0 := fun g => by
    rw [coneInner_comm x, coneInner_comm x']
    exact (o.keeps_iff _).1 fun a => h _ ((Lp.aestronglyMeasurable g).measurable_mk measurableSet_Ici)
  linarith [keeps f, keeps (-f), (C.opp_lev f).ip_add_ip_nonpos x, (C.opp_lev f).ip_add_ip_nonpos x']

namespace Dat
open JointLaw
variable (d : Dat ζ κ j E)

private theorem homF_zeta_ln_zero (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    homFiltration (d.b.lg β) ((d.b.X β).ζ (ln (eA 0) i)) = ζ E (zw n (β, false) i) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [line_zero₂, (d.b.X β).laws.bot, zw_zero_eq_zero, zeta_zero h d.unif, homFiltration, FiniteLengthSystem.mapFiltration_zero₂]
  · have lt : i < n := (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)
    simpa [zeta_frameWeight_succ h d.unif _ ⟨i, lt⟩, red] using d.b.lineZ β 0 ⟨i, lt⟩ (Nat.le_of_succ_le_succ hi)

private theorem homF_zeta_ln_one (β : σ) {i : ℕ} (hi : i ≤ j β) :
    homFiltration (d.b.lg β) ((d.b.X β).ζ (ln (eA 1) (i + 1))) = ζ E (zw n (β, true) (i + 1)) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  exact (d.b.lineX β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans (zeta_frameWeight_succ h d.unif (β, true) ⟨i, _⟩).symm

private theorem line_up_eq_homFiltration (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.lw β z).up = homFiltration (d.b.lg β) ((d.b.X β).ζ (ln (eA 0 + z • eA 1) (j β + 1))) :=
  congrArg (homFiltration (d.b.lg β)) ((d.b.X β).plane_up z)

private theorem lw_zero_up_eq_span (β : σ) : (d.lw β 0).up = homFiltration (d.b.lg β) ((d.b.X β).ζ (ln (eA 0) (j β + 1))) := by
  rw [line_up_eq_homFiltration, _root_.zero_smul, add_zero]

private def lv : σ × Bool → Lvl W.M
  | (β, false) => d.lw β 0
  | (β, true) => d.lx β

private theorem lv_up_eq_zeta : ∀ q, (d.lv q).up = ζ E (zw n q (j q.1 + 1))
  | (β, false) => (d.lw_zero_up_eq_span β).trans (d.homF_zeta_ln_zero β le_rfl)
  | (β, true) => d.homF_zeta_ln_one β le_rfl

private def LevelCellAlgebra : CellAlg (σ × Bool → ℝ) (W.M.Sub Unit) := d.C.comap (flat σ) (flat σ).measurable

private theorem exists_coord : ∃ f : σ × Bool → Lp ℝ 2 d.LevelCellAlgebra.ν,
    (∀ q, f q =ᵐ[d.LevelCellAlgebra.ν] fun x => x q) ∧ ∀ q, d.LevelCellAlgebra.lev (f q) = ζ E (zw n q (j q.1 + 1)) := by
  have cells : ∀ q a, d.LevelCellAlgebra.cell {x | a ≤ x q} = (d.lv q).up.step a ∧ d.LevelCellAlgebra.cell {x | a ≤ -x q} = (d.lv q).dn.step a := by
    rintro ⟨β, _ | _⟩ a
    · exact ⟨d.isCells.z_up β a, d.isCells.z_dn β a⟩
    · exact ⟨d.isCells.x_up β a, d.isCells.x_dn β a⟩
  choose f hf lev _ using Fil.exists_coord d.LevelCellAlgebra cells
  exact ⟨f, hf, fun q => (lev q).trans (d.lv_up_eq_zeta q)⟩

include d in
private theorem normal_box (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    Normal (b • ζ E w ⊞₂ finsetBoxSum Finset.univ fun q => a q • ζ E (zw n q (j q.1 + 1))) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  simp only [← h.smul E _ _ d.unif, ← zeta_sum h d.unif, ← h.add E _ _ d.unif]
  exact d.ex.normal E _ d.unif

include d in
private theorem inner_levels_eq_gram (q q' : σ × Bool) : ip (ζ E (zw n q (j q.1 + 1))) (ζ E (zw n q' (j q'.1 + 1))) =
    if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [inner_zeta_framePoints_eq_min_mul h d.unif _ _ (d.lt _) (d.lt _)]
  split_ifs with e
  · simp [e]
  · rfl

private theorem law_Cf_eq_pi_gaussianReal : d.LevelCellAlgebra.ν = Measure.pi fun q => gaussianReal 0 ((j q.1 + 1) * κ).toNNReal := by
  obtain ⟨f, hf, lev⟩ := d.exists_coord
  rw [cells_normal d.LevelCellAlgebra hf lev (fun a => by simpa using d.normal_box 0 a 0) fun q q' ne => by simp [d.inner_levels_eq_gram, ne]]
  simp only [← coneInner_self, d.inner_levels_eq_gram, ite_true]

theorem law : d.C.ν = gl j κ := (flat σ).map_measurableEquiv_injective (d.law_Cf_eq_pi_gaussianReal.trans (map_flat_gl j κ).symm)

private theorem conePoint_single_pow_eq_up (β : σ) : conePoint₂ ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0 = (d.lw β (p ^ j β)).up := by
  rw [d.conePoint_single_zero, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast]

theorem keeps_cell_vv_preimage (β : σ) (c : ℝ) (F : Set (σ → ℝ)) (hF : MeasurableSet F) :
    (conePoint₂ ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c =
      (conePoint₂ ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (vv ⁻¹' F) ⊔
        (conePoint₂ ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (vv ⁻¹' F)ᶜ := by
  rw [d.conePoint_single_pow_eq_up]
  exact keepsSub_of_keeps_cells (d.C.comap vv measurable_levelCoord) (d.lw β _).opp (fun _ => d.keeps_v β _) c F hF
def Θ (β : σ) : W.M.F := homFiltration (d.b.lg β) ((d.b.X β).ζ (ln (eA 0) (j β)) ⊞₂ (d.b.X β).ζ (ln (eA 1) 1))
private theorem Θ_eq (β : σ) : d.Θ β = homFiltration (d.b.lg β) ((d.b.X β).ζ (thM p (j β))) :=
  congrArg (homFiltration (d.b.lg β)) (zeta_ln_add_eq_zeta_thM (d.b.X β).laws.toExactModuleModularLaw)
theorem ml (β : σ) : (d.lw β 0).up ⊞₂ (d.lw β (p ^ j β)).up = d.Θ β ⊞₂ (d.lw β 0).up := by
  rw [lw_zero_up_eq_span, line_up_eq_homFiltration, Θ_eq, ← FiniteLengthSystem.mapFiltration_box, ← FiniteLengthSystem.mapFiltration_box, zeta_modularity_thM (d.b.X β).laws.toExactModuleModularLaw]

private theorem keeps_Θ_line (β β' : σ) {l : ℕ} (hl : l = 0 ∨ l = 1) :
    Fil.Keeps (homFiltration (d.b.lg β') ((d.b.X β').ζ (ln (eA l) (j β' + 1)))) (homFiltration (d.b.lg β') ((d.b.X β').ζ (hyp 1 l)))
      (d.Θ β) := by
  have opp : Fil.Opp ((d.b.X β').ζ (ln (eA l) (j β' + 1))) ((d.b.X β').ζ (hyp 1 l)) :=
    (d.b.X β').laws.toExactModuleModularLaw.opp (.inl (fg_line _ _)) (.inr (cof_hyp 1 l)) (line_top (eA l : AA p (j β')) ▸ isCompl_hyp 1 l)
  rw [Θ_eq]
  rcases eq_or_ne β β' with rfl | ne
  · exact mapFiltration_keeps _ _ opp (keeps_thM (d.b.X β).laws.toExactModuleModularLaw hl)
  · rw [(opp_mapFiltration _ _ opp).keeps_iff, d.b.orth _ _ _ _ ne (.inl fg_thM) (.inl (fg_line _ _)),
      d.b.orth _ _ _ _ ne (.inl fg_thM) (.inr (cof_hyp 1 l)), add_zero]

theorem keeps_Θ (β : σ) (a : ℝ) : d.C.KeepsSub ((d.Θ β).step a) :=
  d.isCells.keeps _ fun β' => ⟨by
    rw [Lvl.KeepsSub, lw_zero_up_eq_span]
    exact d.keeps_Θ_line β β' (.inl rfl) a, d.keeps_Θ_line β β' (.inr rfl) a⟩

private def wΘ (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  zw n (β, false) (j β) + zw n (β, true) 1 + zw n (β, false) (j β + 1)

private theorem box_eq (β : σ) : d.Θ β ⊞₂ (d.lw β 0).up = ζ E (wΘ n j β) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [Θ, homFiltration, FiniteLengthSystem.mapFiltration_box, wΘ, h.add E _ _ d.unif, h.add E _ _ d.unif, ← d.homF_zeta_ln_zero β (j β).le_succ,
    ← d.homF_zeta_ln_one β (Nat.zero_le _), ← d.homF_zeta_ln_zero β le_rfl, lw_zero_up_eq_span]

private theorem keeps_box (β : σ) (a : ℝ) : d.LevelCellAlgebra.KeepsSub ((ζ E (wΘ n j β)).step a) := fun F hF => by
  obtain ⟨f, -, lev⟩ := d.exists_coord
  rw [← d.box_eq, show (d.lw β 0).up = _ from d.lv_up_eq_zeta (β, false), ← lev]
  exact (d.LevelCellAlgebra.box_lev_lev (fun b G hG => d.keeps_Θ β b _ ((flat σ).measurable hG)) _ 0).2 a F hF

private def rΘ (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem sum_rΘ (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, rΘ j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp only [rΘ, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

include d in
private theorem inner_framePoint_wTheta (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) : ip (ζ E (zw n q i)) (ζ E (wΘ n j β)) =
    (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) + (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
      if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [wΘ, inner_zeta_add_right h d.unif, inner_zeta_add_right h d.unif, inner_zeta_framePoints_eq_min_mul h d.unif _ _ hi (d.lt β).le,
    inner_zeta_framePoints_eq_min_mul h d.unif _ _ hi ((Nat.zero_le _).trans_lt (d.lt β)), inner_zeta_framePoints_eq_min_mul h d.unif _ _ hi (d.lt β)]

include d in
private theorem inner_level_wTheta (β : σ) (q : σ × Bool) :
    ip (ζ E (zw n q (j q.1 + 1))) (ζ E (wΘ n j β)) = rΘ j β q * ((j q.1 + 1) * κ) := by
  rw [d.inner_framePoint_wTheta β q (d.lt _), rΘ, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases h₁ : q = (β, false)
  · simp [h₁]
    field_simp
    ring
  · by_cases h₂ : q = (β, true)
    · simp [h₂]
      field_simp
    · simp [h₁, h₂]

include d in
private theorem nrm_wΘ (β : σ) : nrm (ζ E (wΘ n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [← coneInner_self]
  nth_rw 2 [wΘ]
  rw [inner_zeta_add_right h d.unif, inner_zeta_add_right h d.unif]
  simp only [coneInner_comm (ζ E (wΘ n j β))]
  rw [d.inner_framePoint_wTheta β _ (d.lt β).le, d.inner_framePoint_wTheta β _ ((Nat.zero_le _).trans_lt (d.lt β)), d.inner_framePoint_wTheta β _ (d.lt β)]
  simp
  ring

private theorem sum_rΘ_sq (β : σ) :
    ∑ q, rΘ j β q ^ 2 * ((j q.1 + 1) * κ) = (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  simp only [pow_two, mul_assoc, sum_rΘ]
  simp [rΘ]
  field_simp
  ring

theorem meet (β : σ) (A : Set (Lv σ)) (a a' s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') :
    lg (d.C.cell A ⊓ (conePoint₂ ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step a') ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  obtain ⟨f, hf, lev⟩ := d.exists_coord
  obtain ⟨μ, _, fst, rect, law⟩ := joint_normal d.LevelCellAlgebra hf lev (d.keeps_box β) (d.normal_box _)
  have pos := d.ex.pos
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have hA' := (flat σ).symm.measurable hA
  have frac : 0 ≤ (j β : ℝ) / (j β + 1) ∧ (j β : ℝ) / (j β + 1) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have inside : d.C.cell A ⊓ (d.lw β (p ^ j β)).up.step a' ≤ d.C.cell A ⊓ (ζ E (wΘ n j β)).step (a + a') := by
    have low : d.C.cell A ≤ (d.lw β 0).up.step a := by
      rw [← d.isCells.z_up]
      exact d.C.cell_mono hA (measurableSet_le measurable_const (by fun_prop)) (.of_forall fun ω hω => (h ω hω).1)
    rw [← d.box_eq, ← d.ml]
    exact le_inf inf_le_left ((inf_le_inf_right _ low).trans (Fil.inf_le_box_step _ _ a a'))
  have tail := measure_rect_le μ (v := fun q => (j q.1 + 1) * κ) (r := rΘ j β) (N := (4 * j β + 2) * κ) (w := 2 * κ)
    (fun q => by positivity) (by rw [sum_rΘ_sq]; nlinarith [frac.1]) (by positivity)
    (by rw [sum_rΘ_sq]; nlinarith [frac.2])
    (fun c b => by simpa only [d.inner_levels_eq_gram, d.inner_level_wTheta, d.nrm_wΘ, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← pow_two] using law c b)
    hA' hs (a := a + a') fun x hx => by rw [sum_rΘ]; exact (h _ hx).2
  rw [rect _ _ hA', fst, show d.LevelCellAlgebra.ν = d.C.ν.map (flat σ) from rfl, map_measureReal_apply (flat σ).measurable hA',
    show d.LevelCellAlgebra.cell _ = d.C.cell (flat σ ⁻¹' _) from rfl, back, show 2 * (2 * κ) = 4 * κ by ring] at tail
  rw [d.conePoint_single_pow_eq_up]
  exact (ValLat.val_mono inside).trans tail
def geo : Geo p W.M j κ where
  C := d.C
  law := d.law
  Y z s t := (conePoint₂ ζ j E z s t).step
  Y_zero := d.y_zero
  fix z _ _ c h := congrArg (fun x : W.M.F => x.step c) (d.fix z h)
  move := d.move
  keepV := d.keeps_cell_vv_preimage
  meet := d.meet
end Dat

end AbcFoundations.WittJets.AutomorphicFormDictionary
