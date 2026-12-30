module

public import AbcConjecture.Foundations.WittJets.LengthDimension.Kernel
public import AbcConjecture.Foundations.WittJets.LengthDimension.GeneratorCell.CellCounts
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthBasic

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary.GeneratorCell
open FiniteLengthSystem PP

section Cube
variable {B : Type} [Fintype B]
def cube (B : Type) (x y : ℝ) : Set (B → ℝ) := Set.pi Set.univ fun _ => Set.Icc x y

omit [Fintype B] in
theorem mem_cube {x y : ℝ} {v : B → ℝ} : v ∈ cube B x y ↔ ∀ β, x ≤ v β ∧ v β ≤ y := by
  simp only [cube, Set.mem_univ_pi, Set.mem_Icc]

theorem measurableSet_cube (x y : ℝ) : MeasurableSet (cube B x y) := .univ_pi fun _ => measurableSet_Icc

theorem vol_cube {x y : ℝ} (h : x ≤ y) : volume.real (cube B x y) = (y - x) ^ Fintype.card B := by
  rw [cube, Set.pi_univ_Icc, measureReal_def, Real.volume_Icc_pi_toReal (fun _ => h), Finset.prod_const,
    Finset.card_univ]
end Cube

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : BlockActionData dep)

abbrev mesh (β : WittPolynomials.Var dep) : ℝ := (S.p : ℝ) ^ β.1.2

theorem one_le_mesh (β : WittPolynomials.Var dep) : 1 ≤ mesh S β :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)

theorem card_mul_le : 100 * Fintype.card (WittPolynomials.Var dep) * S.P.ε + 100 * S.P.ε ≤ 1 := by linarith [S.ok.ε_le]

theorem card_mul_nonneg : 0 ≤ Fintype.card (WittPolynomials.Var dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le

theorem ε_le : S.P.ε ≤ 1 / 100 := by linarith [card_mul_le S, card_mul_nonneg S]

theorem Δ_le_N : 100 * S.P.Δ ≤ S.P.N := by
  have := mul_le_mul_of_nonneg_right (ε_le S) S.N_pos.le
  linarith [S.ok.Δ_eq]

theorem degree_mem_mesh_cell {t d : WittPolynomials.Var dep → ℕ} (h : d ∈ S.cs t) (β : WittPolynomials.Var dep) :
    t β / mesh S β ≤ S.dr d β ∧ S.dr d β < t β / mesh S β + 1 := by
  obtain ⟨low, high⟩ := S.mem_cs.1 h β
  refine ⟨low, high.trans_le ?_⟩
  rw [add_div]
  exact add_le_add le_rfl ((div_le_one (one_pos.trans_le (one_le_mesh S β))).2 (one_le_mesh S β))

def boxSet (a : ℝ) : Set (WittPolynomials.Var dep → ℕ) := ⋃ t ∈ cells (mesh S) a S.P.Δ, S.cs t

variable {S} {a : ℝ}

theorem mem_boxSet {d : WittPolynomials.Var dep → ℕ} : d ∈ boxSet S a ↔ ∀ β, ∃ t : ℕ, d β / S.p ^ S.dd = t ∧
    a ≤ t / (S.p : ℝ) ^ β.1.2 ∧ t / (S.p : ℝ) ^ β.1.2 < a + S.P.Δ := by
  simp only [boxSet, Set.mem_iUnion, mem_cells (one_le_mesh S), exists_prop]
  exact ⟨fun ⟨t, ht, hd⟩ β => ⟨t β, hd β, ht β⟩, fun h => by
    choose t ht using h
    exact ⟨t, fun β => (ht β).2, fun β => (ht β).1⟩⟩

theorem degree_bounds_of_mem_boxSet {d : WittPolynomials.Var dep → ℕ} (h : d ∈ boxSet S a) (β : WittPolynomials.Var dep) :
    a ≤ S.dr d β ∧ S.dr d β < a + S.P.Δ + 1 := by
  simp only [boxSet, Set.mem_iUnion, mem_cells (one_le_mesh S), exists_prop] at h
  obtain ⟨t, ht, hd⟩ := h
  have near := degree_mem_mesh_cell S hd β
  constructor <;> linarith [(ht β).1, (ht β).2]

theorem mem_boxSet_of_degree_bounds {d : WittPolynomials.Var dep → ℕ} (h : ∀ β, a + 1 ≤ S.dr d β ∧ S.dr d β < a + S.P.Δ) :
    d ∈ boxSet S a := by
  have own : d ∈ S.cs fun β => d β / S.p ^ S.dd := fun _ => rfl
  refine mem_boxSet.2 fun β => ⟨_, rfl, ?_⟩
  have near := degree_mem_mesh_cell S own β
  constructor <;> linarith [(h β).1, (h β).2]

theorem length_inf_boxSet_eq_sum_cells {Z : S.m.N.Sub Unit} (h : S.m.a.G.Graded Z) :
    lg (Z ⊓ S.m.a.G.sub (boxSet S a)) = ∑ t ∈ cells (mesh S) a S.P.Δ, lg (Z ⊓ S.cell t) :=
  h.length_inf_sub_biUnion _ _ fun _ _ _ _ hne => Set.disjoint_left.2 fun _ hd hd' =>
    hne (funext fun β => (hd β).symm.trans (hd' β))

theorem length_cell_eq_measure {E : Set (Lv (WittPolynomials.Var dep))} (hE : MeasurableSet E) :
    lg (S.X.C.cell E) = (gl (blockOrder₂ dep) S.κ).real E := by
  rw [← S.X.law, ← S.X.C.val_cell E hE, val_eq_length]

theorem box_le_lift : S.m.a.G.sub (boxSet S a) ≤
    S.m.lift (S.X.C.cell (S.P.cylinderZ (cube _ (a - 2) (a + S.P.Δ + 3)))) := by
  refine S.m.a.G.sub_le fun d hd => (S.m.box₁ d).trans (S.m.mono ?_)
  refine S.X.C.cell_mono (S.P.measurableSet_subquotientRegion.inter ?_) (S.P.measurableSet_cylinderZ (measurableSet_cube _ _))
    (LE.le.eventuallySubset fun ω hω => ⟨hω.1.1, mem_cube.2 fun β => ?_⟩)
  · rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le
      (((measurable_pi_apply β).comp S.P.measurable_y).sub_const _).abs measurable_const
  · have near := abs_le.1 (hω.2 β)
    have inbox := degree_bounds_of_mem_boxSet hd β
    constructor <;> linarith

theorem lift_le_box : S.m.lift (S.X.C.cell (S.P.cylinderZ (cube _ (a + 3) (a + S.P.Δ - 3)))) ≤
    S.m.a.G.sub (boxSet S a) := by
  refine (S.m.box₂ _ (S.P.measurableSet_cylinderZ (measurableSet_cube _ _))).trans (S.m.a.G.sub_mono ?_)
  rintro d ⟨ω, hω, hd⟩ -
  refine mem_boxSet_of_degree_bounds fun β => ?_
  have near := abs_le.1 (hd β)
  have incube := mem_cube.1 hω.1.2 β
  constructor <;> linarith

theorem cylinder_cube_subset_region (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    S.P.cylinderZ (cube (WittPolynomials.Var dep) (a + 3) (a + S.P.Δ - 3)) ⊆ S.P.SubquotientRegion := by
  refine fun ω hω => ⟨hω.1, fun β => ?_⟩
  have level := hω.1 β
  have incube := mem_cube.1 hω.2 β
  simp only [Par.y, vv] at level incube
  constructor <;> linarith [S.Δ_ge, S.ok.R_ge, S.N_pos]

theorem le_length_lift_cell {E : Set (Lv (WittPolynomials.Var dep))} (hE : MeasurableSet E) (h : E ⊆ S.P.SubquotientRegion) :
    (gl (blockOrder₂ dep) S.κ).real E ≤ lg (S.m.lift (S.X.C.cell E)) := by
  have inM : E ∩ S.P.LevelRegion₂ = E := Set.inter_eq_left.2 fun ω hω β => ⟨((h hω).1 β).1, ((h hω).2 β).1⟩
  have offK : E ∩ (S.P.LevelRegion₂ \ S.P.SubquotientRegion) = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 (h hω.1)
  have := S.m.lengthSubLeLengthLift (S.X.C.cell E)
  rwa [Geo.M, Geo.K0, ← S.X.C.cell_inter _ _ hE S.P.measurableSet_levelRegion₂,
    ← S.X.C.cell_inter _ _ hE (S.P.measurableSet_levelRegion₂.diff S.P.measurableSet_subquotientRegion), inM, offK, S.X.C.cell_empty, length_bot₂,
    sub_zero, length_cell_eq_measure hE] at this

theorem length_lift_cell_le {E : Set (Lv (WittPolynomials.Var dep))} (hE : MeasurableSet E) : lg (S.m.lift (S.X.C.cell E)) ≤
    (gl (blockOrder₂ dep) S.κ).real E + S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.Var dep)) := by
  have h₁ := S.m.lengthLiftLeSubAdd (S.X.C.cell E)
  have h₂ : lg (S.X.C.cell E ⊓ S.X.M S.P) ≤ lg (S.X.C.cell E) := length_mono₂ inf_le_left
  linarith [length_nonneg₃ (S.X.C.cell E ⊓ S.X.K0 S.P), length_cell_eq_measure (S := S) hE]

theorem length_boxSet_le (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) : lg (S.m.a.G.sub (boxSet S a)) ≤
    (1 + (13 * Fintype.card (WittPolynomials.Var dep) + 1) * S.P.ε) * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.Var dep)) := by
  have hΔ := S.Δ_ge
  have hb := card_mul_le S
  have hb₀ := card_mul_nonneg S
  have hε := S.ok.ε_pos
  have flat := (abs_le.1 (S.ok.flatZ (cube _ (a - 2) (a + S.P.Δ + 3)) (measurableSet_cube _ _) fun x hx β => by
    constructor <;> linarith [(mem_cube.1 hx β).1, (mem_cube.1 hx β).2, Δ_le_N S])).2
  have side : (S.P.Δ + 5) ^ Fintype.card (WittPolynomials.Var dep) ≤ _ :=
    add_pow_le (ε := S.P.ε) (by linarith) (by norm_num) hε.le (by linarith [S.ok.big]) (by linarith)
  rw [vol_cube (by linarith), show a + S.P.Δ + 3 - (a - 2) = S.P.Δ + 5 by ring] at flat
  have len := (length_mono₂ (box_le_lift (a := a))).trans (length_lift_cell_le (S.P.measurableSet_cylinderZ (measurableSet_cube _ _)))
  have hX : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.Var dep) := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left side S.ok.r_pos.le)
    (show 0 ≤ 1 + 10 * Fintype.card (WittPolynomials.Var dep) * S.P.ε by linarith)
  have h₂ : (1 + 10 * Fintype.card (WittPolynomials.Var dep) * S.P.ε) * (1 + 2 * Fintype.card (WittPolynomials.Var dep) * S.P.ε) + S.P.ε ^ 2 ≤
      1 + (13 * Fintype.card (WittPolynomials.Var dep) + 1) * S.P.ε := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hX]

theorem le_length_box (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    (1 - (13 * Fintype.card (WittPolynomials.Var dep) + 1) * S.P.ε) * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.Var dep)) ≤
      lg (S.m.a.G.sub (boxSet S a)) := by
  have hΔ := S.Δ_ge
  have hb := card_mul_le S
  have hb₀ := card_mul_nonneg S
  have hε := S.ok.ε_pos
  have flat := (abs_le.1 (S.ok.flatZ (cube _ (a + 3) (a + S.P.Δ - 3)) (measurableSet_cube _ _) fun x hx β => by
    constructor <;> linarith [(mem_cube.1 hx β).1, (mem_cube.1 hx β).2, Δ_le_N S])).1
  have side : _ ≤ (S.P.Δ - 6) ^ Fintype.card (WittPolynomials.Var dep) :=
    le_sub_pow (ε := S.P.ε) _ (by linarith) (by linarith) (by linarith [S.ok.big])
  rw [vol_cube (by linarith), show a + S.P.Δ - 3 - (a + 3) = S.P.Δ - 6 by ring] at flat
  have len := (le_length_lift_cell (S.P.measurableSet_cylinderZ (measurableSet_cube _ _)) (cylinder_cube_subset_region ha ha')).trans
    (length_mono₂ lift_le_box)
  have hX : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.Var dep) := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left side S.ok.r_pos.le)
    (show 0 ≤ 1 - 10 * Fintype.card (WittPolynomials.Var dep) * S.P.ε by linarith)
  have h₂ : 1 - (13 * Fintype.card (WittPolynomials.Var dep) + 1) * S.P.ε ≤
      (1 - 10 * Fintype.card (WittPolynomials.Var dep) * S.P.ε) * (1 - Fintype.card (WittPolynomials.Var dep) * S.P.ε) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hX]

end AbcFoundations.WittJets.AutomorphicFormDictionary.GeneratorCell
