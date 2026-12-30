module

public import AbcConjecture.Foundations.WittJets.LengthDimension.MirrorLengths.GeneratorCellImage

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary.MirrorLengths
open FiniteLengthSystem PP

section Fixed
variable {Ω L : Type} [MeasurableSpace Ω] [RkLat L] {C : CellAlg Ω L} {g : L ≃o L}
variable (C g) in
def Fixes (E : Set Ω) : Prop := MeasurableSet E ∧ g (C.cell E) = C.cell E
theorem Fixes.inter {E F : Set Ω} (hE : Fixes C g E) (hF : Fixes C g F) : Fixes C g (E ∩ F) :=
  ⟨hE.1.inter hF.1, by rw [C.cell_inter E F hE.1 hF.1, g.map_inf, hE.2, hF.2]⟩
theorem Fixes.union {E F : Set Ω} (hE : Fixes C g E) (hF : Fixes C g F) : Fixes C g (E ∪ F) :=
  ⟨hE.1.union hF.1, by rw [C.cell_union E F hE.1 hF.1, g.map_sup, hE.2, hF.2]⟩
theorem Fixes.iInter {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, Fixes C g (E β)) : Fixes C g (⋂ β, E β) := by
  rw [← Set.iInf_eq_iInter, ← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction ⟨.univ, by rw [Set.top_eq_univ, C.cell_univ, g.map_top]⟩ (fun _ a _ b => a.inter b)
    fun β _ => h β
theorem Fixes.iUnion {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, Fixes C g (E β)) : Fixes C g (⋃ β, E β) := by
  rw [← Set.iSup_eq_iUnion, ← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction ⟨.empty, by rw [Set.bot_eq_empty, C.cell_empty, g.map_bot]⟩ (fun _ a _ b => a.union b)
    fun β _ => h β
end Fixed

section Regions
variable {B : Type} [Fintype B] [DecidableEq B]
theorem lin_single_single (β : B) (ω : Lv B) : lin (Pi.single β 1) (Pi.single β 1) ω = vv ω β := by
  rw [lin, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp [vv]
theorem lin_zero_single (β : B) (ω : Lv B) : lin 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [lin, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp
omit [DecidableEq B] in
theorem lin_zero_left (t : B → ℝ≥0) (ω : Lv B) : lin 0 t ω = ∑ β, t β * (ω β).2 := by simp [lin]
omit [DecidableEq B] in
theorem lin_zero_right (s : B → ℝ≥0) (ω : Lv B) : lin s 0 ω = ∑ β, s β * (ω β).1 := by simp [lin]

variable {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)} {κ : ℝ} (X : Geo p Ω j κ) (P : Par)

theorem exists_move (z : B → ℤ) : ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, lg (g S) = lg S) ∧
    (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.O P) = X.O P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → Fixes X.C g {ω | c ≤ lin s t ω} := fun s t c h =>
    ⟨measurableSet_level s t c, by rw [← X.Y_zero, hg, X.fix z s t c h]⟩
  have v : ∀ β c, Fixes X.C g {ω | c ≤ vv ω β} := fun β c => by
    simpa only [lin_single_single] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β, Fixes X.C g {ω | 0 ≤ (ω β).2} := fun β => by
    simpa only [lin_zero_single] using level 0 (Pi.single β 1) 0 zero_le
  have sum : Fixes X.C g {ω | P.N ≤ ∑ β, (ω β).2} := by
    simpa [lin_zero_left] using level 0 1 P.N zero_le
  have M : Fixes X.C g P.LevelRegion₂ := by
    rw [Par.LevelRegion₂, Set.ofPred_forall]
    exact .iInter fun β => (v β P.A).inter (x β)
  have out : Fixes X.C g {ω | ∃ β, P.A + P.Δ ≤ vv ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => v β _
  exact ⟨g, len, hg, M.2, (M.inter (out.union sum)).2⟩

theorem length_cell_eq_real_measure {E : Set (Lv B)} (hE : MeasurableSet E) : lg (X.C.cell E) = (gl j κ).real E := by
  rw [← X.law]
  exact X.C.val_cell E hE

theorem length_letter_zero_eq_measure (s t : B → ℝ≥0) (c : ℝ) :
    lg (X.M P ⊓ X.Y 0 s t c ⊔ X.O P) = (gl j κ).real (P.LevelRegion₂ ∩ {ω | c ≤ lin s t ω} ∪ P.LevelRegion) := by
  have inter := P.measurableSet_levelRegion₂.inter (measurableSet_level s t c)
  rw [← length_cell_eq_real_measure X (inter.union P.measurableSet_levelRegion), X.C.cell_union _ _ inter P.measurableSet_levelRegion,
    X.C.cell_inter _ _ P.measurableSet_levelRegion₂ (measurableSet_level s t c), X.Y_zero]
  rfl

theorem length_letter_eq_measure (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    lg (X.M P ⊓ X.Y z s t c ⊔ X.O P) = (gl j κ).real (P.LevelRegion₂ ∩ {ω | c ≤ lin s t ω} ∪ P.LevelRegion) := by
  obtain ⟨g, len, hg, hM, hO⟩ := exists_move X P z
  rw [← length_letter_zero_eq_measure X, ← len (X.M P ⊓ X.Y 0 s t c ⊔ X.O P), g.map_sup, g.map_inf, hg, hM, hO]

omit [DecidableEq B] in
theorem mem_simplex_of_notMem_levelRegion {ω : Lv B} (h : ω ∈ P.LevelRegion₂) (h' : ω ∉ P.LevelRegion) :
    ω ∈ P.levelBox ∧ (∀ β, 0 ≤ (ω β).2) ∧ ∑ β, (ω β).2 < P.N := by
  refine ⟨fun β => ⟨(h β).1, not_le.1 fun le => h' ⟨h, .inl ⟨β, le⟩⟩⟩, fun β => (h β).2,
    not_le.1 fun le => h' ⟨h, .inr le⟩⟩

theorem length_letterT_sub_le_measure_levelCylinder (hΔ : 0 ≤ P.Δ) (z : B → ℤ) (T : Finset B) (θ : ℝ) :
    lg (X.M P ⊓ X.Y z (chi T) 0 (T.card * P.A - θ) ⊔ X.O P) - lg (X.O P) ≤
      (gl j κ).real (P.cylinderX₂ (Reg (fun β => chi T β) (θ + Fintype.card B * P.Δ) P.N)) := by
  rw [length_letter_eq_measure, Geo.O, length_cell_eq_real_measure X P.measurableSet_levelRegion, sub_le_iff_le_add]
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_cases out : ω ∈ P.LevelRegion
  · exact .inr out
  obtain ⟨hM, hω⟩ := hω.resolve_right out
  obtain ⟨box, pos, lt⟩ := mem_simplex_of_notMem_levelRegion P hM out
  refine .inl ⟨box, pos, lt, ?_⟩
  rw [Set.mem_ofPred_eq, lin_zero_right, sum_chi] at hω
  have each := Finset.sum_le_sum fun β (_ : β ∈ T) => (box β).2.le
  have card : (T.card : ℝ) * P.Δ ≤ Fintype.card B * P.Δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) hΔ
  simp only [vv, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at each
  rw [sum_chi]
  linarith

theorem length_letterC_sub_le_l0_sub_measure (t : B → ℝ≥0) (γ : ℝ) : lg (X.M P ⊓ X.Y 0 0 t γ ⊔ X.O P) - lg (X.O P) ≤
    X.l0 P - (gl j κ).real (P.cylinderX₂ (Reg (fun β => t β) (γ - 1) P.N)) := by
  have le : X.O P ≤ X.M P :=
    X.C.cell_mono P.measurableSet_levelRegion P.measurableSet_levelRegion₂ Set.inter_subset_left.eventuallyLE
  have disj : Disjoint (P.LevelRegion₂ ∩ {ω | γ ≤ lin 0 t ω} ∪ P.LevelRegion) (P.cylinderX₂ (Reg (fun β => t β) (γ - 1) P.N)) := by
    refine Set.disjoint_left.2 ?_
    rintro ω (⟨-, hω⟩ | ⟨-, ⟨β, hω⟩ | hω⟩) ⟨box, -, lt, low⟩
    · rw [Set.mem_ofPred_eq, lin_zero_left] at hω
      linarith
    · exact (box β).2.not_ge hω
    · exact lt.not_ge hω
  have sub : P.LevelRegion₂ ∩ {ω | γ ≤ lin 0 t ω} ∪ P.LevelRegion ∪ P.cylinderX₂ (Reg (fun β => t β) (γ - 1) P.N) ⊆ P.LevelRegion₂ :=
    Set.union_subset (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      fun ω hω β => ⟨(hω.1 β).1, hω.2.1 β⟩
  have add := measureReal_mono (μ := gl j κ) sub
  rw [measureReal_union disj (P.measurableSet_cylinderX₂ (measurableSet_reg _ _ _))] at add
  rw [length_letter_eq_measure, Geo.l0, ValLat.rel, inf_eq_right.2 le, val_eq_length, val_eq_length, Geo.M, length_cell_eq_real_measure X P.measurableSet_levelRegion₂]
  linarith
end Regions

end AbcFoundations.WittJets.AutomorphicFormDictionary.MirrorLengths
