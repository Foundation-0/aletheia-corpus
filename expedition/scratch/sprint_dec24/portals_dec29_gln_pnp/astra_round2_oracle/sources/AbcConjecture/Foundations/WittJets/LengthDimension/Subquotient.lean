module

public import AbcConjecture.Foundations.WittJets.LengthDimension.GradedModule
public import AbcConjecture.Foundations.WittJets.LengthDimension.CornerNormalLaw
import AbcConjecture.Foundations.WittJets.LengthDimension.PolynomialFamilies.SubquotientAction
import AbcConjecture.Foundations.HadamardValuedLattices.DefinableEndomorphisms.Rank
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary
open FiniteLengthSystem PP

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)} {κ : ℝ}

namespace Geo
variable (X : Geo p Ω j κ)
theorem e_spec : X.e Set.univ = 1 ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → X.e (E ∩ F) = X.e E * X.e F) ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → X.e (E ∪ F) = X.e E + X.e F) ∧
    (∀ E, MeasurableSet E → Sub.mapEnd (X.e E) ⊤ = X.C.cell E) ∧
    ∀ S, X.C.KeepsSub S ↔ ∀ E, MeasurableSet E → Sub.mapEnd (X.e E) S ≤ S := (exists_cellIdem X.C).choose_spec
theorem K0_le_M (P : Par) : X.K0 P ≤ X.M P :=
  X.C.cell_mono (P.measurableSet_levelRegion₂.diff P.measurableSet_subquotientRegion) P.measurableSet_levelRegion₂ Set.sdiff_subset.eventuallyLE
abbrev WindowSubquotient (P : Par) : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p) := Ω.subquotientSystem (X.K0 P) (X.M P) (X.K0_le_M P)
abbrev tr (P : Par) (S : Ω.Sub Unit) : (X.WindowSubquotient P).Sub Unit := subquotientRestrict (X.K0_le_M P) Unit S
def dep (P : Par) (D : ℕ) (ω : Lv B) (β : B) : ℤ := ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(ω β).1 * (p : ℝ) ^ D⌋

private theorem cell_le {E F : Set (Lv B)} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    X.C.cell E ≤ X.C.cell F := X.C.cell_mono hE hF h.eventuallyLE

private theorem mapEnd_e_cell {E F : Set (Lv B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (X.C.cell F).mapEnd (X.e E) = X.C.cell (E ∩ F) := by
  rw [← X.e_spec.2.2.2.1 F hF, ← Sub.mapEnd_mul, ← X.e_spec.2.1 E F hE hF, X.e_spec.2.2.2.1 _ (hE.inter hF)]

private def Stab (f : Ω.toPP.defEnd) (E : Set (Lv B)) : Prop :=
  MeasurableSet E ∧ (X.C.cell E).mapEnd f ≤ X.C.cell E

variable {X} in
private theorem Stab.inter {f : Ω.toPP.defEnd} {E F : Set (Lv B)} (hE : X.Stab f E) (hF : X.Stab f F) :
    X.Stab f (E ∩ F) := by
  refine ⟨hE.1.inter hF.1, ?_⟩
  rw [X.C.cell_inter E F hE.1 hF.1]
  exact le_inf ((DefinableEnd.mapEnd_mono f inf_le_left).trans hE.2) ((DefinableEnd.mapEnd_mono f inf_le_right).trans hF.2)

variable {X} in
private theorem Stab.union {f : Ω.toPP.defEnd} {E F : Set (Lv B)} (hE : X.Stab f E) (hF : X.Stab f F) :
    X.Stab f (E ∪ F) := by
  refine ⟨hE.1.union hF.1, ?_⟩
  rw [X.C.cell_union E F hE.1 hF.1]
  exact (Sub.gc_mapEnd f).l_sup.trans_le (sup_le_sup hE.2 hF.2)

private theorem stab_forall {f : Ω.toPP.defEnd} {E : B → Set (Lv B)} (hE : ∀ β, X.Stab f (E β)) (s : Finset B) :
    X.Stab f (⋂ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => simpa using ⟨MeasurableSet.univ, le_top.trans X.C.cell_univ.ge⟩
  | insert β s _ ih => simpa only [Finset.set_biInter_insert] using (hE β).inter ih

private theorem stab_exists {f : Ω.toPP.defEnd} {E : B → Set (Lv B)} (hE : ∀ β, X.Stab f (E β)) (s : Finset B) :
    X.Stab f (⋃ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact ⟨MeasurableSet.empty, by rw [X.C.cell_empty]; exact (Sub.gc_mapEnd f).l_bot.le⟩
  | insert β s _ ih => simpa only [Finset.set_biUnion_insert] using (hE β).union ih

private theorem stab_of_commute {f : Ω.toPP.defEnd} {E : Set (Lv B)} (hE : MeasurableSet E)
    (h : Commute f (X.e E)) : X.Stab f E := by
  refine ⟨hE, ?_⟩
  rw [← X.e_spec.2.2.2.1 E hE, ← Sub.mapEnd_mul, h.eq]
  exact DefinableEnd.mapEnd_mul_top_le _ _

omit [Fintype B] [DecidableEq B] in
private theorem measurable_z (β : B) : Measurable fun ω : Lv B => (ω β).1 := (measurable_pi_apply β).fst
omit [Fintype B] [DecidableEq B] in
private theorem measurable_x (β : B) : Measurable fun ω : Lv B => (ω β).2 := (measurable_pi_apply β).snd

private theorem mem_keepAlg (P : Par) {f : Ω.toPP.defEnd}
    (hv : ∀ F : Set (B → ℝ), MeasurableSet F → Commute f (X.e (vv ⁻¹' F)))
    (hx : ∀ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).mapEnd f ≤ X.C.cell {ω | a ≤ (ω β).2}) :
    f ∈ keepAlg (X.K0 P) (X.M P) := by
  have sv : ∀ β (a : ℝ), X.Stab f {ω | a ≤ vv ω β} := fun β a =>
    have hF : MeasurableSet {v : B → ℝ | a ≤ v β} := measurableSet_le measurable_const (measurable_pi_apply β)
    X.stab_of_commute (measurable_levelCoord hF) (hv _ hF)
  have sx : ∀ β (a : ℝ), X.Stab f {ω | a ≤ (ω β).2} := fun β a =>
    ⟨measurableSet_le measurable_const (measurable_x β), hx β a⟩
  have hM : X.Stab f P.LevelRegion₂ := by
    convert X.stab_forall (fun β => (sv β P.A).inter (sx β 0)) Finset.univ using 1
    ext ω
    simp [Par.LevelRegion₂]
  have hK : X.Stab f (P.LevelRegion₂ \ P.SubquotientRegion) := by
    convert hM.inter (X.stab_exists (fun β => (sv β (P.A + P.Δ)).union (sx β P.R)) Finset.univ) using 1
    ext ω
    simp only [Par.LevelRegion₂, Par.SubquotientRegion, Par.levelBox, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_univ,
      Set.iUnion_true, Set.mem_iUnion, Set.mem_union]
    refine and_congr_right fun h => ⟨fun h' => ?_, fun ⟨β, hβ⟩ h' => ?_⟩
    · by_contra ne
      simp only [not_exists, not_or, not_le] at ne
      exact h' ⟨fun β => ⟨(h β).1, (ne β).1⟩, fun β => ⟨(h β).2, (ne β).2⟩⟩
    · exact hβ.elim (h'.1 β).2.not_ge (h'.2 β).2.not_ge
  exact ⟨hM.2, hK.2⟩

private theorem e_mem (P : Par) {E : Set (Lv B)} (hE : MeasurableSet E) : X.e E ∈ keepAlg (X.K0 P) (X.M P) :=
  ⟨(X.e_spec.2.2.2.2 _).1 (X.C.keepsSub_cell P.measurableSet_levelRegion₂) E hE,
    (X.e_spec.2.2.2.2 _).1 (X.C.keepsSub_cell (P.measurableSet_levelRegion₂.diff P.measurableSet_subquotientRegion)) E hE⟩

private theorem tr_cell_le (P : Par) {E F : Set (Lv B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.SubquotientRegion ⊆ F) : X.tr P (X.C.cell E) ≤ X.tr P (X.C.cell F) := by
  have hM : MeasurableSet (P.LevelRegion₂ : Set (Lv B)) := P.measurableSet_levelRegion₂
  have hK := hM.diff P.measurableSet_subquotientRegion
  rw [PolyFamilies.res_le_iff, M, K0, ← X.C.cell_inter _ _ hE hM, ← X.C.cell_inter _ _ hF hM,
    ← X.C.cell_union _ _ (hF.inter hM) hK]
  refine X.cell_le (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ P.SubquotientRegion
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

private def et (P : Par) (E : Set (Lv B)) : (X.WindowSubquotient P).toPP.defEnd := PolyFamilies.act (X.K0_le_M P) (X.e E)

private theorem mapEnd_et (P : Par) {E : Set (Lv B)} (hE : MeasurableSet E) :
    Sub.mapEnd (X.et P E) ⊤ = X.tr P (X.C.cell E) := by
  have hM : MeasurableSet (P.LevelRegion₂ : Set (Lv B)) := P.measurableSet_levelRegion₂
  have cut : (X.M P).mapEnd (X.e E) = X.C.cell (E ∩ P.LevelRegion₂) := X.mapEnd_e_cell hE hM
  rw [← PolyFamilies.res_top (X.K0_le_M P), et, PolyFamilies.mapEnd_act (X.e_mem P hE) le_rfl, cut]
  exact le_antisymm (X.tr_cell_le P (hE.inter hM) hE fun ω hω => hω.1.1)
    (X.tr_cell_le P hE (hE.inter hM) fun ω hω => ⟨hω.1, fun β => ⟨(hω.2.1 β).1, (hω.2.2 β).1⟩⟩)

private theorem et_eq_zero (P : Par) {E : Set (Lv B)} (hE : MeasurableSet E) (h : E ∩ P.SubquotientRegion ⊆ ∅) : X.et P E = 0 := by
  rw [← DefinableEnd.mapEnd_top_eq_bot, X.mapEnd_et P hE, ← le_bot_iff, ← subquotientRestrict_bot (X.K0_le_M P) Unit, ← X.C.cell_empty]
  exact X.tr_cell_le P hE .empty h

private theorem et_inter (P : Par) {E F : Set (Lv B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    X.et P (E ∩ F) = X.et P E * X.et P F := by
  rw [et, X.e_spec.2.1 E F hE hF, PolyFamilies.act_mul (X.e_mem P hE) (X.e_mem P hF), et, et]

private theorem et_union (P : Par) {E F : Set (Lv B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : X.et P (E ∪ F) = X.et P E + X.et P F := by
  rw [et, X.e_spec.2.2.1 E F hE hF h, PolyFamilies.act_add (X.e_mem P hE) (X.e_mem P hF), et, et]

private theorem et_congr (P : Par) {E F : Set (Lv B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.SubquotientRegion = F ∩ P.SubquotientRegion) : X.et P E = X.et P F := by
  have hR : MeasurableSet (P.SubquotientRegion : Set (Lv B)) := P.measurableSet_subquotientRegion
  have cut : ∀ E, MeasurableSet E → X.et P E = X.et P (E ∩ P.SubquotientRegion) := fun E hE => by
    conv_lhs => rw [← Set.inter_union_sdiff E P.SubquotientRegion]
    rw [X.et_union P (hE.inter hR) (hE.diff hR) (Set.disjoint_sdiff_right.mono_left Set.inter_subset_right),
      X.et_eq_zero P (hE.diff hR) fun ω hω => hω.1.2 hω.2, add_zero]
  rw [cut E hE, cut F hF, h]

variable (p) in
private def fib (P : Par) (D : ℕ) (H : Set (B → ℕ)) : Set (Lv B) := {ω | ∃ h ∈ H, ∀ β, dep (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet_lvl (D : ℕ) (k : B → ℤ) : MeasurableSet (lvl (p := p) D k) := by
  have m : Measurable fun (ω : Lv B) β => ⌊(ω β).1 * (p : ℝ) ^ D⌋ :=
    Measurable.of_eval fun β => ((measurable_z β).mul_const _).floor
  exact m (MeasurableSet.of_discrete (s := {k' | ∀ β, k' β = k β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet_fib (P : Par) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (fib p P D H) := by
  have m : Measurable (dep (p := p) P D : Lv B → B → ℤ) :=
    Measurable.of_eval fun β => ((measurable_z β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

variable (p) in
private def lev (P : Par) (D : ℕ) (h : B → ℕ) : B → ℤ := fun β => ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - h β

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem fib_singleton (P : Par) (D : ℕ) (h : B → ℕ) : fib p P D {h} = lvl (p := p) D (lev p P D h) := by
  ext ω
  simp only [fib, lvl, lev, dep, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  exact forall_congr' fun β => by omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem fib_union (P : Par) (D : ℕ) (H H' : Set (B → ℕ)) :
    fib p P D (H ∪ H') = fib p P D H ∪ fib p P D H' := by
  ext ω
  simp only [fib, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or]

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem disjoint_fib (P : Par) (D : ℕ) {H H' : Set (B → ℕ)} (h : Disjoint H H') :
    Disjoint (fib p P D H) (fib p P D H') := by
  rw [Set.disjoint_left]
  rintro ω ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
  obtain rfl : a = b := funext fun β => Nat.cast_injective (R := ℤ) ((ea β).symm.trans (eb β))
  exact Set.disjoint_left.1 h ha hb

variable (p B) in
private def box (P : Par) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem mem_fib_box (P : Par) (D : ℕ) {ω : Lv B} (hω : ω ∈ P.SubquotientRegion) : ω ∈ fib p P D (box B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have bounds : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have hv := hω.1 β
    have hx := hω.2 β
    simp only [vv] at hv
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hv.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hv.2, hx.1]) hq)⟩
  refine ⟨fun β => (dep (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_), fun β => ?_⟩
  · have := bounds β
    rw [Finset.mem_range, dep]
    omega
  · have := bounds β
    simp only [dep]
    omega

omit [Fact p.Prime] in
private theorem fib_inter_box (P : Par) (D : ℕ) (H : Set (B → ℕ)) :
    fib p P D (H ∩ box B p P D) ∩ P.SubquotientRegion = fib p P D H ∩ P.SubquotientRegion := by
  refine Set.Subset.antisymm (fun ω ⟨⟨h, hh, e⟩, hω⟩ => ⟨⟨h, hh.1, e⟩, hω⟩) fun ω ⟨⟨h, hh, e⟩, hω⟩ => ?_
  obtain ⟨h', hh', e'⟩ := mem_fib_box (p := p) P D hω
  obtain rfl : h = h' := funext fun β => Nat.cast_injective (R := ℤ) ((e β).symm.trans (e' β))
  exact ⟨⟨h, ⟨hh, hh'⟩, e⟩, hω⟩

private theorem sum_et_fib (P : Par) (D : ℕ) (s : Finset (B → ℕ)) :
    ∑ h ∈ s, X.et P (fib p P D {h}) = X.et P (fib p P D s) := by
  induction s using Finset.induction_on with
  | empty => exact (X.et_eq_zero P (measurableSet_fib P D _) fun ω ⟨⟨h, hh, _⟩, _⟩ => by simp at hh).symm
  | insert h s hs ih =>
    rw [Finset.sum_insert hs, ih, Finset.coe_insert, Set.insert_eq, fib_union, X.et_union P
      (measurableSet_fib P D _) (measurableSet_fib P D _) (disjoint_fib P D (Set.disjoint_singleton_left.2 hs))]

private theorem mem_box_of_et (P : Par) (D : ℕ) (h : B → ℕ) (ne : X.et P (fib p P D {h}) ≠ 0) :
    h ∈ box B p P D := by
  by_contra hh
  refine ne (X.et_eq_zero P (measurableSet_fib P D _) ?_)
  rw [← fib_inter_box]
  rintro ω ⟨⟨h', ⟨rfl, hb⟩, -⟩, -⟩
  exact hh hb

private def pieces (P : Par) (D : ℕ) : (B → ℕ) →₀ (X.WindowSubquotient P).toPP.defEnd :=
  Finsupp.onFinset (box B p P D) (fun h => X.et P (fib p P D {h})) (X.mem_box_of_et P D)

private theorem pieces_total (P : Par) (D : ℕ) : (X.pieces P D).sum (fun _ f => f) = 1 := by
  rw [pieces, Finsupp.onFinset_sum _ fun _ => rfl, sum_et_fib,
    X.et_congr P (measurableSet_fib P D _) .univ, et, X.e_spec.1, PolyFamilies.act_one]
  rw [Set.univ_inter, Set.inter_eq_right]
  exact fun ω => mem_fib_box P D

private def grd (P : Par) (D : ℕ) : Grd (X.WindowSubquotient P) (B → ℕ) where
  π := X.pieces P D
  idem h := (X.et_inter P (measurableSet_fib P D _) (measurableSet_fib P D _)).symm.trans (by rw [Set.inter_self]; rfl)
  orth h h' ne := (X.et_inter P (measurableSet_fib P D _) (measurableSet_fib P D _)).symm.trans (by
    rw [(disjoint_fib P D (Set.disjoint_singleton.2 ne)).inter_eq]
    exact X.et_eq_zero P .empty Set.inter_subset_left)
  total := X.pieces_total P D

private theorem grd_π (P : Par) (D : ℕ) (h : B → ℕ) :
    (X.grd P D).π h = PolyFamilies.act (X.K0_le_M P) (X.e (lvl (p := p) D (lev p P D h))) := by
  rw [← fib_singleton]
  rfl

private theorem grd_sub (P : Par) (D : ℕ) (H : Set (B → ℕ)) :
    (X.grd P D).sub H = X.tr P (X.C.cell (fib p P D H)) := by
  classical
  have pr : (X.grd P D).pr H = X.et P (fib p P D H) := by
    change (X.pieces P D).sum _ = _
    rw [pieces, Finsupp.onFinset_sum _ fun _ => by simp, ← Finset.sum_filter, sum_et_fib]
    refine X.et_congr P (measurableSet_fib P D _) (measurableSet_fib P D _) ?_
    rw [← fib_inter_box P D H, Finset.coe_filter, Set.inter_comm H]
    rfl
  rw [Grd.sub, pr, X.mapEnd_et P (measurableSet_fib P D H)]

private theorem exists_co (P : Par) {D : ℕ} {F : WittPolynomials.Pt p B (PrimeFieldClosure₂ p) → Ω.toPP.defEnd} (hF : X.HomPoly D F)
    (keep : ∀ ξ, F ξ ∈ keepAlg (X.K0 P) (X.M P)) :
    ∃ co : WittPolynomials.Mon (blockDepth₂ j) →₀ (X.WindowSubquotient P).toPP.defEnd, (∀ ξ, PolyFamilies.act (X.K0_le_M P) (F ξ) = pv co ξ) ∧
      ∀ I h h', (X.grd P D).π h' * co I * (X.grd P D).π h ≠ 0 →
        ∀ β, h' β * p ^ j β = h β * p ^ j β + WittPolynomials.tw p I β := by
  refine PolyFamilies.exists_poly (X.grd P D) _ (fun I h h' => ∀ β, h' β * p ^ j β = h β * p ^ j β + WittPolynomials.tw p I β)
    fun h h' => ?_
  obtain ⟨co, supp, val⟩ := hF (lev p P D h) (lev p P D h')
  have m := X.e_mem P (measurableSet_lvl (p := p) D (lev p P D h))
  have m' := X.e_mem P (measurableSet_lvl (p := p) D (lev p P D h'))
  have mem : ∀ I, co I ∈ keepAlg (X.K0 P) (X.M P) :=
    PolyFamilies.coeff_mem (p := p) co (Subalgebra.toSubmodule _) fun ξ =>
      (Subalgebra.mem_toSubmodule _).2 (val ξ ▸ mul_mem (mul_mem m' (keep ξ)) m)
  refine ⟨co.mapRange _ PolyFamilies.act_zero, fun I hI β => ?_, fun ξ => ?_⟩
  · have := supp I (Finsupp.support_mapRange hI) β
    simp only [lev] at this
    zify
    linear_combination -this
  · rw [PolyFamilies.familyValue_mapRange_act _ co mem, ← val, PolyFamilies.act_mul (mul_mem m' (keep ξ)) m, PolyFamilies.act_mul m' (keep ξ), grd_π, grd_π]

private theorem e_mul_e_eq_zero {D c : ℕ} {f : Ω.toPP.defEnd} {β : B} (hf : ∀ a : ℝ,
      (X.C.cell {ω | a ≤ (ω β).1}).mapEnd f ≤ X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1})
    {k k' : B → ℤ} (h : k' β + c < k β) : X.e (lvl (p := p) D k') * f * X.e (lvl (p := p) D k) = 0 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have m : ∀ a : ℝ, MeasurableSet {ω : Lv B | a ≤ (ω β).1} := fun a =>
    measurableSet_le measurable_const (measurable_z β)
  have up : X.C.cell (lvl (p := p) D k) ≤ X.C.cell {ω | k β / (p : ℝ) ^ D ≤ (ω β).1} :=
    X.cell_le (measurableSet_lvl D k) (m _) fun ω hω => (div_le_iff₀ hq).2 (hω β ▸ Int.floor_le _)
  rw [← DefinableEnd.mapEnd_top_eq_bot, Sub.mapEnd_mul, Sub.mapEnd_mul, X.e_spec.2.2.2.1 _ (measurableSet_lvl D k),
    ← le_bot_iff]
  refine (DefinableEnd.mapEnd_mono _ ((DefinableEnd.mapEnd_mono f up).trans (hf _))).trans ?_
  rw [X.mapEnd_e_cell (measurableSet_lvl D k') (m _), ← X.C.cell_empty]
  refine X.cell_le ((measurableSet_lvl D k').inter (m _)) .empty fun ω hω => ?_
  have low : k β / (p : ℝ) ^ D - c / (p : ℝ) ^ D ≤ (ω β).1 := hω.2
  rw [← sub_div, div_le_iff₀ hq] at low
  have : k β - c ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ := Int.le_floor.2 (by exact_mod_cast low)
  rw [hω.1 β] at this
  omega
end Geo

namespace PolynomialUnitFamily
variable {X : Geo p Ω j κ} {D c : ℕ} (u : PolynomialUnitFamily X D c) (P : Par)
private theorem U_mem (ξ : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) : (u.U ξ).1 ∈ keepAlg (X.K0 P) (X.M P) :=
  X.mem_keepAlg P (u.commV ξ) fun β a => (u.keepX ξ β a).le

private theorem inv_mem (ξ : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) : (u.U ξ)⁻¹.1 ∈ keepAlg (X.K0 P) (X.M P) :=
  X.mem_keepAlg P (fun F hF => (u.commV ξ F hF).units_inv_left) fun β a => by
    conv_lhs => rw [← u.keepX ξ β a]
    rw [← Sub.mapEnd_mul, Units.inv_mul, Sub.mapEnd_one]

private def WittUnitOnSubquotient (ξ : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) : (X.WindowSubquotient P).toPP.defEndˣ := PolyFamilies.actUnit (u.U ξ) (u.U_mem P ξ) (u.inv_mem P ξ)

private theorem cocycle_Ut_high_degree_eq_zero (ξ ε : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) (h h' : B → ℕ) (β : B) (hh : h β + (c + 1) < h' β) :
    (X.grd P D).π h' * ((u.WittUnitOnSubquotient P ε)⁻¹ * (u.WittUnitOnSubquotient P ξ)⁻¹ * u.WittUnitOnSubquotient P (ξ + ε)).1 * (X.grd P D).π h = 0 := by
  have m := fun h => X.e_mem P (Geo.measurableSet_lvl (p := p) D (Geo.lev p P D h))
  have mi := mul_mem (u.inv_mem P ε) (u.inv_mem P ξ)
  have mc := mul_mem mi (u.U_mem P (ξ + ε))
  have eq : ((u.WittUnitOnSubquotient P ε)⁻¹ * (u.WittUnitOnSubquotient P ξ)⁻¹ * u.WittUnitOnSubquotient P (ξ + ε)).1 =
      PolyFamilies.act (X.K0_le_M P) ((u.U ε)⁻¹.1 * (u.U ξ)⁻¹.1 * (u.U (ξ + ε)).1) := by
    rw [PolyFamilies.act_mul mi (u.U_mem P _), PolyFamilies.act_mul (u.inv_mem P ε) (u.inv_mem P ξ)]
    rfl
  rw [eq, Geo.grd_π, Geo.grd_π, ← PolyFamilies.act_mul (m h') mc, ← PolyFamilies.act_mul (mul_mem (m h') mc) (m h),
    ← Units.val_mul, ← Units.val_mul, X.e_mul_e_eq_zero (u.cocycleCellLe ξ ε β) (by simp only [Geo.lev]; omega), PolyFamilies.act_zero]
end PolynomialUnitFamily

theorem exists_window {X : Geo p Ω j κ} {D c : ℕ} (u : PolynomialUnitFamily X D c) (P : Par) :
    ∃ w : Window (X.WindowSubquotient P) j (c + 1),
      (∀ H : Set (B → ℕ), w.G.sub H = X.tr P (X.C.cell {ω | ∃ h ∈ H, ∀ β, Geo.dep (p := p) P D ω β = h β})) ∧
      ∀ ξ S, S ≤ X.M P → (X.tr P S).mapEnd (w.U ξ).1 = X.tr P (S.mapEnd (u.U ξ).1) := by
  obtain ⟨co, val, hom⟩ := X.exists_co P u.poly (u.U_mem P)
  obtain ⟨co', val', hom'⟩ := X.exists_co P u.poly_inv (u.inv_mem P)
  have zero : u.WittUnitOnSubquotient P 0 = 1 := Units.ext ((congrArg (fun v : Ω.toPP.defEndˣ => PolyFamilies.act _ v.1) u.zero).trans PolyFamilies.act_one)
  exact ⟨⟨X.grd P D, u.WittUnitOnSubquotient P, zero, co, co', val, val', fun I h h' ne => ne.elim (hom I h h') (hom' I h h'),
    u.cocycle_Ut_high_degree_eq_zero P⟩, X.grd_sub P D, fun ξ S hS => PolyFamilies.mapEnd_act (u.U_mem P ξ) hS⟩

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem abs_y_sub_lt (P : Par) (D : ℕ) {ω : Lv B} {β : B} {h : ℕ} (e : Geo.dep (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [Geo.dep, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', Par.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem le_scaledDegree_mul_pow_add (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ dr p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (dr p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [dr, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem abs_sub_scaledDegree_le_two (P : Par) {D s : ℕ} (hs : s ≤ p ^ D) {ω : Lv B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : Geo.dep (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - dr p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ dr p j D d β * (p : ℝ) ^ D := by
    simpa using le_scaledDegree_mul_pow_add (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : dr p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : dr p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [dr, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (abs_y_sub_lt P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]

namespace WindowGradedModule
variable {M : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)} {c s : ℕ} {w : Window M j c} {η : ℝ} (g : WindowGradedModule w s η)
omit [Fintype B] in
private theorem mono : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem lift_bot : g.lift ⊥ = ⊥ :=
  RkLat.eq_bot_of_val (L := g.N.Sub Unit) ((g.lengthLiftLe ⊥).trans_eq (by rw [length_bot₂, mul_zero]))
end WindowGradedModule

private theorem Geo.length_trace_le_one (X : Geo p Ω j κ) (P : Par) (S : Ω.Sub Unit) : lg (X.tr P S) ≤ 1 := by
  have top : lg (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.cell_univ, ← val_eq_length, X.C.val_cell _ .univ, X.law, probReal_univ]
  have h₁ : lg (S ⊓ X.M P) ≤ lg (⊤ : Ω.Sub Unit) := length_strictMono.monotone le_top
  have h₂ : 0 ≤ lg (S ⊓ X.K0 P) := ENNReal.toReal_nonneg
  rw [PolyFamilies.length_subquotientRestrict₂]
  linarith

private theorem lin_chi (T : Finset B) (ω : Lv B) : lin (chi T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [lin, chi, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Mod
variable {X : Geo p Ω j κ} {P : Par} {D c s : ℕ} {η : ℝ} {w : Window (X.WindowSubquotient P) j (c + 1)} (g : WindowGradedModule w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.sub H = X.tr P (X.C.cell {ω | ∃ h ∈ H, ∀ β, Geo.dep (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet_near (d : B → ℕ) :
    MeasurableSet (P.SubquotientRegion ∩ {ω : Lv B | ∀ β, |P.y ω β - dr p j D d β| ≤ 2}) := by
  refine P.measurableSet_subquotientRegion.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.measurable_y).sub_const _).abs measurable_const

include hw
private theorem sub_le_tr {H : Set (B → ℕ)} {F : Set (Lv B)} (hF : MeasurableSet F)
    (h : Geo.fib p P D H ∩ P.SubquotientRegion ⊆ F) : w.G.sub H ≤ X.tr P (X.C.cell F) :=
  (hw H).trans_le (X.tr_cell_le P (Geo.measurableSet_fib P D H) hF h)

private theorem box₁ (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.sub {d} ≤ g.lift (X.tr P (X.C.cell (P.SubquotientRegion ∩ {ω | ∀ β, |P.y ω β - dr p j D d β| ≤ 2}))) := by
  refine (g.near₁ d).trans (g.mono (sub_le_tr hw (measurableSet_near d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => abs_sub_scaledDegree_le_two P hs (e β) (hh β)⟩

private theorem box₂ (hs : s ≤ p ^ D) (E : Set (Lv B)) (hE : MeasurableSet E) : g.lift (X.tr P (X.C.cell E)) ≤
    g.a.G.sub {d | ∃ ω ∈ E ∩ P.SubquotientRegion, ∀ β, |P.y ω β - dr p j D d β| ≤ 2} := by
  have cover : X.tr P (X.C.cell E) ≤ w.G.sub {h | ∃ ω ∈ E ∩ P.SubquotientRegion, ∀ β, Geo.dep (p := p) P D ω β = h β} := by
    rw [hw]
    refine X.tr_cell_le P hE (Geo.measurableSet_fib (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := Geo.mem_fib_box (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.mono cover).trans ((g.near₂ _).trans (g.a.G.sub_mono ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => abs_sub_scaledDegree_le_two P hs (e β) (hd β)⟩

private theorem top (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) : dr p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.SubquotientRegion ∩ {ω : Lv B | ∀ β, |P.y ω β - dr p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, near⟩ => ?_
    have h₁ := (abs_le.1 (near β)).1
    have h₂ := (hω.1 β).1
    simp only [Par.y, vv] at h₁ h₂
    linarith [(hω.2 β).2]
  have := box₁ g hw hs d
  rw [empty, X.C.cell_empty, Geo.tr, subquotientRestrict_bot, g.lift_bot, le_bot_iff, Grd.sub, Grd.projection_singleton,
    DefinableEnd.mapEnd_top_eq_bot] at this
  exact hd this

private theorem move (u : PolynomialUnitFamily X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.tr P S).mapEnd (w.U ξ).1 = X.tr P (S.mapEnd (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - dr p j D d β)) :
    (g.a.G.sub {d}).mapEnd (pv g.a.T (WittPolynomials.auxiliaryPoint p (PrimeFieldClosure₂ p) z)) ≤ g.lift (X.tr P (X.Y z (chi T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (chi ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [chi], X.Y_zero, ← X.C.cell_univ]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [lin_chi] using ha)
    rw [this, Geo.tr, subquotientRestrict_top, g.lift_top]
    exact le_top
  have hM : MeasurableSet (P.LevelRegion₂ : Set (Lv B)) := P.measurableSet_levelRegion₂
  have hL : MeasurableSet {ω : Lv B | a + c / (p : ℝ) ^ D ≤ lin (chi T) 0 ω} :=
    measurableSet_le measurable_const (measurable_lin _ _)
  have cover : w.G.sub {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.tr P (X.M P ⊓ X.Y 0 (chi T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (chi T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.LevelRegion₂ ∩ {ω | a + c / (p : ℝ) ^ D ≤ lin (chi T) 0 ω}) := by
      rw [X.Y_zero]
      exact (X.C.cell_inter _ _ hM hL).symm
    rw [cut]
    refine sub_le_tr hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - dr p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (abs_y_sub_lt P D (e β))).2
      have h₂ := le_scaledDegree_mul_pow_add (j := j) D (hh β)
      have h₃ : P.y ω β ≤ dr p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [Par.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, lin_chi]
    linarith
  refine (g.move _ d).trans (g.mono ((DefinableEnd.mapEnd_mono _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (subquotientRestrict _ Unit).mono ((DefinableEnd.mapEnd_mono _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Mod

theorem exists_mod (X : Geo p Ω j κ) {P : Par} (hP : P.Ok j κ) (c : ℕ) :
    ∀ᶠ D in atTop, Nonempty (PolynomialUnitFamily X D c) → Nonempty (Mod X P D) := by
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.big])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := exists_nonempty_gradedModule (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D hsD hcD ⟨u⟩
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := exists_window u P
  obtain ⟨g⟩ := hs _ w
  exact ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.tr P S)
    mono := g.mono.comp (subquotientRestrict (X.K0_le_M P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, Geo.tr, subquotientRestrict_inf _ ((Sub.pow_unit _).trans_le h)]
    lift_trace S := congrArg g.lift (PolyFamilies.res_trace _ S)
    lift_top := by rw [Geo.tr, subquotientRestrict_top, g.lift_top]
    lengthSubLeLengthLift S := (PolyFamilies.length_subquotientRestrict₂ _ S).ge.trans (g.leLengthLift _)
    lengthLiftLeSubAdd S := by
      rw [← PolyFamilies.length_subquotientRestrict₂ (X.K0_le_M P)]
      refine (g.lengthLiftLe _).trans ?_
      nlinarith [X.length_trace_le_one P S]
    top := top g hw (hsD.trans pow)
    box₁ := box₁ g hw (hsD.trans pow)
    box₂ := box₂ g hw (hsD.trans pow)
    move := move g hw u (hcD.trans pow) hU }⟩

end AbcFoundations.WittJets.AutomorphicFormDictionary
