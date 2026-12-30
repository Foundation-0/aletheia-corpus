import AbcConjecture.NumberFields.LiouvilleRule.Defs
import AbcConjecture.NumberFields.LiouvilleRule.LengthDimensionComparison
import AbcConjecture.Foundations.WittJets.LengthDimension.JointLaws
import AbcConjecture.Foundations.WittJets.LengthDimension.BlockMonomialAction
import AbcConjecture.Foundations.WittJets.WittPolynomials.HopfTaylorExpansion
import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.G
open AbcFoundations
open AbcFoundations.WittJets (LatticeWord Scale)
open AbcFoundations.WittJets.AutomorphicFormDictionary (Dat frG wtG conePoint₂ blockOrder₂ lin vv Lv chi above Par Geo measurable_levelCoord)

namespace ScaleWordMirrors

section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [RkLat L] (C : CellAlg Ω L) {F : B → Set Ω}

theorem cell_biInter (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cell_univ
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert, C.cell_inter _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih,
      Finset.inf_insert]

theorem cell_biUnion (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cell_empty
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert, C.cell_union _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih,
      Finset.sup_insert]

variable [Fintype B]

theorem le_cell_forall (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_biInter C hF]
  simp

theorem cell_exists_le (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_biUnion C hF]
  simp
end Finite

section Forms
variable {B : Type} [Fintype B] [DecidableEq B] (β : B) (ω : Lv B)

theorem lin_vol : lin (Pi.single β 1) (Pi.single β 1) ω = vv ω β := by
  simp [lin, vv, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]

theorem lin_x : lin 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [lin, Pi.single_apply, apply_ite NNReal.toReal]

theorem lin_sum : lin 0 1 ω = ∑ β, (ω β).2 := by
  simp [lin]

theorem meas_vol (a : ℝ) : MeasurableSet {ω : Lv B | a ≤ vv ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp measurable_levelCoord)
theorem meas_x : MeasurableSet {ω : Lv B | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)
end Forms

section Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem nonempty_blk (hι : Nonempty ι) (hdep : ∀ l, 0 < dep l) : Nonempty (Blk dep) :=
  ⟨⟨(hι.some, 0), hdep hι.some⟩⟩

theorem nb_eq_card_above₂ (T : Finset ι) : nb dep T = (above dep T).card := by
  unfold nb above Blk.l
  congr 1
  exact Finset.filter_congr_decidable _ _ _

theorem le_eval_M {L : Type} [Lattice L] (s : Scale) {V : Type} [Zero V] (f : Atom dep V → L)
    (hB : Nonempty (Blk dep)) (S : L) :
    S ≤ (Scale.M dep s (V := V)).eval f ↔ ∀ β, S ≤ (Scale.mβ dep s β).eval f := by
  have hmem : ∀ β : Blk dep, β ∈ (Finset.univ : Finset (Blk dep)).toList :=
    fun β => Finset.mem_toList.2 (Finset.mem_univ β)
  unfold Scale.M
  split
  next h =>
    have := hmem hB.some
    rw [h] at this
    exact absurd this List.not_mem_nil
  next β₀ l h =>
    rw [LatticeWord.le_eval_infs]
    simp only [List.forall_mem_map]
    constructor
    · rintro ⟨h0, hl⟩ β
      have hβ := hmem β
      rw [h] at hβ
      rcases List.mem_cons.1 hβ with rfl | hβ
      exacts [h0, hl β hβ]
    · intro H
      exact ⟨H β₀, fun β _ => H β⟩
end Blocks

section Atoms
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : JetTheory.ResData p} {n : ℕ} {ζ : Heights.Comb W n} {κ : ℝ}

omit [Fact p.Prime] in
theorem fr_eq (y : ι → ZMod (p ^ n)) (E : BlockVariableName dep → JetTheory.NameSampleSpace → ZMod (p ^ n)) :
    fr dep y E = frG (fun β : Blk dep => ((y β.1.1).val : ℤ)) E := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
  funext ⟨β, b⟩
  cases b
  · show E (β, false) + y β.1.1 • E (β, true) = E (β, false) + (((y β.1.1).val : ℤ) : ZMod (p ^ n)) • E (β, true)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rfl

theorem wt_eq (s t : Blk dep → ℝ≥0) : wt dep (n := n) s t = wtG n (blockOrder₂ dep) s t := rfl

variable {E : BlockVariableName dep → JetTheory.NameSampleSpace → ZMod (p ^ n)} (d : Dat ζ κ (blockOrder₂ dep) E) (σ : ℝ)

include d in
theorem atP_eq (x : Atom dep (ι → ZMod (p ^ n))) : atP ζ E σ x =
    d.geo.Y (fun β => ((x.y β.1.1).val : ℤ)) x.s x.t (x.β * σ) := by
  unfold atP
  rw [fr_eq, wt_eq]
  rfl

theorem atP_zero_eq_cell₂ (s t : Blk dep → ℝ≥0) (c : ℝ) :
    atP ζ E σ ⟨0, s, t, c⟩ = d.geo.C.cell {ω | c * σ ≤ lin s t ω} := by
  rw [atP_eq d, ← d.geo.Y_zero]
  congr 1
  funext β
  simp

theorem atP_vol_eq_cell₂ (β : Blk dep) (α : ℝ) :
    atP ζ E σ (Scale.vol dep β α) = d.geo.C.cell {ω | α * σ ≤ vv ω β} := by
  simp only [Scale.vol, atP_zero_eq_cell₂ d, lin_vol]

theorem atP_single_eq_cell₂ (β : Blk dep) :
    atP ζ E σ ⟨0, 0, Pi.single β 1, 0⟩ = d.geo.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [atP_zero_eq_cell₂ d, lin_x, zero_mul]

variable {σ} {s : Scale} {P : Par} (hB : Nonempty (Blk dep)) (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
  (hΔ : P.Δ = s.ε * P.N)
include hB hA in
theorem val_M : (Scale.M dep s (V := ι → ZMod (p ^ n))).eval (atP ζ E σ) = d.geo.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := le_cell_forall d.geo.C (S := S) fun β => (meas_vol (B := Blk dep) β P.A).inter (meas_x β)
  simp only [d.geo.C.cell_inter _ _ (meas_vol _ _) (meas_x _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  rw [le_eval_M s _ hB]
  simp only [Scale.mβ, LatticeWord.eval_inf, LatticeWord.eval_atom, le_inf_iff, atP_vol_eq_cell₂ d, atP_single_eq_cell₂ d, hA]

include hB hA hN hΔ
theorem val_O : (Scale.O dep s (V := ι → ZMod (p ^ n))).eval (atP ζ E σ) = d.geo.O P := by
  have measV : MeasurableSet {ω : Lv (Blk dep) | ∃ β, P.A + P.Δ ≤ vv ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => meas_vol β _
  have measX : MeasurableSet {ω : Lv (Blk dep) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : atP ζ E σ (Scale.cut dep s 1 1) = d.geo.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [Scale.cut, atP_zero_eq_cell₂ d, one_mul, hN]
    congr 1
    ext ω
    simp [lin]
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [Scale.O, LatticeWord.eval_inf, val_M d hB hA, Geo.O, Par.LevelRegion,
    d.geo.C.cell_inter _ _ P.measurableSet_levelRegion₂ (measV.union measX), d.geo.C.cell_union _ _ measV measX]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right' (cell_exists_le d.geo.C fun β => meas_vol (B := Blk dep) β (P.A + P.Δ)).symm)
  simp only [LatticeWord.eval_sups_le, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, LatticeWord.eval_atom,
    atP_vol_eq_cell₂ d, cut, scale]

theorem val_t (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ) :
    (Scale.S dep s (.t z T θ)).eval (atP ζ E σ) =
      d.geo.M P ⊓ d.geo.Y (fun β => ((z β.1.1).val : ℤ)) (chi (above dep T)) 0
        ((above dep T).card * P.A - θ * P.N) ⊔ d.geo.O P := by
  have weight : (fun β : Blk dep => if Blk.l β ∈ T then (1 : ℝ≥0) else 0) = chi (above dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [chi, above, Blk.l, h]
  have scale : (nb dep T * s.A - θ * s.N) * σ = (above dep T).card * P.A - θ * P.N := by
    rw [nb_eq_card_above₂, hA, hN]; ring
  simp only [Scale.S, LatticeWord.eval_sup, LatticeWord.eval_inf, LatticeWord.eval_atom, val_M d hB hA, val_O d hB hA hN hΔ, atP_eq d,
    Scale.near, weight, scale]

theorem val_c (ω : ι → ℝ≥0) (γ : ℝ) :
    (Scale.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (atP ζ E σ) =
      d.geo.M P ⊓ d.geo.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.geo.O P := by
  simp only [Scale.S, LatticeWord.eval_sup, LatticeWord.eval_inf, LatticeWord.eval_atom, val_M d hB hA, val_O d hB hA hN hΔ, Scale.cut,
    atP_zero_eq_cell₂ d, d.geo.Y_zero, Blk.l, hN, mul_assoc]

end Atoms

section Mirror
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {n : ℕ}

theorem val_cast_modEq {m : ℕ} (hm : m ≤ n) (y : ℤ) : (((y : ZMod (p ^ n)).val : ℤ)) ≡ y [ZMOD (p : ℤ) ^ m] := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold Int.ModEq
  rw [ZMod.val_intCast]
  push_cast
  exact Int.emod_emod_of_dvd y (pow_dvd_pow _ hm)

theorem ind_res (hdep : ∀ l, dep l ≤ n) (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ) :
    WittJets.WittPolynomials.indGt dep (JetTheory.Kb p) (WittJets.WittPolynomials.auxiliaryPoint p (JetTheory.Kb p) y) w θ =
      WittJets.WittPolynomials.indGt dep (JetTheory.Kb p)
        (WittJets.WittPolynomials.auxiliaryPoint p (JetTheory.Kb p) fun l => (((y l : ZMod (p ^ n))).val : ℤ)) w θ :=
  WittJets.WittPolynomials.indGt_congr fun l _ =>
    WittJets.WittPolynomials.truncate_integerPoint_eq_of_modEq (val_cast_modEq (hdep l) _).symm

variable (p dep) {V : Type} (N : ℝ)
theorem mirror_residue_eq (hdep : ∀ l, dep l ≤ n) (y : V → ι → ℤ) (a : Letter ι V) :
    mir p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) a = mir p dep N y a := by
  cases a with
  | t z T θ =>
    exact congrArg (WittJets.WittPolynomials.ann p dep _ N)
      (WittJets.WittPolynomials.indGt_congr fun l _ =>
        WittJets.WittPolynomials.truncate_integerPoint_eq_of_modEq (val_cast_modEq (hdep l) _))
  | c ω γ => rfl

theorem relDimension_residue_eq (hdep : ∀ l, dep l ≤ n) (y : V → ι → ℤ) (x x' : LatticeWord (Letter ι V)) :
    dr p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) x x' = dr p dep N y x x' := by
  have e : mir p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) = mir p dep N y :=
    funext (mirror_residue_eq p dep N hdep y)
  rw [dr, dr, e]
end Mirror

end ScaleWordMirrors

theorem bridgeG : BridgeG :=
  ⟨fun d => ScaleWordMirrors.val_M d, fun d => ScaleWordMirrors.val_O d, fun d => ScaleWordMirrors.val_t d,
    fun d => ScaleWordMirrors.val_c d, ScaleWordMirrors.ind_res⟩
end AbcNumberFields.G
