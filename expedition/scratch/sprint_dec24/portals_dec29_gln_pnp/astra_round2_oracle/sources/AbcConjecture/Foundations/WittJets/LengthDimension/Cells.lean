module

public import AbcConjecture.Foundations.WittJets.LengthDimension.CornerNormalLaw
public import AbcConjecture.Foundations.WittJets.Definitions.WittAction
import AbcConjecture.Foundations.WittJets.ExactJets.Gradings
import AbcConjecture.Foundations.Preliminaries.Filtrations.CellSigmaAlgebra
import AbcConjecture.Foundations.HadamardValuedLattices.LevelFunctions.LevelSets

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary
open FiniteLengthSystem PP
open HCone AbcFoundations.JetTheory
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ} {ζ : Heights.Comb W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → NameSampleSpace → ZMod (p ^ n)}

def frG (z : σ → ℤ) (E : σ × Bool → NameSampleSpace → ZMod (p ^ n)) : σ × Bool → NameSampleSpace → ZMod (p ^ n)
  | (β, false) => E (β, false) + (z β : ZMod (p ^ n)) • E (β, true)
  | (β, true) => E (β, true)
def wtG (n : ℕ) (j : σ → ℕ) (s t : σ → ℝ≥0) : (σ × Bool) × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = j q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def conePoint₂ (ζ : Heights.Comb W n) (j : σ → ℕ) (E : σ × Bool → NameSampleSpace → ZMod (p ^ n)) (z : σ → ℤ) (s t : σ → ℝ≥0) : W.M.F :=
  ζ (frG z E) (wtG n j s t)
private theorem conePoint_def (z : σ → ℤ) (s t : σ → ℝ≥0) : conePoint₂ ζ j E z s t = ζ (frG z E) (wtG n j s t) := rfl

structure Dat (ζ : Heights.Comb W n) (κ : ℝ) (j : σ → ℕ) (E : σ × Bool → NameSampleSpace → ZMod (p ^ n)) where
  ex : Exact ζ κ
  lt : ∀ β, j β < n
  unif : Unif fun ω α => E α ω
  b : Blocks ζ κ j E

theorem opp_zeta_ln_hyp {m : ℕ} {Ω : FiniteLengthSystem.{0} (Kb p)} (X : ExactModuleSystem m Ω κ) : Fil.Opp (X.ζ (ln (eA 1) (m + 1))) (X.ζ (hyp 1 1)) :=
  line_top (p := p) (eA 1) ▸ (X.laws.toExactModuleModularLaw.comm_frame 1).opp 1

section Plane
variable {m : ℕ}
private theorem isAdmissibleModule_span_singleton (v : AA p m) : IsAdmissibleModule (.span _ {v} : Sm p m) := .inl (Submodule.fg_span_singleton v)
private theorem isAdmissibleModule_hyp (l : ℕ) : IsAdmissibleModule (hyp 1 l : Sm p m) := .inr (cof_hyp 1 l)
private theorem eA_mem_hyp_of_ne {l l' : ℕ} (ne : l ≠ l') : eA l ∈ (hyp 1 l' : Sm p m) :=
  Submodule.subset_span ⟨l, ne, rfl⟩
private theorem isCompl_plane (w : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {eA 0 + w • eA 1} : Sm p m) (hyp 1 0) := by
  obtain ⟨g, zero, off, -⟩ := exists_slopeSubmodule_eq_diag (1 : FinitaryGLZModPow p m) w
  have same : hyp g 0 = hyp 1 0 := congrArg (Submodule.span _) (Set.image_congr off)
  have := isCompl_hyp g 0
  rwa [zero, same] at this
end Plane

namespace Dat
variable (d : Dat ζ κ j E)
def lw (β : σ) (z : ZMod (p ^ (j β + 1))) : Lvl W.M := ((d.b.X β).plane z).map (d.b.lg β)
def lx (β : σ) : Lvl W.M := Lvl.map (d.b.lg β) ⟨_, _, opp_zeta_ln_hyp (d.b.X β)⟩
structure IsCells (C : CellAlg (Lv σ) (W.M.Sub Unit)) : Prop where
  z_up : ∀ β a, C.cell {ω | a ≤ (ω β).1} = (d.lw β 0).up.step a
  z_dn : ∀ β a, C.cell {ω | a ≤ -(ω β).1} = (d.lw β 0).dn.step a
  x_up : ∀ β a, C.cell {ω | a ≤ (ω β).2} = (d.lx β).up.step a
  x_dn : ∀ β a, C.cell {ω | a ≤ -(ω β).2} = (d.lx β).dn.step a
  keeps : ∀ S, (∀ β, (d.lw β 0).KeepsSub S ∧ (d.lx β).KeepsSub S) → C.KeepsSub S

private abbrev Z (β : σ) (N : Sm p (j β)) : W.M.F := homFiltration (d.b.lg β) ((d.b.X β).ζ N)

private theorem lw_up (β : σ) (w : ZMod (p ^ (j β + 1))) :
    (d.lw β w).up = d.Z β (.span _ {eA 0 + w • eA 1}) := by
  rw [← line_top]
  exact congrArg (homFiltration (d.b.lg β)) ((d.b.X β).plane_up w)
private theorem lw_zero_up_eq_span (β : σ) : (d.lw β 0).up = d.Z β (.span _ {eA 0}) := by
  rw [lw_up, zero_smul, add_zero]
private theorem lw_dn_eq_hyp (β : σ) (w : ZMod (p ^ (j β + 1))) : (d.lw β w).dn = d.Z β (hyp 1 0) := rfl
private theorem lx_up_eq_span (β : σ) : (d.lx β).up = d.Z β (.span _ {eA 1}) := by
  rw [← line_top]
  rfl
private theorem lx_dn_eq_hyp (β : σ) : (d.lx β).dn = d.Z β (hyp 1 1) := rfl

private theorem keeps_Z {β : σ} {A A' N : Sm p (j β)} (o : Fil.Opp ((d.b.X β).ζ A) ((d.b.X β).ζ A'))
    (h : Fil.Keeps ((d.b.X β).ζ A) ((d.b.X β).ζ A') ((d.b.X β).ζ N)) :
    Fil.Keeps (d.Z β A) (d.Z β A') (d.Z β N) := by
  refine ((FiniteLengthSystem.opp_mapFiltration _ _ o).keeps_iff _).2 ?_
  rw [FiniteLengthSystem.product_mapF, FiniteLengthSystem.product_mapF]
  exact (o.keeps_iff _).1 h

private theorem keeps_Z_ne {β β' : σ} (ne : β ≠ β') {A A' : Sm p (j β)} {N : Sm p (j β')} (hA : IsAdmissibleModule A)
    (hA' : IsAdmissibleModule A') (hN : IsAdmissibleModule N) (o : Fil.Opp (d.Z β A) (d.Z β A')) :
    Fil.Keeps (d.Z β A) (d.Z β A') (d.Z β' N) := by
  refine (o.keeps_iff _).2 ?_
  rw [d.b.orth β' β N A ne.symm hN hA, d.b.orth β' β N A' ne.symm hN hA', add_zero]

private theorem lw_keeps_of_ne {β β' : σ} (ne : β ≠ β') (w : ZMod (p ^ (j β + 1))) {N : Sm p (j β')} (hN : IsAdmissibleModule N) :
    (d.lw β w).Keeps (d.Z β' N) := by
  have o := (d.lw β w).opp
  rw [Lvl.Keeps, lw_up, lw_dn_eq_hyp] at *
  exact d.keeps_Z_ne ne (isAdmissibleModule_span_singleton _) (isAdmissibleModule_hyp 0) hN o

private theorem lw_keeps_of_le_hyp_or_mem (β : σ) (w : ZMod (p ^ (j β + 1))) {N : Sm p (j β)} (hN : IsAdmissibleModule N)
    (e : N ≤ hyp 1 0 ∨ eA 0 + w • eA 1 ∈ N) : (d.lw β w).Keeps (d.Z β N) := by
  have laws := (d.b.X β).laws.toExactModuleModularLaw
  have fg := Submodule.fg_span_singleton (R := ZMod (p ^ (j β + 1))) (eA 0 + w • eA 1 : AA p (j β))
  rw [Lvl.Keeps, lw_up, lw_dn_eq_hyp]
  refine d.keeps_Z (laws.opp (.inl fg) (isAdmissibleModule_hyp 0) (isCompl_plane w)) ?_
  rcases e with e | e
  · exact laws.keeps_of_le fg (cof_hyp 1 0) (isCompl_plane w) hN (.inr e)
  · exact laws.keeps_of_ge fg (cof_hyp 1 0) (isCompl_plane w) hN
      (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 e))

private theorem comm : Fil.Comm (fun α : σ × Bool => d.Z α.1 (.span _ {eA α.2.toNat}))
    fun α => d.Z α.1 (hyp 1 α.2.toNat) := by
  have frame := fun β => (d.b.X β).laws.toExactModuleModularLaw.comm_frame 1
  have opp := fun α : σ × Bool => FiniteLengthSystem.opp_mapFiltration _ (d.b.lg α.1 Unit) ((frame α.1).opp α.2.toNat)
  refine ⟨opp, fun ⟨β, b⟩ ⟨β', b'⟩ => ?_⟩
  rcases eq_or_ne β β' with rfl | ne
  · exact ((frame β).keeps b.toNat b'.toNat).imp (d.keeps_Z ((frame β).opp _)) (d.keeps_Z ((frame β).opp _))
  · exact ⟨d.keeps_Z_ne ne (isAdmissibleModule_span_singleton _) (isAdmissibleModule_hyp _) (isAdmissibleModule_span_singleton _) (opp (β, b)),
      d.keeps_Z_ne ne (isAdmissibleModule_span_singleton _) (isAdmissibleModule_hyp _) (isAdmissibleModule_hyp _) (opp (β, b))⟩

theorem exists_cells : ∃ C, d.IsCells C := by
  obtain ⟨C, coord, keeps⟩ := d.comm.exists_cells
  let π : (σ × Bool → ℝ) → Lv σ := fun x β => (x (β, false), x (β, true))
  have meas : Measurable π := by fun_prop
  refine ⟨C.comap π meas, fun β a => ?_, fun β a => (coord (β, false) a).2, fun β a => ?_,
    fun β a => (coord (β, true) a).2, fun S hS E hE => keeps S (fun ⟨β, b⟩ => ?_) _ (meas hE)⟩
  · exact d.lw_zero_up_eq_span β ▸ (coord (β, false) a).1
  · exact d.lx_up_eq_span β ▸ (coord (β, true) a).1
  · have kept := hS β
    rw [Lvl.KeepsSub, Lvl.KeepsSub, lw_zero_up_eq_span, lx_up_eq_span] at kept
    cases b
    exacts [kept.1, kept.2]
def C : CellAlg (Lv σ) (W.M.Sub Unit) := d.exists_cells.choose
theorem isCells : d.IsCells d.C := d.exists_cells.choose_spec

include d in
theorem unif_frG (z : σ → ℤ) : Unif fun ω α => frG z E α ω := by
  let shear : (σ → ℤ) → (σ × Bool → ZMod (p ^ n)) → σ × Bool → ZMod (p ^ n) := fun z x α =>
    if α.2 then x α else x α + z α.1 * x (α.1, true)
  have inv : ∀ z z' x, z + z' = 0 → shear z (shear z' x) = x := fun z z' x e => funext fun ⟨β, b⟩ => by
    have : (z β : ZMod (p ^ n)) + z' β = 0 := by rw [← Int.cast_add, ← Pi.add_apply, e, Pi.zero_apply, Int.cast_zero]
    cases b
    · simp only [shear, Bool.false_eq_true, ite_false, ite_true]
      linear_combination x (β, true) * this
    · simp [shear]
  let e : (σ × Bool → ZMod (p ^ n)) ≃ (σ × Bool → ZMod (p ^ n)) :=
    ⟨shear z, shear (-z), fun x => inv _ _ x (neg_add_cancel z), fun x => inv _ _ x (add_neg_cancel z)⟩
  convert d.unif.comp (balanced_equiv e) using 1
  ext ω ⟨β, b⟩
  cases b <;> simp [frG, e, shear]

private theorem conePoint_eq_zeta_single_variable (z : σ → ℤ) (β : σ) (b : Bool) {s t : σ → ℝ≥0}
    (e : ∀ α : σ × Bool, (if α.2 then t α.1 else s α.1) = if α = (β, b) then 1 else 0) :
    conePoint₂ ζ j E z s t = ζ (fun _ : Unit => frG z E (β, b)) (Pi.single ((), ⟨j β, d.lt β⟩) 1) := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  let i : Unit ↪ σ × Bool := ⟨fun _ => (β, b), fun _ _ _ => rfl⟩
  rw [conePoint_def, zeta.sub _ i _ (d.unif_frG z) fun q hq => ?_]
  · refine congrArg _ (funext fun ⟨⟨⟩, k⟩ => ?_)
    change wtG n j s t ((β, b), k) = _
    rw [wtG, e, ite_eq_left rfl]
    simp only [Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, true_and]
  · have ne : q.1 ≠ (β, b) := fun h => hq ⟨(), h.symm⟩
    simp only [wtG, e, ite_eq_right ne, ite_self]

theorem conePoint_single_zero (z : σ → ℤ) (β : σ) : conePoint₂ ζ j E z (Pi.single β 1) 0 = (d.lw β (z β)).up := by
  have line := d.b.lineZ β (z β) ⟨j β, d.lt β⟩ le_rfl
  rw [red_eq_cast (d.lt β), map_intCast, line_top] at line
  rw [d.conePoint_eq_zeta_single_variable z β false fun ⟨β', b⟩ => by cases b <;> simp [Pi.single_apply], lw_up]
  exact line.symm
theorem conePoint_zero_single (z : σ → ℤ) (β : σ) : conePoint₂ ζ j E z 0 (Pi.single β 1) = (d.lx β).up := by
  rw [d.conePoint_eq_zeta_single_variable z β true fun ⟨β', b⟩ => by cases b <;> simp [Pi.single_apply]]
  exact (d.b.lineX β ⟨j β, d.lt β⟩ le_rfl).symm
include d in
theorem conePoint_add (z : σ → ℤ) (s t s' t' : σ → ℝ≥0) :
    conePoint₂ ζ j E z (s + s') (t + t') = conePoint₂ ζ j E z s t ⊞₂ conePoint₂ ζ j E z s' t' := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [conePoint_def, conePoint_def, conePoint_def, ← zeta.add _ _ _ (d.unif_frG z)]
  refine congrArg _ (funext fun q => ?_)
  simp only [wtG, Pi.add_apply]
  split_ifs <;> simp
include d in
private theorem conePoint_smul (z : σ → ℤ) (c : ℝ≥0) (s t : σ → ℝ≥0) :
    conePoint₂ ζ j E z (c • s) (c • t) = c • conePoint₂ ζ j E z s t := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [conePoint_def, conePoint_def, ← zeta.smul _ _ _ (d.unif_frG z)]
  refine congrArg _ (funext fun q => ?_)
  simp only [wtG, Pi.smul_apply]
  split_ifs <;> simp

private theorem conePoint_induction (z : σ → ℤ) {P : (σ → ℝ≥0) → (σ → ℝ≥0) → W.M.F → Prop} (zero : P 0 0 0)
    (add : ∀ s t y s' t' y', P s t y → P s' t' y' → P (s + s') (t + t') (y ⊞₂ y'))
    (left : ∀ β c, P (Pi.single β c) 0 (c • (d.lw β (z β)).up))
    (right : ∀ β c, P 0 (Pi.single β c) (c • (d.lx β).up)) (s t : σ → ℝ≥0) : P s t (conePoint₂ ζ j E z s t) := by
  have origin : conePoint₂ ζ j E z 0 0 = 0 := by simpa using d.conePoint_smul z 0 0 0
  have sum : ∀ s t s' t', P s t (conePoint₂ ζ j E z s t) → P s' t' (conePoint₂ ζ j E z s' t') →
      P (s + s') (t + t') (conePoint₂ ζ j E z (s + s') (t + t')) := fun s t s' t' h h' =>
    d.conePoint_add z s t s' t' ▸ add _ _ _ _ _ _ h h'
  have left' : P s 0 (conePoint₂ ζ j E z s 0) := by
    induction s using Pi.single_induction with
    | zero => rwa [origin]
    | add s s' h h' => simpa only [add_zero] using sum _ _ _ _ h h'
    | single β c =>
      have := left β c
      rwa [← d.conePoint_single_zero z β, ← d.conePoint_smul, _root_.smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
  have right' : P 0 t (conePoint₂ ζ j E z 0 t) := by
    induction t using Pi.single_induction with
    | zero => rwa [origin]
    | add t t' h h' => simpa only [add_zero] using sum _ _ _ _ h h'
    | single β c =>
      have := right β c
      rwa [← d.conePoint_zero_single z β, ← d.conePoint_smul, _root_.smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
  simpa only [add_zero, zero_add] using sum _ _ _ _ left' right'

theorem keeps_off (β : σ) (w : ZMod (p ^ (j β + 1))) (z : σ → ℤ) {s t : σ → ℝ≥0} (hs : s β = 0) :
    (d.lw β w).Keeps (conePoint₂ ζ j E z s t) := by
  have o := (d.lw β w).opp
  refine d.conePoint_induction z (P := fun s _ y => s β = 0 → (d.lw β w).Keeps y) (fun _ => o.keeps_const 0)
    (fun s _ _ s' _ _ h h' e => ?_) (fun β' c e => ?_) (fun β' c _ => o.keeps_smul ?_ c) s t hs
  · obtain ⟨e₁, e₂⟩ := add_eq_zero.1 e
    exact o.keeps_box (h e₁) (h' e₂)
  · rcases eq_or_ne β β' with rfl | ne
    · obtain rfl : c = 0 := by simpa using e
      rw [HCone.zero_smul]
      exact o.keeps_const 0
    · exact o.keeps_smul (d.lw_up β' _ ▸ d.lw_keeps_of_ne ne w (isAdmissibleModule_span_singleton _)) c
  · rw [lx_up_eq_span]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.lw_keeps_of_le_hyp_or_mem β w (isAdmissibleModule_span_singleton _)
        (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 (eA_mem_hyp_of_ne one_ne_zero)))
    · exact d.lw_keeps_of_ne ne w (isAdmissibleModule_span_singleton _)
theorem keeps_lw_of_ne {β β' : σ} (h : β ≠ β') (w w') :
    (d.lw β w).Keeps (d.lw β' w').up ∧ (d.lw β w).Keeps (d.lw β' w').dn :=
  ⟨d.lw_up β' w' ▸ d.lw_keeps_of_ne h w (isAdmissibleModule_span_singleton _), d.lw_keeps_of_ne h w (isAdmissibleModule_hyp 0)⟩

private theorem exists_lev : ∃ f g : σ → Lp ℝ 2 d.C.ν, ∀ β,
    ((f β =ᵐ[d.C.ν] fun ω => (ω β).1) ∧ d.C.lev (f β) = (d.lw β 0).up ∧ d.C.lev (-f β) = (d.lw β 0).dn) ∧
      (g β =ᵐ[d.C.ν] fun ω => (ω β).2) ∧ d.C.lev (g β) = (d.lx β).up ∧ d.C.lev (-g β) = (d.lx β).dn := by
  choose f hf using fun β => LevelFunctions.exists_lev_of_cells d.C (g := fun ω => (ω β).1) (by fun_prop)
    fun a => ⟨d.isCells.z_up β a, d.isCells.z_dn β a⟩
  choose g hg using fun β => LevelFunctions.exists_lev_of_cells d.C (g := fun ω => (ω β).2) (by fun_prop)
    fun a => ⟨d.isCells.x_up β a, d.isCells.x_dn β a⟩
  exact ⟨f, g, fun β => ⟨hf β, hg β⟩⟩

private theorem cell_vv_eq_step (β : σ) (a : ℝ) :
    d.C.cell {ω | a ≤ vv ω β} = (d.Z β (.span _ {eA 0} ⊔ .span _ {eA 1})).step a ∧
      d.C.cell {ω | a ≤ -vv ω β} = (d.Z β (hyp 1 0 ⊓ hyp 1 1)).step a := by
  obtain ⟨f, g, h⟩ := d.exists_lev
  obtain ⟨⟨ef, fu, fd⟩, eg, gu, gd⟩ := h β
  have laws := (d.b.X β).laws.toExactModuleModularLaw
  have meas : Measurable fun ω : Lv σ => vv ω β := (measurable_pi_apply β).comp measurable_levelCoord
  have e : ⇑(f β + g β) =ᵐ[d.C.ν] fun ω => vv ω β := (Lp.coeFn_add _ _).trans (ef.add eg)
  have le : (.span _ {eA 1} : Sm p (j β)) ≤ hyp 1 0 :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (eA_mem_hyp_of_ne one_ne_zero)
  have le' : (.span _ {eA 0} : Sm p (j β)) ≤ hyp 1 1 :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (eA_mem_hyp_of_ne zero_ne_one)
  constructor
  · rw [← d.C.lev_step _ meas e, d.C.lev_add, fu, gu, lw_zero_up_eq_span, lx_up_eq_span, ← FiniteLengthSystem.mapFiltration_box,
      laws.box_of_disjoint (isAdmissibleModule_span_singleton (eA 0)) (isAdmissibleModule_span_singleton _) ((isCompl_hyp 1 0).disjoint.mono_right le)]
  · rw [← d.C.lev_step _ meas.fun_neg ((Lp.coeFn_neg _).trans e.neg), neg_add, d.C.lev_add, fd, gd, lw_dn_eq_hyp, lx_dn_eq_hyp,
      ← FiniteLengthSystem.mapFiltration_box, laws.box_of_codisjoint (isAdmissibleModule_hyp 0) (isAdmissibleModule_hyp 1)
        ((isCompl_hyp 1 0).codisjoint.symm.mono_right le')]

theorem keeps_v (β : σ) (w : ZMod (p ^ (j β + 1))) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    (d.lw β w).KeepsSub (d.C.cell (vv ⁻¹' F)) := by
  have plane : ∀ β', IsAdmissibleModule (.span _ {eA 0} ⊔ .span _ {eA 1} : Sm p (j β')) := fun _ => (isAdmissibleModule_span_singleton _).sup (isAdmissibleModule_span_singleton _)
  have rest : ∀ β', IsAdmissibleModule (hyp 1 0 ⊓ hyp 1 1 : Sm p (j β')) := fun _ => (isAdmissibleModule_hyp 0).inf (isAdmissibleModule_hyp 1)
  refine (d.lw β w).opp.stepClass.cell_preimage_mem d.C measurable_levelCoord (fun β' a => ?_) (fun β' a => ?_) hF
  · rw [(d.cell_vv_eq_step β' a).1]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.lw_keeps_of_le_hyp_or_mem β w (plane β) (.inr (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
        (Submodule.smul_mem _ w (Submodule.mem_span_singleton_self _)))) a
    · exact d.lw_keeps_of_ne ne w (plane β') a
  · rw [(d.cell_vv_eq_step β' a).2]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.lw_keeps_of_le_hyp_or_mem β w (rest β) (.inl inf_le_left) a
    · exact d.lw_keeps_of_ne ne w (rest β') a
theorem y_zero (s t : σ → ℝ≥0) (c : ℝ) : (conePoint₂ ζ j E 0 s t).step c = d.C.cell {ω | c ≤ lin s t ω} := by
  obtain ⟨f, g, h⟩ := d.exists_lev
  have level : ∃ u : Lp ℝ 2 d.C.ν, u =ᵐ[d.C.ν] lin s t ∧ d.C.lev u = conePoint₂ ζ j E 0 s t := by
    refine d.conePoint_induction 0 (P := fun s t y => ∃ u : Lp ℝ 2 d.C.ν, u =ᵐ[d.C.ν] lin s t ∧ d.C.lev u = y)
      ⟨0, (Lp.coeFn_zero ..).trans (.of_forall fun ω => by simp [lin]), d.C.lev_zero⟩ ?_ (fun β c => ?_)
      (fun β c => ?_) s t
    · rintro s t _ s' t' _ ⟨u, eu, rfl⟩ ⟨u', eu', rfl⟩
      refine ⟨u + u', ((Lp.coeFn_add _ _).trans (eu.add eu')).trans (.of_forall fun ω => ?_), d.C.lev_add u u'⟩
      simp only [lin, Pi.add_apply, NNReal.coe_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun β _ => by ring
    · refine ⟨(c : ℝ) • f β, ?_, by rw [d.C.lev_smul, (h β).1.2.1, Pi.zero_apply, Int.cast_zero]⟩
      filter_upwards [Lp.coeFn_smul (c : ℝ) (f β), (h β).1.1] with ω e e'
      simp [e, e', lin, Pi.single_apply, apply_ite NNReal.toReal]
    · refine ⟨(c : ℝ) • g β, ?_, by rw [d.C.lev_smul, (h β).2.2.1]⟩
      filter_upwards [Lp.coeFn_smul (c : ℝ) (g β), (h β).2.1] with ω e e'
      simp [e, e', lin, Pi.single_apply, apply_ite NNReal.toReal]
  obtain ⟨u, eu, hu⟩ := level
  rw [← hu, d.C.lev_step u (measurable_lin s t) eu]

include d in
private theorem shear_one (z : σ → ℤ) (β : σ) (c : ℤ) {s t : σ → ℝ≥0} (h : s β ≤ t β) :
    conePoint₂ ζ j E (z + Pi.single β c) s t = conePoint₂ ζ j E z s t := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [conePoint_def, conePoint_def, ← zeta.shear (frG z E) _ (β, false) (β, true) 1 c (by simp) isUnit_one (d.unif_frG z) fun m => ?_]
  · refine congrArg (ζ · _) (funext fun ⟨β', b⟩ => funext fun ω => ?_)
    cases b
    · rcases eq_or_ne β' β with rfl | ne
      · simp [frG, add_mul, add_assoc]
      · simp [frG, ne]
    · simp [frG]
  · refine Finset.sum_le_sum fun i _ => ?_
    simp only [wtG, Bool.false_eq_true, ite_false, ite_true]
    split_ifs
    exacts [h, le_rfl, le_rfl]
include d in
theorem fix (z : σ → ℤ) {s t : σ → ℝ≥0} (h : s ≤ t) : conePoint₂ ζ j E z s t = conePoint₂ ζ j E 0 s t := by
  have shift : ∀ z', conePoint₂ ζ j E (z' + z) s t = conePoint₂ ζ j E z' s t := by
    induction z using Pi.single_induction with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => exact fun z' => by rw [← add_assoc, h₂, h₁]
    | single β c => exact fun z' => d.shear_one z' β c (h β)
  simpa using shift 0
include d in
theorem move (z : σ → ℤ) : ∃ g : W.M.Sub Unit ≃o W.M.Sub Unit, (∀ S, lg (g S) = lg S) ∧
    ∀ s t c, g ((conePoint₂ ζ j E 0 s t).step c) = (conePoint₂ ζ j E z s t).step c := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  obtain ⟨g, hg⟩ := conj' (d.unif_frG 0).1 (d.unif_frG z).1 (FiniteVariables.sameLaw_of_unif (d.unif_frG 0) (d.unif_frG z))
  have frame : (fun α => variableMap₂ g (frG 0 E α)) = frG z E := funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  refine ⟨(ofAct ⟨W.act, W.act_length⟩ g).1, W.act_length g Unit, fun s t c => ?_⟩
  rw [conePoint_def, conePoint_def, ← frame, ← zeta.equi _ _ g (d.unif_frG 0)]
  rfl
end Dat

end AbcFoundations.WittJets.AutomorphicFormDictionary
