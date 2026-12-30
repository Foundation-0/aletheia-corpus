module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.IntegerGradings
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.GradingComplements
public import AbcConjecture.Foundations.Preliminaries.Filtrations.ParallelSets

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory

section Lattice
variable {L : Type*} [RkLat L]

def Near (x y : Fil L) (c : ℝ) : Prop := (∀ a, x.step a ≤ y.step (a - c)) ∧ ∀ a, y.step a ≤ x.step (a - c)

def ValuePreservingAut (L : Type*) [RkLat L] : Subgroup (L ≃o L) where
  carrier := {e | ∀ a, val (e a) = val a}
  mul_mem' {e f} he hf a := (he _).trans (hf a)
  one_mem' _ := rfl
  inv_mem' {e} he a := by rw [← he (e⁻¹ a)]; exact congrArg val (e.apply_symm_apply a)

instance : MulAction (ValuePreservingAut L) (Fil L) where
  smul e x := Fil.mapVal ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem ValuePreservingAut.smul_step (e : ValuePreservingAut L) (x : Fil L) (a : ℝ) : (e • x).step a = e.1 (x.step a) := rfl
theorem ValuePreservingAut.smul_box (e : ValuePreservingAut L) (x y : Fil L) : e • (x ⊞₂ y) = e • x ⊞₂ e • y :=
  Fil.mapVal_box_of_inf ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top e.1.map_inf x y
theorem ValuePreservingAut.inner_smul_smul₂ (e : ValuePreservingAut L) (x y : Fil L) : ip (e • x) (e • y) = ip x y :=
  Fil.product_mapVal ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top e.1.map_inf x y
theorem ValuePreservingAut.smul_ind (e : ValuePreservingAut L) (S : L) : e • Fil.ind S = Fil.ind (e.1 S) :=
  Fil.mapVal_ind ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top S
theorem ValuePreservingAut.keeps (e : ValuePreservingAut L) {x x' y : Fil L} (h : Fil.Keeps x x' y) :
    Fil.Keeps (e • x) (e • x') (e • y) := fun a => by
  have kept := h a
  rwa [Fil.KeepsSub, ← inner_smul_smul₂ e, ← inner_smul_smul₂ e (Fil.ind _) x', smul_ind] at kept

theorem box_step_shift {f : L → L} (mono : Monotone f) (sup : ∀ A : ℝ → L, f (⨆ a, A a) = ⨆ a, f (A a))
    {x y x' y' : Fil L} {c c' : ℝ} (h : ∀ a, f (x.step a) ≤ y.step (a - c))
    (h' : ∀ a, f (x'.step a) ≤ y'.step (a - c')) (a : ℝ) :
    f ((x ⊞₂ x').step a) ≤ (y ⊞₂ y').step (a - (c + c')) := by
  rw [Fil.box_step, Fil.box_step]
  refine le_iInf₂ fun b hb => ?_
  have lt : b + (c + c') ∈ Set.Iio a := lt_sub_iff_add_lt.1 hb
  refine (mono (iInf₂_le (b + (c + c')) lt)).trans ?_
  rw [sup]
  refine iSup_le fun t => le_iSup_of_le (t - c) ((mono.map_inf_le _ _).trans (inf_le_inf (h t) ?_))
  exact (h' _).trans_eq (congrArg y'.step (by ring))

namespace Near
variable {x y z x' y' : Fil L} {c c' : ℝ}
theorem refl (x : Fil L) (hc : 0 ≤ c) : Near x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩
theorem symm (h : Near x y c) : Near y x c := ⟨h.2, h.1⟩
theorem trans (h : Near x y c) (h' : Near y z c') : Near x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 _).trans_eq (by rw [sub_sub])),
    fun a => (h'.2 a).trans ((h.2 _).trans_eq (by rw [sub_sub, add_comm]))⟩
theorem mono (h : Near x y c) (hc : c ≤ c') : Near x y c' :=
  ⟨fun a => (h.1 a).trans (y.anti (sub_le_sub_left hc a)), fun a => (h.2 a).trans (x.anti (sub_le_sub_left hc a))⟩
theorem smul (e : ValuePreservingAut L) (h : Near x y c) : Near (e • x) (e • y) c :=
  ⟨fun a => e.1.monotone (h.1 a), fun a => e.1.monotone (h.2 a)⟩
theorem box (h : Near x y c) (h' : Near x' y' c') : Near (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  ⟨box_step_shift monotone_id (fun _ => rfl) h.1 h'.1, box_step_shift monotone_id (fun _ => rfl) h.2 h'.2⟩
theorem cancel {z' : Fil L} (hz : Fil.Opp z z') (hx : Fil.Keeps z z' x) (hy : Fil.Keeps z z' y)
    (h : Near (x ⊞₂ z) (y ⊞₂ z) c) : Near x y c := by
  have sum := h.box (refl z' le_rfl)
  rwa [hz.box_cancel hx, hz.box_cancel hy, add_zero] at sum
end Near

def Sim (p : ℕ) {ι : Type} (x y : ℕ → ι → Fil L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, Near (x D i) (y D i) (c / (p : ℝ) ^ D)

namespace Sim
variable {p : ℕ} {ι ι' : Type} {x y z x' y' : ℕ → ι → Fil L}
theorem refl (x : ℕ → ι → Fil L) : Sim p x x :=
  ⟨0, .of_forall fun D i => Near.refl (x D i) (zero_div _).ge⟩
theorem of_eq (h : ∀ D i, x D i = y D i) : Sim p x y := by
  obtain rfl : x = y := funext₂ h
  exact refl x
theorem symm (h : Sim p x y) : Sim p y x := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).symm
theorem trans (h : Sim p x y) (h' : Sim p y z) : Sim p x z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD' i
  exact add_div c c' _ ▸ (hD i).trans (hD' i)
theorem smul (e : ℕ → ι → ValuePreservingAut L) (h : Sim p x y) : Sim p (fun D i => e D i • x D i) fun D i => e D i • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).smul (e D i)
theorem box (h : Sim p x y) (h' : Sim p x' y') :
    Sim p (fun D i => x D i ⊞₂ x' D i) fun D i => y D i ⊞₂ y' D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD' i
  exact add_div c c' _ ▸ (hD i).box (hD' i)
theorem comp (h : Sim p x y) (f : ℕ → ι' → ι) : Sim p (fun D i => x D (f D i)) fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem of_cases {J : Type} [Finite J] (f : ι → J)
    (h : ∀ j, Sim p (fun D (i : {i // f i = j}) => x D i) fun D i => y D i) : Sim p x y := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨C, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩).mono ?_⟩
  exact div_le_div_of_nonneg_right (hC (Set.mem_range_self _)) (by positivity)
theorem cancel {z z' : Fil L} (hz : Fil.Opp z z') (hx : ∀ D i, Fil.Keeps z z' (x D i))
    (hy : ∀ D i, Fil.Keeps z z' (y D i)) (h : Sim p (fun D i => x D i ⊞₂ z) fun D i => y D i ⊞₂ z) : Sim p x y :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).cancel hz (hx D i) (hy D i)
end Sim
end Lattice

variable {K : Type} [Field K] {M M' : FiniteLengthSystem.{0} K}

abbrev End (M : FiniteLengthSystem.{0} K) := M.toPP.defEnd

def Shifts (φ : End M) (x y : M.F) (c : ℝ) : Prop := ∀ a, (x.step a).mapEnd φ ≤ y.step (a - c)

def ofUnit : (End M)ˣ →* ValuePreservingAut (M.Sub Unit) where
  toFun u := ⟨{ toFun := PP.Sub.mapEnd u.1, invFun := PP.Sub.mapEnd u⁻¹.1
                left_inv := PP.Sub.mapEnd_inv_mapEnd u, right_inv := PP.Sub.mapEnd_mapEnd_inv u
                map_rel_iff' := fun {a b} => ⟨fun h => (PP.Sub.mapEnd_inv_mapEnd u a).ge.trans
                  ((PP.Sub.mapEnd_mono u⁻¹.1 h).trans (PP.Sub.mapEnd_inv_mapEnd u b).le), PP.Sub.mapEnd_mono _⟩ },
    length_mapEnd_unit u⟩
  map_one' := Subtype.ext (OrderIso.ext (funext PP.Sub.mapEnd_one))
  map_mul' u v := Subtype.ext (OrderIso.ext (funext (PP.Sub.mapEnd_mul u.1 v.1)))
theorem ofUnit_step (u : (End M)ˣ) (x : M.F) (a : ℝ) : (ofUnit u • x).step a = (x.step a).mapEnd u.1 := rfl

section Act
variable {G : Type} [Group G] (b : FiniteLengthSystem.Act G M)
theorem act_inv_app (g : G) (S : M.Sub Unit) : (b.hom g⁻¹).app Unit ((b.hom g).app Unit S) = S := by
  rw [← b.mul, inv_mul_cancel, b.one]
def ofAct : G →* ValuePreservingAut (M.Sub Unit) where
  toFun g := ⟨{ toFun := (b.hom g).app Unit, invFun := (b.hom g⁻¹).app Unit
                left_inv := act_inv_app b g, right_inv := fun S => by rw [← b.mul, mul_inv_cancel, b.one]
                map_rel_iff' := (b.keepsLg g).le_iff }, b.lg g Unit⟩
  map_one' := Subtype.ext (OrderIso.ext (funext (b.one Unit)))
  map_mul' g h := Subtype.ext (OrderIso.ext (funext (b.mul g h Unit)))
end Act

def homEnd (Φ : M.toPP.Hom M'.toPP) : End M →ₐ[K] End M' := Φ.exists_mapEnd.choose
theorem app_mapEnd (Φ : M.toPP.Hom M'.toPP) (φ : End M) (S : M.Sub Unit) :
    Φ.app Unit (S.mapEnd φ) = (Φ.app Unit S).mapEnd (homEnd Φ φ) := Φ.exists_mapEnd.choose_spec.2.1 φ Unit S
abbrev homFiltration {Φ : M.toPP.Hom M'.toPP} (h : FiniteLengthSystem.PreservesLength Φ) (x : M.F) : M'.F := FiniteLengthSystem.mapFiltration₂ Φ (h Unit) x
theorem homFiltration_step {Φ : M.toPP.Hom M'.toPP} (h : FiniteLengthSystem.PreservesLength Φ) (x : M.F) (a : ℝ) :
    (homFiltration h x).step a = Φ.app Unit (x.step a) := rfl
theorem homFiltration_unit_smul {Φ : M.toPP.Hom M'.toPP} (h : FiniteLengthSystem.PreservesLength Φ) (u : (End M)ˣ) (x : M.F) :
    homFiltration h (ofUnit u • x) = ofUnit (Units.map (homEnd Φ).toMonoidHom u) • homFiltration h x :=
  Fil.ext (funext fun a => app_mapEnd Φ u.1 (x.step a))
theorem near_homFiltration {Φ : M.toPP.Hom M'.toPP} (h : FiniteLengthSystem.PreservesLength Φ) {x y : M.F} {c : ℝ} :
    Near (homFiltration h x) (homFiltration h y) c ↔ Near x y c :=
  and_congr (forall_congr' fun _ => h.le_iff) (forall_congr' fun _ => h.le_iff)
theorem shifts_homFiltration {Φ : M.toPP.Hom M'.toPP} (h : FiniteLengthSystem.PreservesLength Φ) {φ : End M} {x y : M.F} {c : ℝ} :
    Shifts (homEnd Φ φ) (homFiltration h x) (homFiltration h y) c ↔ Shifts φ x y c :=
  forall_congr' fun a => by rw [homFiltration_step, homFiltration_step, ← app_mapEnd, h.le_iff]
theorem ofAct_mul_ofUnit {G : Type} [Group G] (b : FiniteLengthSystem.Act G M) (g : G) (u : (End M)ˣ) :
    ofAct b g * ofUnit u = ofUnit (Units.map (homEnd (b.hom g)).toMonoidHom u) * ofAct b g :=
  Subtype.ext (OrderIso.ext (funext (app_mapEnd (b.hom g) u.1)))

namespace Shifts
variable {φ ψ : End M} {x y z x' y' : M.F} {c c' : ℝ}
theorem mono (h : Shifts φ x y c) (hc : c ≤ c') : Shifts φ x y c' := fun a => (h a).trans (y.anti (sub_le_sub_left hc a))
theorem of_stab (h : ∀ a, Stab φ (x.step a)) : Shifts φ x x 0 := fun a => by
  rw [sub_zero]
  exact h a
theorem mul (h : Shifts φ y z c) (h' : Shifts ψ x y c') : Shifts (φ * ψ) x z (c + c') := fun a => by
  rw [PP.Sub.mapEnd_mul, add_comm, ← sub_sub]
  exact (PP.Sub.mapEnd_mono φ (h' a)).trans (h _)
theorem zero : Shifts 0 x y c := fun _ => (PP.Sub.mapEnd_zero _).trans_le bot_le
theorem add (h : Shifts φ x y c) (h' : Shifts ψ x y c) : Shifts (φ + ψ) x y c :=
  fun a => (PP.Sub.mapEnd_add_le φ ψ _).trans (sup_le (h a) (h' a))
theorem smul (a : K) (h : Shifts φ x y c) : Shifts (a • φ) x y c :=
  fun t => (PP.Sub.mapEnd_smul_le a φ _).trans (h t)
theorem box (h : Shifts φ x y c) (h' : Shifts φ x' y' c') : Shifts φ (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  box_step_shift (L := M.Sub Unit) (fun _ _ => PP.Sub.mapEnd_mono φ) (FiniteLengthSystem.mapEnd_iSup φ) h h'
theorem near_left (h : Shifts φ y z c) (h' : Near x y c') : Shifts φ x z (c + c') := fun a => by
  rw [add_comm, ← sub_sub]
  exact (PP.Sub.mapEnd_mono φ (h'.1 a)).trans (h _)
theorem near_right (h : Shifts φ x y c) (h' : Near y z c') : Shifts φ x z (c + c') := fun a => by
  rw [← sub_sub]
  exact (h a).trans (h'.1 _)
theorem unit_left (u : (End M)ˣ) : Shifts φ (ofUnit u • x) y c ↔ Shifts (φ * u.1) x y c :=
  forall_congr' fun a => by rw [ofUnit_step, PP.Sub.mapEnd_mul]
theorem unit_right (u : (End M)ˣ) : Shifts φ x (ofUnit u • y) c ↔ Shifts (u⁻¹.1 * φ) x y c :=
  forall_congr' fun a => by
    rw [PP.Sub.mapEnd_mul]
    exact (ofUnit u).1.symm_apply_le.symm
theorem conj (h : Shifts φ x y c) {u : (End M)ˣ} (hu : Commute φ u.1) :
    Shifts φ (ofUnit u • x) (ofUnit u • y) c := by
  rwa [unit_left, unit_right, hu.eq, Units.inv_mul_cancel_left]
theorem cancel {z' : M.F} (hz : Fil.Opp z z') (hx : Fil.Keeps z z' x) (hy : Fil.Keeps z z' y)
    (hφ : ∀ a, Stab φ (z'.step a)) (h : Shifts φ (x ⊞₂ z) (y ⊞₂ z) c) : Shifts φ x y c := by
  have sum := h.box (of_stab hφ)
  rwa [hz.box_cancel hx, hz.box_cancel hy, add_zero] at sum
end Shifts
theorem near_unit_iff {u : (End M)ˣ} {x y : M.F} {c : ℝ} :
    Near (ofUnit u • x) y c ↔ Shifts u.1 x y c ∧ Shifts u⁻¹.1 y x c :=
  and_congr Iff.rfl (forall_congr' fun _ => (ofUnit u).1.symm_apply_le.symm)

end AbcFoundations.WittJets
