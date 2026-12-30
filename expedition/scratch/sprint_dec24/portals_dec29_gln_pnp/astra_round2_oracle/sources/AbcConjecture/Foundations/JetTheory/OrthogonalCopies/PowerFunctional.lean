module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.StepAdditivity
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthPower
public import AbcConjecture.Foundations.HadamardValuedLattices.GeneratedSystems

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone FiniteLengthSystem PP PP.Sub
variable {R : Type} [CommRing R] {M : FiniteLengthSystem.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem length_pow₂ (X : M.Sub Unit) : lg (M := M) (X.pow ι) = Fintype.card ι * lg X := by
  rw [lg, ← pow_bot (ι := ι), M.rel_pow_pow, ENNReal.toReal_mul, ENNReal.toReal_natCast, lg]

theorem length_inf_pow_le (X : M.Sub Unit) (t : Matrix κ ι R) (A : M.Sub ι) :
    lg (M := M) (A ⊓ X.pow ι) ≤ lg (M := M) (A ⊓ comap t ⊥ ⊓ X.pow ι) + lg (M := M) (A.map t ⊓ X.pow κ) := by
  have h : lg (M := M) ((A ⊓ X.pow ι).map t) ≤ lg (M := M) (A.map t ⊓ X.pow κ) :=
    length_mono₂ ((map_inf_le t _ _).trans (inf_le_inf_left _ (map_pow_le t X)))
  rw [length_eq_map_add_ker t, inf_right_comm]
  linarith

theorem length_comap₂ (t : Matrix κ ι R) (B : M.Sub κ) :
    lg (M := M) (⊤ : M.Sub ι) + lg (M := M) (B ⊓ map t ⊤) = lg (M := M) (B.comap t) + lg (M := M) (map t ⊤) := by
  rw [length_eq_map_add_ker t (B.comap t), length_eq_map_add_ker t ⊤, map_comap, ← comap_inf, inf_bot_eq, top_inf_eq, inf_comm B]
  ring

theorem length_comap_inf_pow (X : M.Sub Unit) (t : Matrix κ ι R) (B : M.Sub κ) :
    lg (M := M) (⊤ ⊓ X.pow ι) + lg (M := M) (B ⊓ map t ⊤ ⊓ X.pow κ) ≤
      lg (M := M) (B.comap t ⊓ X.pow ι) + lg (M := M) (map t ⊤ ⊓ X.pow κ) := by
  have le : (X.pow ι).map t ≤ map t ⊤ ⊓ X.pow κ := le_inf (map_mono t le_top) (map_pow_le t X)
  have h₁ := ValLat.val_inf_sub_le (L := M.Sub κ) B le
  have h₂ := length_eq_map_add_ker (M := M) t (X.pow ι)
  have h₃ := length_eq_map_add_ker (M := M) t (X.pow ι ⊓ B.comap t)
  rw [map_inf_comap, inf_assoc, ← comap_inf, inf_bot_eq, inf_comm _ B] at h₃
  simp only [val_eq_length] at h₁
  rw [top_inf_eq, inf_assoc, inf_comm (B.comap t)]
  linarith

def fAt (x : M.F) (S : M.Sub ι) (a : ℝ) : ℝ :=
  lg (M := M) (S ⊓ (x.step a).pow ι) - if a ≤ 0 then lg S else 0
def fv (x : M.F) (S : M.Sub ι) : ℝ := ∫ a, fAt x S a

theorem powerFunctional_unit (x : M.F) (S : M.Sub Unit) : fv x S = ip (Fil.ind S) x := by
  simp only [fv, fAt, pow_unit, Fil.inner_ind_eq_integral₂, val_eq_length]

theorem fAt_of_isEmpty [IsEmpty ι] (x : M.F) (S : M.Sub ι) : fAt x S = 0 := by
  funext a
  simp [fAt, eq_of_isEmpty S ⊥, length_bot₂]

section Power
variable (M ι) [Nonempty ι]
theorem card_inv_ne : (Fintype.card ι : ℝ≥0)⁻¹ ≠ 0 := by simp
abbrev PowLat : Type := (M.rescale _ (card_inv_ne ι)).Sub ι
variable {M ι}
def toPowerLattice (S : M.Sub ι) : PowLat M ι := S
theorem val_toPowerLattice (S : M.Sub ι) : val (toPowerLattice S) = lg S / Fintype.card ι := by
  change ((((Fintype.card ι : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) * M.rel S ⊥).toReal = _
  rw [ENNReal.toReal_mul, lg, div_eq_inv_mul]
  simp
variable (ι)
def powHom : M.Sub Unit →o PowLat M ι := ⟨fun U => U.pow ι, fun _ _ h => pow_mono h⟩
theorem val_powHom (U : M.Sub Unit) : val (powHom ι U) = val U := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by simp
  rw [val_eq_length U, ← mul_div_cancel_left₀ (lg U) this, ← length_pow₂, ← val_toPowerLattice]
  rfl
theorem powHom_top : powHom ι (⊤ : M.Sub Unit) = ⊤ := pow_top
def powerFiltration₂ (x : M.F) : Fil (PowLat M ι) := Fil.mapVal (powHom ι) (val_powHom ι) (powHom_top ι) x
theorem dist_powerFiltration (x y : M.F) : dist (powerFiltration₂ ι x) (powerFiltration₂ ι y) = dist x y :=
  Fil.dist_mapVal _ _ _ (fun U V => pow_inf U V) x y
theorem norm_powerFiltration (x : M.F) : nrm (powerFiltration₂ ι x) = nrm x := (Fil.inner_le_mapVal _ _ _ x x).2
theorem powerFiltration_box (x y : M.F) : powerFiltration₂ ι (x ⊞₂ y) = powerFiltration₂ ι x ⊞₂ powerFiltration₂ ι y :=
  Fil.mapVal_box _ _ _ x y (by
    rw [ip, ip, ← norm_powerFiltration ι x, ← norm_powerFiltration ι y, ← dist_powerFiltration ι x y]; rfl)
variable {ι}
theorem fAt_eq (x : M.F) (S : M.Sub ι) (a : ℝ) : fAt x S a = Fintype.card ι *
    (val (toPowerLattice S ⊓ (powerFiltration₂ ι x).step a) - if a ≤ 0 then val (toPowerLattice S) else 0) := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by simp
  have e : val (toPowerLattice S ⊓ (powerFiltration₂ ι x).step a) = lg (M := M) (S ⊓ (x.step a).pow ι) / Fintype.card ι :=
    val_toPowerLattice (M := M) (S ⊓ (x.step a).pow ι)
  rw [e, val_toPowerLattice, fAt, mul_sub, mul_ite, mul_div_cancel₀ _ this, mul_div_cancel₀ _ this, mul_zero]
theorem powerFunctional_eq (x : M.F) (S : M.Sub ι) : fv x S = Fintype.card ι * ip (Fil.ind (toPowerLattice S)) (powerFiltration₂ ι x) := by
  simp only [fv, fAt_eq, integral_const_mul, Fil.inner_ind_eq_integral₂]
end Power

theorem integrable_fAt (x : M.F) (S : M.Sub ι) : Integrable (fAt x S) := by
  cases isEmpty_or_nonempty ι
  · rw [fAt_of_isEmpty]; exact integrable_zero _ _ _
  · exact funext (fAt_eq x S) ▸ (Fil.integrable_val_inf_step _ _).const_mul _

theorem powerFunctional_add_le_box (x y : M.F) (S : M.Sub ι) : fv x S + fv y S ≤ fv (x ⊞₂ y) S := by
  cases isEmpty_or_nonempty ι
  · simp [fv, fAt_of_isEmpty]
  · rw [powerFunctional_eq, powerFunctional_eq, powerFunctional_eq, powerFiltration_box, ← mul_add]
    exact mul_le_mul_of_nonneg_left (coneInner_box_superadditive _ _ _) (Nat.cast_nonneg _)

theorem exists_powerFunctional_le (S : M.Sub ι) : ∃ C, 0 ≤ C ∧ ∀ x : M.F, fv x S ≤ C * nrm x := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, le_rfl, fun x => by simp [fv, fAt_of_isEmpty]⟩
  · refine ⟨Fintype.card ι * nrm (Fil.ind (toPowerLattice S)), mul_nonneg (Nat.cast_nonneg _) (nrm_nonneg _),
      fun x => ?_⟩
    rw [powerFunctional_eq, mul_assoc, ← norm_powerFiltration ι x]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_coneInner_le _ _)) (Nat.cast_nonneg _)

theorem powerFunctional_ind_addConst (U : M.Sub Unit) (c : ℝ) (S : M.Sub ι) :
    fv ((Fil.ind U).addConst c) S = lg (M := M) (S ⊓ U.pow ι) + c * lg S := by
  cases isEmpty_or_nonempty ι
  · simp [fv, fAt_of_isEmpty, eq_of_isEmpty S ⊥, length_bot₂]
  · have : (Fintype.card ι : ℝ) ≠ 0 := by simp
    have e : powerFiltration₂ ι ((Fil.ind U).addConst c) = (Fil.ind (powHom ι U)).addConst c := by
      rw [← Fil.mapVal_ind _ (val_powHom ι) (powHom_top ι)]; rfl
    have e' : val (toPowerLattice S ⊓ powHom ι U) = lg (M := M) (S ⊓ U.pow ι) / Fintype.card ι :=
      val_toPowerLattice (M := M) (S ⊓ U.pow ι)
    rw [powerFunctional_eq, e, Fil.inner_addConst_right, Fil.inner_indicator_indicator₂, Fil.mean_ind, e', val_toPowerLattice]
    field_simp

theorem powerFunctional_top (x : M.F) : fv x (⊤ : M.Sub ι) = Fintype.card ι * x.mean := by
  have e : ∀ a, fAt x (⊤ : M.Sub ι) a = Fintype.card ι * fAt x (⊤ : M.Sub Unit) a := fun a => by
    simp only [fAt, top_inf_eq, length_pow₂, length_top_eq, Fintype.card_unit]
    split_ifs <;> ring
  rw [fv, funext e, integral_const_mul, ← fv, powerFunctional_unit, Fil.ind_top, Fil.inner_const_left, one_mul]

theorem powerFunctional_bot (x : M.F) : fv x (⊥ : M.Sub ι) = 0 := by simp [fv, fAt, length_bot₂]

theorem powerFunctional_add_le {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄] {x : M.F}
    {A : M.Sub ι₁} {B : M.Sub ι₂} {C : M.Sub ι₃} {D : M.Sub ι₄}
    (h : ∀ X : M.Sub Unit, lg (M := M) (A ⊓ X.pow _) + lg (M := M) (B ⊓ X.pow _) ≤
      lg (M := M) (C ⊓ X.pow _) + lg (M := M) (D ⊓ X.pow _)) (e : lg A + lg B = lg C + lg D) :
    fv x A + fv x B ≤ fv x C + fv x D := by
  rw [fv, fv, fv, fv, ← integral_add (integrable_fAt _ _) (integrable_fAt _ _),
    ← integral_add (integrable_fAt _ _) (integrable_fAt _ _)]
  refine integral_mono ((integrable_fAt _ _).add (integrable_fAt _ _))
    ((integrable_fAt _ _).add (integrable_fAt _ _)) fun a => ?_
  have := h (x.step a)
  simp only [fAt]
  split_ifs <;> linarith

theorem powerFunctional_supermodular (x : M.F) (A B : M.Sub ι) : fv x A + fv x B ≤ fv x (A ⊔ B) + fv x (A ⊓ B) :=
  powerFunctional_add_le (fun X => by
    simpa only [inf_comm (X.pow ι), val_eq_length] using ValLat.val_inf_supermodular (L := M.Sub ι) (X.pow ι) A B)
    (length_modular₂ A B).symm

theorem powerFunctional_le_ker_add_map (x : M.F) (t : Matrix κ ι R) (A : M.Sub ι) :
    fv x A ≤ fv x (A ⊓ comap t ⊥ : M.Sub ι) + fv x (A.map t : M.Sub κ) := by
  have := powerFunctional_add_le (x := x) (A := A) (B := (⊥ : M.Sub ι)) (C := A ⊓ comap t ⊥) (D := A.map t)
    (fun X => by simpa [length_bot₂] using length_inf_pow_le X t A) (by rw [length_bot₂, length_eq_map_add_ker t A]; ring)
  rwa [powerFunctional_bot, add_zero] at this

theorem powerFunctional_comap (x : M.F) (t : Matrix κ ι R) (B : M.Sub κ) : fv x (⊤ : M.Sub ι) + fv x (B ⊓ map t ⊤ : M.Sub κ) ≤
    fv x (B.comap t : M.Sub ι) + fv x (map t ⊤ : M.Sub κ) :=
  powerFunctional_add_le (fun X => length_comap_inf_pow X t B) (length_comap₂ t B)

theorem powerFunctional_word_eq_zero {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.mean = 0)
    (le : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), Word 𝒰 ι S → fv x S ≤ 0) (gen : ∀ U ∈ 𝒰, fv x U = 0)
    {S : M.Sub ι} (hS : Word 𝒰 ι S) : fv x S = 0 := by
  have top : ∀ (ι : Type) [Fintype ι], fv x (⊤ : M.Sub ι) = 0 := fun ι _ => by rw [powerFunctional_top, hm, mul_zero]
  have lat : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), Word 𝒰 ι A → Word 𝒰 ι B → fv x A = 0 → fv x B = 0 →
      fv x (A ⊔ B) = 0 ∧ fv x (A ⊓ B) = 0 := fun ι _ A B a b ha hb => by
    have h₁ := powerFunctional_supermodular x A B
    have h₂ := le _ _ (a.sup b)
    have h₃ := le _ _ (a.inf b)
    constructor <;> linarith
  have img : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι), Word 𝒰 ι A → fv x A = 0 →
      fv x (A.map t : M.Sub κ) = 0 := fun ι κ _ _ t A a ha => by
    have h₁ := powerFunctional_le_ker_add_map x t A
    have h₂ := le _ _ (a.inf ((Word.bot κ).comap t))
    have h₃ := le _ _ (a.map t)
    linarith
  induction hS with
  | gen h => exact gen _ h
  | bot => exact powerFunctional_bot x
  | inf a b ha hb => exact (lat _ _ _ a b ha hb).2
  | sup a b ha hb => exact (lat _ _ _ a b ha hb).1
  | map t a ha => exact img _ _ t _ a ha
  | @comap ι κ _ _ t B b hb =>
    have h₀ := img _ _ t ⊤ (.top ι) (top ι)
    have h₁ := powerFunctional_comap x t B
    have h₂ := (lat _ _ _ b ((Word.top ι).map t) hb h₀).2
    have h₃ := le _ _ (b.comap t)
    have h₄ := top ι
    linarith

theorem inner_eq_zero_of_words {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.mean = 0)
    (h : ∀ S, Word 𝒰 Unit S → fv x S = 0) {y : M.F} (hy : ∀ a, y.step a ∈ M.WordClosure 𝒰 Unit) : ip x y = 0 := by
  have step : ∀ a, ip (Fil.ind (y.step a)) x = 0 := fun a => by
    refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    have hn : 0 < nrm x + 1 := by linarith [nrm_nonneg x]
    obtain ⟨S, hS, near⟩ := hy a ((ε / (nrm x + 1)) ^ 2) (by positivity)
    have h₁ := abs_coneInner_sub_le x (Fil.ind (y.step a)) (Fil.ind S)
    rw [coneInner_comm x (Fil.ind S), ← powerFunctional_unit, h S hS, sub_zero, coneInner_comm] at h₁
    rw [← Fil.dist_ind_sq] at near
    have h₂ := (lt_div_iff₀ hn).1 (lt_of_pow_lt_pow_left₀ 2 (by positivity) near)
    nlinarith [dist_nonneg (x := Fil.ind (y.step a)) (y := Fil.ind S)]
  simp [coneInner_comm x, Fil.inner_eq_integral_steps₂ y, step, hm]

end AbcFoundations.JetTheory
