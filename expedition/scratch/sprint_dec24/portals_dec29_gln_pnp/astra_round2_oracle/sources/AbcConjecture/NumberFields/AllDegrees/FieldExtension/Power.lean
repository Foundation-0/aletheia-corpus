import AbcConjecture.NumberFields.AllDegrees.FieldExtension.Power.NormSystem

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations PP

section Closed
variable (T : Closed) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

theorem Closed.comap_selection_equiv_mem {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {X : T.Sub κ}
    (hX : X ∈ T.C κ) : X.comap (sel ℤ e) ∈ T.C ι := by
  classical
  rw [← Sub.map_eq_comap (selection_symm_mul_selection₂ e) (by simpa using selection_symm_mul_selection₂ e.symm)]
  exact T.map_mem'' _ X hX

def powerC (ι : Type) [Fintype ι] : Sublattice ((T.toPP.power n).Sub ι) where
  carrier := {A | flat A ∈ T.C (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (T.C _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (T.C _).infClosed hA hB

def powerUniformizerPow (t : ℝ) {ι : Type} [Fintype ι] (A : (T.toPP.power n).Sub ι) : (T.toPP.power n).Sub ι :=
  flat.symm (T.pw t (flat A))

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem mem_powerC {A : (T.toPP.power n).Sub ι} : A ∈ powerC T n ι ↔ flat A ∈ T.C (ι × n) := Iff.rfl

omit [DecidableEq n] [Nonempty n] in
theorem flat_powerUniformizerPow (t : ℝ) (A : (T.toPP.power n).Sub ι) : flat (powerUniformizerPow T n t A) = T.pw t (flat A) :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem flat_powerUniformizerPow_base (t : ℝ) (ι : Type) [Fintype ι] :
    flat (powerUniformizerPow T n t ((powerBase n T.o).pow ι)) = T.pw t (T.o.pow (ι × n)) := by
  rw [flat_powerUniformizerPow, flat_pow_base]

omit [DecidableEq n] [Nonempty n] in
theorem powerC_L_le (ι : Type) [Fintype ι] : powerL T.toNormSys n ι ≤ powerC T n ι :=
  fun _ hA => T.L_le _ hA

omit [DecidableEq n] [Nonempty n] in
theorem powerC_bot_mem (ι : Type) [Fintype ι] : ⊥ ∈ powerC T n ι := by
  rw [mem_powerC, OrderIso.map_bot]
  exact T.bot_mem' _

omit [DecidableEq n] [Nonempty n] in
theorem powerC_map_mem (t : Matrix κ ι ℤ) (A : (T.toPP.power n).Sub ι) (hA : A ∈ powerC T n ι) :
    A.map t ∈ powerC T n κ := by
  rw [mem_powerC, flat_map]
  exact T.map_mem'' _ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem powerC_inf_comap (t : Matrix κ ι ℤ) (A : (T.toPP.power n).Sub ι) (hA : A ∈ powerC T n ι)
    (B : (T.toPP.power n).Sub κ) (hB : B ∈ powerC T n κ) : A ⊓ B.comap t ∈ powerC T n ι := by
  rw [mem_powerC, OrderIso.map_inf, flat_comap]
  exact T.inf_comap _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem powerC_oplus_mem (A : (T.toPP.power n).Sub ι) (hA : A ∈ powerC T n ι) (B : (T.toPP.power n).Sub κ)
    (hB : B ∈ powerC T n κ) : A.oplus B ∈ powerC T n (ι ⊕ κ) := by
  rw [mem_powerC, flat_oplus]
  exact Closed.comap_selection_equiv_mem T _ (T.oplus_mem'' _ hA _ hB)

omit [DecidableEq n] [Nonempty n] in
theorem powerUniformizerPow_mem (t : ℝ) (A : (T.toPP.power n).Sub ι) (hA : A ∈ powerC T n ι) :
    powerUniformizerPow T n t A ∈ powerC T n ι := by
  rw [mem_powerC, flat_powerUniformizerPow]
  exact T.power_mem_aux t _ hA

omit [DecidableEq n] [Nonempty n] in
theorem powerUniformizerPow_L (t : ℝ) (A : powerL T.toNormSys n ι) :
    powerUniformizerPow T n t A.1 = (powerShift T.toNormSys n (-t) ι A).1 := flat.injective <| by
  rw [flat_powerUniformizerPow, flat_powerShift]
  exact T.power_eq_shift t ⟨flat A.1, A.2⟩

omit [DecidableEq n] [Nonempty n] in
theorem powerUniformizerPow_le (t : ℝ) (ht : 0 ≤ t) (A : (T.toPP.power n).Sub ι) (hA : A ∈ powerC T n ι) :
    powerUniformizerPow T n t A ≤ A := by
  rw [← flat.le_iff_le, flat_powerUniformizerPow]
  exact T.powUniformizerLe t ht _ hA

omit [DecidableEq n] [Nonempty n] in
theorem powerUniformizerPow_window (t φ : ℝ) (A : (T.toPP.power n).Sub ι) (hA : A ∈ powerC T n ι) :
    powerUniformizerPow T n t A ⊔ powerUniformizerPow T n φ ((powerBase n T.o).pow ι) =
      powerUniformizerPow T n t (A ⊔ powerUniformizerPow T n (φ - t) ((powerBase n T.o).pow ι)) := flat.injective <| by
  rw [OrderIso.map_sup, flat_powerUniformizerPow, flat_powerUniformizerPow_base, flat_powerUniformizerPow, OrderIso.map_sup, flat_powerUniformizerPow_base]
  exact T.power_sup_power t φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem powerC_window_mem (φ : ℝ) (A : (T.toPP.power n).Sub ι) (hA : A ∈ powerC T n ι) :
    A ⊔ powerUniformizerPow T n φ ((powerBase n T.o).pow ι) ∈ powerL T.toNormSys n ι := by
  rw [mem_powerL, OrderIso.map_sup, flat_powerUniformizerPow_base]
  exact T.window_mem φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem powerRel_window (A : (T.toPP.power n).Sub ι) (hA : A ∈ powerC T n ι) (B : (T.toPP.power n).Sub ι)
    (hB : B ∈ powerC T n ι) : powerRel T.toLen n A B = ⨆ φ : ℕ, powerRel T.toLen n
      (A ⊔ B ⊔ powerUniformizerPow T n φ ((powerBase n T.o).pow ι)) (B ⊔ powerUniformizerPow T n φ ((powerBase n T.o).pow ι)) := by
  simp only [powerRel, OrderIso.map_sup, flat_powerUniformizerPow_base]
  rw [← ENNReal.iSup_div, T.rel_window _ hA _ hB]

omit [DecidableEq n] [Nonempty n] in
theorem powerC_limit (A : ℕ → (T.toPP.power n).Sub ι) (hA : ∀ k, A k ∈ powerL T.toNormSys n ι)
    (h : ∀ k, A k = A (k + 1) ⊔ powerUniformizerPow T n k ((powerBase n T.o).pow ι)) :
    ∃ B ∈ powerC T n ι, ∀ k : ℕ, B ⊔ powerUniformizerPow T n k ((powerBase n T.o).pow ι) = A k := by
  obtain ⟨B, hB, hk⟩ := T.limit (fun k => flat (A k)) hA fun k => by
    rw [h k, OrderIso.map_sup, flat_powerUniformizerPow_base]
  refine ⟨flat.symm B, by rw [mem_powerC, OrderIso.apply_symm_apply]; exact hB, fun k => flat.injective ?_⟩
  rw [OrderIso.map_sup, OrderIso.apply_symm_apply, flat_powerUniformizerPow_base]
  exact hk k

omit [DecidableEq n] in
theorem powerC_tails (A : (T.toPP.power n).Sub ι) (hA : A ∈ powerL T.toNormSys n ι) :
    Tendsto (fun φ : ℝ => powerRel T.toLen n A (powerUniformizerPow T n (-φ) ((powerBase n T.o).pow ι)) +
      powerRel T.toLen n (powerUniformizerPow T n φ ((powerBase n T.o).pow ι)) A) atTop (𝓝 0) := by
  simp only [powerRel, flat_powerUniformizerPow_base, ← ENNReal.add_div]
  exact (tendsto_div_card (n := n)).2 (T.tails _ hA)

def Closed.power : Closed where
  toNormSys := NormSys.power T.toNormSys n
  C := powerC T n
  L_le := powerC_L_le T n
  bot_mem' := powerC_bot_mem T n
  map_mem'' := fun {_ _} [_] [_] t A hA => powerC_map_mem T n t A hA
  inf_comap := fun {_ _} [_] [_] t A hA B hB => powerC_inf_comap T n t A hA B hB
  oplus_mem'' := fun {_ _} [_] [_] A hA B hB => powerC_oplus_mem T n A hA B hB
  pw := powerUniformizerPow T n
  power_mem_aux := fun t {_} [_] A hA => powerUniformizerPow_mem T n t A hA
  power_eq_shift := fun t {_} [_] A => powerUniformizerPow_L T n t A
  powUniformizerLe := fun t ht {_} [_] A hA => powerUniformizerPow_le T n t ht A hA
  power_sup_power := fun t φ {_} [_] A hA => powerUniformizerPow_window T n t φ A hA
  window_mem := fun φ {_} [_] A hA => powerC_window_mem T n φ A hA
  rel_window := fun {_} [_] A hA B hB => powerRel_window T n A hA B hB
  limit := fun {_} [_] A hA h => powerC_limit T n A hA h
  tails := fun {_} [_] A hA => powerC_tails T n A hA

def Closed.isPower : IsPower T (Closed.power T n) n where
  e _ _ := flat
  map t S := by rw [amplify_eq_kronOne]; exact flat_map t S
  comap t S := by rw [amplify_eq_kronOne]; exact flat_comap t S
  rel S S' := card_mul_div_card _
  o ι _ := flat_pow_base ι
  mem _ := Iff.rfl
  pw t _ _ S := flat_powerUniformizerPow T n t S
end Closed

theorem existsPower : ExistsPower := fun T n _ _ _ => ⟨Closed.power T n, ⟨Closed.isPower T n⟩⟩

end AbcNumberFields.DegreeFree
