import AbcConjecture.NumberFields.AllDegrees.FieldExtension.Power.Flattening

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations PP

section Scale
variable {n : Type} [Fintype n] [Nonempty n]

theorem card_ne_zero_ennreal : (Fintype.card n : ℝ≥0∞) ≠ 0 := by
  simp [Fintype.card_ne_zero]

omit [Nonempty n] in
theorem card_ne_top_ennreal : (Fintype.card n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _

omit [Nonempty n] in
theorem div_card_eq_zero {a : ℝ≥0∞} : a / Fintype.card n = 0 ↔ a = 0 := by
  simp [ENNReal.div_eq_zero_iff]

theorem div_card_ne_top {a : ℝ≥0∞} : a / Fintype.card n ≠ ∞ ↔ a ≠ ∞ := by
  simp [ENNReal.div_eq_top, card_ne_zero_ennreal (n := n)]

theorem card_mul_div_card (a : ℝ≥0∞) : (Fintype.card n : ℝ≥0∞) * (a / Fintype.card n) = a :=
  ENNReal.mul_div_cancel card_ne_zero_ennreal card_ne_top_ennreal

theorem tendsto_div_card {α : Type} {l : Filter α} {f : α → ℝ≥0∞} :
    Tendsto (fun x => f x / Fintype.card n) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  constructor
  · intro h
    simpa [card_mul_div_card] using ENNReal.Tendsto.const_mul h (Or.inr (card_ne_top_ennreal (n := n)))
  · intro h
    simpa using ENNReal.Tendsto.div_const h (Or.inr (card_ne_zero_ennreal (n := n)))
end Scale

section Len
variable (N : Len.{0} ℤ) (n : Type) [Fintype n] [Nonempty n]

def powerRel {ι : Type} [Fintype ι] (A B : (N.toPP.power n).Sub ι) : ℝ≥0∞ :=
  N.rel (flat A) (flat B) / Fintype.card n

omit [Nonempty n] in
theorem isPreLen_powerRel : IsPreLen (N.toPP.power n) (powerRel N n) where
  rel_of_le h := by rw [powerRel, N.rel_of_le (flat.monotone h), ENNReal.zero_div]
  rel_inf A B := by rw [powerRel, powerRel, OrderIso.map_inf, N.rel_inf]
  rel_add h h' := by
    rw [powerRel, powerRel, powerRel, N.rel_add (flat.monotone h) (flat.monotone h'), ENNReal.add_div]
  rel_map t A B := by rw [powerRel, powerRel, OrderIso.map_sup, flat_map, flat_comap, N.rel_map]

def Len.power : Len.{0} ℤ where
  toPreLen := PreLen.of (N.toPP.power n) (powerRel N n) (isPreLen_powerRel N n)
  strict h := flat.le_iff_le.1 (N.strict (div_card_eq_zero.1 h))
  complete :=
    { up := fun A mono fin => by
        have fin' : (⨆ k, N.rel (flat (A k)) (flat (A 0))) ≠ ∞ :=
          (div_card_ne_top (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.up (fun k => flat (A k)) (flat.monotone.comp mono) fin'
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (flat.symm B)) (flat (A k)) / (Fintype.card n : ℝ≥0∞)) atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact tendsto_div_card.2 hB
      down := fun A anti fin => by
        have fin' : (⨆ k, N.rel (flat (A 0)) (flat (A k))) ≠ ∞ :=
          (div_card_ne_top (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.down (fun k => flat (A k)) (flat.monotone.comp_antitone anti) fin'
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (A k)) (flat (flat.symm B)) / (Fintype.card n : ℝ≥0∞)) atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact tendsto_div_card.2 hB }

theorem Len.power_rel {ι : Type} [Fintype ι] (A B : (N.toPP.power n).Sub ι) :
    (Len.power N n).rel A B = N.rel (flat A) (flat B) / Fintype.card n := rfl
end Len

section Equiv
variable (N : NormSys.{0} ℤ) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem NormSys.comap_selection_equiv_mem₂ (e : κ ≃ ι) {X : N.toPP.Sub κ} (hX : X ∈ N.L κ) :
    X.comap (sel ℤ e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (selection_symm_mul_selection₂ e)).2 X hX

theorem NormSys.shift_comap_selection_equiv (s : ℝ) (e : κ ≃ ι) (X : N.L κ) :
    (N.shift s ι ⟨_, NormSys.comap_selection_equiv_mem₂ N e X.2⟩).1 = (N.shift s κ X).1.comap (sel ℤ e) := by
  classical
  exact (N.shift_split s _ _ (selection_symm_mul_selection₂ e) X).2

theorem NormSys.shift_congr (s : ℝ) {X Y : N.toPP.Sub ι} (h : X = Y) (hX : X ∈ N.L ι) (hY : Y ∈ N.L ι) :
    (N.shift s ι ⟨X, hX⟩).1 = (N.shift s ι ⟨Y, hY⟩).1 := by
  subst h; rfl
end Equiv

section NormSys
variable (N : NormSys.{0} ℤ) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

def powerL (ι : Type) [Fintype ι] : Sublattice ((N.toPP.power n).Sub ι) where
  carrier := {A | flat A ∈ N.L (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (N.L _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (N.L _).infClosed hA hB

omit [DecidableEq n] [Nonempty n] in
theorem mem_powerL {ι : Type} [Fintype ι] {A : (N.toPP.power n).Sub ι} :
    A ∈ powerL N n ι ↔ flat A ∈ N.L (ι × n) := Iff.rfl

def flattenFiniteVolume (ι : Type) [Fintype ι] : powerL N n ι ≃o N.L (ι × n) where
  toFun A := ⟨flat A.1, A.2⟩
  invFun B := ⟨flat.symm B.1, by
    show flat (flat.symm B.1) ∈ N.L (ι × n)
    rw [OrderIso.apply_symm_apply]
    exact B.2⟩
  left_inv A := Subtype.ext (flat.symm_apply_apply A.1)
  right_inv B := Subtype.ext (flat.apply_symm_apply B.1)
  map_rel_iff' := flat.le_iff_le

def powerShift (s : ℝ) (ι : Type) [Fintype ι] : powerL N n ι ≃o powerL N n ι :=
  (flattenFiniteVolume N n ι).trans ((N.shift s (ι × n)).trans (flattenFiniteVolume N n ι).symm)

variable {N n}

omit [DecidableEq n] [Nonempty n] in
theorem flat_powerShift (s : ℝ) {ι : Type} [Fintype ι] (A : powerL N n ι) :
    flat (powerShift N n s ι A).1 = (N.shift s (ι × n) ⟨flat A.1, A.2⟩).1 :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem flattenFiniteVolume_powerShift (s : ℝ) {ι : Type} [Fintype ι] (A : powerL N n ι) :
    flattenFiniteVolume N n ι (powerShift N n s ι A) = N.shift s (ι × n) (flattenFiniteVolume N n ι A) :=
  (flattenFiniteVolume N n ι).apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem flat_pow_base (ι : Type) [Fintype ι] : flat ((powerBase n N.o).pow ι) = N.o.pow (ι × n) :=
  flat_pow_powerBase N.o

variable (N n) {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem powerL_o_mem (ι : Type) [Fintype ι] : (powerBase n N.o).pow ι ∈ powerL N n ι := by
  rw [mem_powerL, flat_pow_base]
  exact N.o_mem _

omit [DecidableEq n] in
theorem powerL_fin (A : (N.toPP.power n).Sub ι) (hA : A ∈ powerL N n ι) :
    powerRel N.toLen n A ((powerBase n N.o).pow ι) ≠ ∞ ∧ powerRel N.toLen n ((powerBase n N.o).pow ι) A ≠ ∞ := by
  rw [powerRel, powerRel, flat_pow_base, div_card_ne_top, div_card_ne_top]
  exact N.fin _ hA

omit [DecidableEq n] [Nonempty n] in
theorem powerL_inf_comap_mem (t : Matrix κ ι ℤ) (A : (N.toPP.power n).Sub ι) (hA : A ∈ powerL N n ι)
    (B : (N.toPP.power n).Sub κ) (hB : B ∈ powerL N n κ) : A ⊓ B.comap t ∈ powerL N n ι := by
  rw [mem_powerL, OrderIso.map_inf, flat_comap]
  exact N.inf_comap_mem _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem powerL_map_sup_mem (t : Matrix κ ι ℤ) (A : (N.toPP.power n).Sub ι) (hA : A ∈ powerL N n ι)
    (B : (N.toPP.power n).Sub κ) (hB : B ∈ powerL N n κ) : A.map t ⊔ B ∈ powerL N n κ := by
  rw [mem_powerL, OrderIso.map_sup, flat_map]
  exact N.map_sup_mem _ _ hA _ hB

omit [Nonempty n] in
theorem powerL_map_mem [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1) :
    (∀ A ∈ powerL N n ι, A.map t ∈ powerL N n κ) ∧ ∀ A ∈ powerL N n ι, A.comap s ∈ powerL N n κ := by
  refine ⟨fun A hA => ?_, fun A hA => ?_⟩
  · rw [mem_powerL, flat_map]
    exact (N.map_mem' _ _ (kronOne_mul_eq_one h)).1 _ hA
  · rw [mem_powerL, flat_comap]
    exact (N.map_mem' _ _ (kronOne_mul_eq_one h)).2 _ hA

omit [DecidableEq n] [Nonempty n] in
theorem powerL_oplus_mem (A : (N.toPP.power n).Sub ι) (hA : A ∈ powerL N n ι) (B : (N.toPP.power n).Sub κ)
    (hB : B ∈ powerL N n κ) : A.oplus B ∈ powerL N n (ι ⊕ κ) := by
  rw [mem_powerL, flat_oplus]
  exact NormSys.comap_selection_equiv_mem₂ N _ (N.oplus_mem' _ hA _ hB)

omit [DecidableEq n] in
theorem powerL_closed (A : ℕ → (N.toPP.power n).Sub ι) (B : (N.toPP.power n).Sub ι) (hA : ∀ k, A k ∈ powerL N n ι)
    (hB : Tendsto (fun k => powerRel N.toLen n (A k) B + powerRel N.toLen n B (A k)) atTop (𝓝 0)) :
    B ∈ powerL N n ι := by
  refine N.closed (fun k => flat (A k)) (flat B) hA ((tendsto_div_card (n := n)).1 ?_)
  simpa only [powerRel, ENNReal.add_div] using hB

omit [DecidableEq n] [Nonempty n] in
theorem powerShift_add (s t : ℝ) (ι : Type) [Fintype ι] (A : powerL N n ι) :
    powerShift N n (s + t) ι A = powerShift N n s ι (powerShift N n t ι A) :=
  (flattenFiniteVolume N n ι).injective <| by rw [flattenFiniteVolume_powerShift, flattenFiniteVolume_powerShift, flattenFiniteVolume_powerShift, N.shift_add]

omit [DecidableEq n] [Nonempty n] in
theorem powerShift_rel (s : ℝ) (ι : Type) [Fintype ι] (A B : powerL N n ι) :
    powerRel N.toLen n (powerShift N n s ι A).1 (powerShift N n s ι B).1 = powerRel N.toLen n A.1 B.1 := by
  rw [powerRel, powerRel, flat_powerShift, flat_powerShift, N.shift_rel]

omit [DecidableEq n] in
theorem powerShift_o (s : ℝ) (ι : Type) [Fintype ι] (hs : 0 ≤ s) :
    (powerBase n N.o).pow ι ≤ (powerShift N n s ι ⟨_, powerL_o_mem N n ι⟩).1 ∧
      powerRel N.toLen n (powerShift N n s ι ⟨_, powerL_o_mem N n ι⟩).1 ((powerBase n N.o).pow ι) =
        ENNReal.ofReal (s * Fintype.card ι) := by
  have e : (N.shift s (ι × n) ⟨flat ((powerBase n N.o).pow ι), powerL_o_mem N n ι⟩).1 =
      (N.shift s (ι × n) ⟨N.o.pow (ι × n), N.o_mem (ι × n)⟩).1 := NormSys.shift_congr N s (flat_pow_base ι) _ _
  refine ⟨flat.le_iff_le.1 ?_, ?_⟩
  · rw [flat_powerShift, e, flat_pow_base]
    exact (N.shift_o s (ι × n) hs).1
  · rw [powerRel, flat_powerShift, e, flat_pow_base, (N.shift_o s (ι × n) hs).2, Fintype.card_prod, Nat.cast_mul,
      ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel_right card_ne_zero_ennreal card_ne_top_ennreal]

omit [DecidableEq n] [Nonempty n] in
theorem powerShift_map (s : ℝ) (t : Matrix κ ι ℤ) (A : powerL N n ι) (B : powerL N n κ) :
    (powerShift N n s κ ⟨_, powerL_map_sup_mem N n t A.1 A.2 B.1 B.2⟩).1 =
      (powerShift N n s ι A).1.map t ⊔ (powerShift N n s κ B).1 := flat.injective <| by
  rw [flat_powerShift]
  refine (NormSys.shift_congr N s (by rw [OrderIso.map_sup, flat_map]) _
    (N.map_sup_mem (kronOne n t) _ A.2 _ B.2)).trans
    ((N.shift_map s (kronOne n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_sup, flat_map, flat_powerShift, flat_powerShift]

omit [DecidableEq n] [Nonempty n] in
theorem powerShift_comap (s : ℝ) (t : Matrix κ ι ℤ) (A : powerL N n ι) (B : powerL N n κ) :
    (powerShift N n s ι ⟨_, powerL_inf_comap_mem N n t A.1 A.2 B.1 B.2⟩).1 =
      (powerShift N n s ι A).1 ⊓ (powerShift N n s κ B).1.comap t := flat.injective <| by
  rw [flat_powerShift]
  refine (NormSys.shift_congr N s (by rw [OrderIso.map_inf, flat_comap]) _
    (N.inf_comap_mem (kronOne n t) _ A.2 _ B.2)).trans
    ((N.shift_comap s (kronOne n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_inf, flat_comap, flat_powerShift, flat_powerShift]

omit [Nonempty n] in
theorem powerShift_split (r : ℝ) [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1)
    (A : powerL N n ι) :
    (powerShift N n r κ ⟨_, (powerL_map_mem N n t s h).1 A.1 A.2⟩).1 = (powerShift N n r ι A).1.map t ∧
      (powerShift N n r κ ⟨_, (powerL_map_mem N n t s h).2 A.1 A.2⟩).1 = (powerShift N n r ι A).1.comap s := by
  have h' := kronOne_mul_eq_one (n := n) h
  refine ⟨flat.injective ?_, flat.injective ?_⟩
  · rw [flat_powerShift]
    refine (NormSys.shift_congr N r (flat_map t A.1) _ ((N.map_mem' _ _ h').1 _ A.2)).trans
      ((N.shift_split r _ _ h' ⟨flat A.1, A.2⟩).1.trans ?_)
    rw [flat_map, flat_powerShift]
  · rw [flat_powerShift]
    refine (NormSys.shift_congr N r (flat_comap s A.1) _ ((N.map_mem' _ _ h').2 _ A.2)).trans
      ((N.shift_split r _ _ h' ⟨flat A.1, A.2⟩).2.trans ?_)
    rw [flat_comap, flat_powerShift]

omit [DecidableEq n] [Nonempty n] in
theorem powerShift_oplus (r : ℝ) (A : powerL N n ι) (B : powerL N n κ) :
    (powerShift N n r (ι ⊕ κ) ⟨_, powerL_oplus_mem N n A.1 A.2 B.1 B.2⟩).1 =
      (powerShift N n r ι A).1.oplus (powerShift N n r κ B).1 := flat.injective <| by
  rw [flat_powerShift]
  refine (NormSys.shift_congr N r (flat_oplus A.1 B.1) _
    (NormSys.comap_selection_equiv_mem₂ N _ (N.oplus_mem' (flat A.1) A.2 (flat B.1) B.2))).trans
    ((NormSys.shift_comap_selection_equiv N r (Equiv.sumProdDistrib ι κ n).symm
      ⟨_, N.oplus_mem' (flat A.1) A.2 (flat B.1) B.2⟩).trans ?_)
  rw [N.shift_oplus r ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩, flat_oplus, flat_powerShift, flat_powerShift]

def NormSys.power : NormSys.{0} ℤ where
  toLen := Len.power N.toLen n
  o := powerBase n N.o
  L := powerL N n
  o_mem := powerL_o_mem N n
  fin := powerL_fin N n
  inf_comap_mem := powerL_inf_comap_mem N n
  map_sup_mem := powerL_map_sup_mem N n
  map_mem' := powerL_map_mem N n
  oplus_mem' := powerL_oplus_mem N n
  closed := powerL_closed N n
  shift := powerShift N n
  shift_add := powerShift_add N n
  shift_rel := powerShift_rel N n
  shift_o := powerShift_o N n
  shift_map := fun s {_ _} [_] [_] t A B => powerShift_map N n s t A B
  shift_comap := fun s {_ _} [_] [_] t A B => powerShift_comap N n s t A B
  shift_split := fun r {_ _} [_] [_] [_] t s h A => powerShift_split N n r t s h A
  shift_oplus := fun r {_ _} [_] [_] A B => powerShift_oplus N n r A B

end NormSys

end AbcNumberFields.DegreeFree
