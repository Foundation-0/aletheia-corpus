module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.FiniteSums
public import AbcConjecture.Foundations.JetTheory.DigitsAndCarries
public import AbcConjecture.Foundations.JetTheory.Order

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.GradedStructure
open HCone Hadamard

section Var
variable {Γ Δ Γ' Δ' : Type}
theorem funOf_comp (f : Γ → Δ) (Z : NameSampleSpace → Γ) : FunOf (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem funOf_fst (Z : NameSampleSpace → Γ) (Z' : NameSampleSpace → Δ) : FunOf Z (pair Z Z') := fun _ _ e => congrArg Prod.fst e
theorem funOf_snd (Z : NameSampleSpace → Γ) (Z' : NameSampleSpace → Δ) : FunOf Z' (pair Z Z') := fun _ _ e => congrArg Prod.snd e
variable [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
theorem unif_bij {E : NameSampleSpace → Γ} (h : Unif E) {f : Γ → Δ} (hf : Function.Bijective f) : Unif (f ∘ E) :=
  h.comp (balanced_equiv (Equiv.ofBijective f hf))
theorem unif_pair_map {E : NameSampleSpace → Γ} {E' : NameSampleSpace → Δ} (h : Unif (pair E E')) {f : Γ → Γ'} {f' : Δ → Δ'}
    (hf : Balanced f) (hf' : Balanced f') : Unif (pair (f ∘ E) (f' ∘ E')) :=
  let ⟨u, u', ind⟩ := unif_pair_iff.1 h
  unif_pair_iff.2 ⟨u.comp hf, u'.comp hf', ind.mono (funOf_comp f E) (funOf_comp f' E')⟩
theorem unif_add [AddCommGroup Γ] {E E' : NameSampleSpace → Γ} (h : Unif (pair E E')) :
    Unif (pair (fun ω => E ω + E' ω) E') :=
  let ⟨u, u', ind⟩ := unif_pair_iff.1 h
  let ⟨v, ind'⟩ := ind.shear u fun c => Equiv.addRight c
  unif_pair_iff.2 ⟨v, u', ind'⟩
theorem exists_is {E : NameSampleSpace → Γ} (h : Unif E) : ∃ B : Blk, B.GeneratesBlock E :=
  let ⟨_, _, ind⟩ := exists_indep Unit h.1
  (h.exists_blk ind.symm).imp fun _ hB => hB.1
end Var

variable {p : ℕ} [Fact p.Prime] {j : ℕ}
variable (p) in
def digitsAtPlaces (s : Finset ℕ) {q : ℕ} (E : NameSampleSpace → ZMod q) : NameSampleSpace → s → ZMod p := fun ω i => dig p i (E ω)

theorem eq_of_digit_eq {x y : ZMod (p ^ j)} (h : ∀ i < j, dig p i x = dig p i y) : x = y :=
  (bijective_digits j).1 (funext fun i => h i i.2)
theorem red_eq_red {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    red p i x = red p i y ↔ ∀ l < i, dig p l x = dig p l y :=
  ⟨fun e l hl => by rw [← digit_red hl hi, e, digit_red hl hi],
    fun e => eq_of_digit_eq fun l hl => by rw [digit_red hl hi, digit_red hl hi, e l hl]⟩
theorem div_eq_div {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    x.val / p ^ i = y.val / p ^ i ↔ ∀ l, i ≤ l → l < j → dig p l x = dig p l y := by
  have pos : ∀ n, 0 < p ^ n := fun n => pow_pos (Fact.out : p.Prime).pos n
  have high : ∀ (l : ℕ) (z : ZMod (p ^ j)), dig p (i + l) z = ((z.val / p ^ i / p ^ l : ℕ) : ZMod p) := fun l z => by
    rw [dig, Nat.div_div_eq_div_mul, pow_add]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have val : ∀ z : ZMod (p ^ (i + k)), ((z.val / p ^ i : ℕ) : ZMod (p ^ k)).val = z.val / p ^ i := fun z =>
    ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (pow_add p i k ▸ z.val_lt))
  refine ⟨fun e l hl _ => ?_, fun e => ?_⟩
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [high, high, e]
  · rw [← val x, ← val y]
    refine congrArg ZMod.val (eq_of_digit_eq fun l hl => ?_)
    rw [dig, dig, val, val, ← high, ← high, e _ (Nat.le_add_right i l) (by omega)]
theorem red_hiD' {n : ℕ} (h : j ≤ n) (x : ZMod (p ^ (n + 1))) :
    red p j (hiD p n x) = hiD p j (red p (j + 1) x) := eq_of_digit_eq fun i hi => by
  rw [digit_red hi h, digit_hiD, digit_hiD, digit_red (by omega) (by omega)]

variable {E : NameSampleSpace → ZMod (p ^ j)} {s t : Finset ℕ}
omit [Fact p.Prime] in
theorem funOf_digits_iff {Γ : Type} {Z : NameSampleSpace → Γ} : FunOf (digitsAtPlaces p s E) Z ↔
    ∀ ω ω', Z ω = Z ω' → ∀ i ∈ s, dig p i (E ω) = dig p i (E ω') :=
  forall₃_congr fun _ _ _ => funext_iff.trans Subtype.forall
omit [Fact p.Prime] in
theorem funOf_digits_of_forall {Γ : Type} {Z : NameSampleSpace → Γ}
    (h : ∀ ω ω', (∀ i ∈ s, dig p i (E ω) = dig p i (E ω')) → Z ω = Z ω') : FunOf Z (digitsAtPlaces p s E) :=
  fun ω ω' e => h ω ω' fun i hi => congrFun e ⟨i, hi⟩
omit [Fact p.Prime] in
theorem funOf_digits_mono (h : s ⊆ t) : FunOf (digitsAtPlaces p s E) (digitsAtPlaces p t E) :=
  funOf_digits_of_forall fun _ _ e => funext fun i => e i (h i.2)
omit [Fact p.Prime] in
theorem digit_funOf_digits {i : ℕ} (h : i ∈ s) : FunOf (dig p i ∘ E) (digitsAtPlaces p s E) := funOf_digits_of_forall fun _ _ e => e i h

theorem unif_digits (hE : Unif E) : Unif fun ω (i : Fin j) => (dig p i ∘ E) ω := unif_bij hE (bijective_digits j)
theorem uniform_digit (hE : Unif E) {i : ℕ} (hi : i < j) : Unif (dig p i ∘ E) := hE.comp (balanced_digit hi)
theorem unif_pair_digits_sdiff (hE : Unif E) (hs : s ⊆ Finset.range j) :
    Unif (pair (digitsAtPlaces p s E) (digitsAtPlaces p (Finset.range j \ s) E)) := by
  refine unif_bij hE (f := fun x => (fun i : s => dig p i x, fun i : ↥(Finset.range j \ s) => dig p i x)) ?_
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => eq_of_digit_eq fun i hi => ?_, ?_⟩
  · by_cases h : i ∈ s
    exacts [congrFun (congrArg Prod.fst e) ⟨i, h⟩, congrFun (congrArg Prod.snd e) ⟨i, by simp [h, hi]⟩]
  · simp only [ZMod.card, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [← pow_add, add_comm, Finset.card_sdiff_add_card_eq_card hs, Finset.card_range]
theorem indep_digits_of_disjoint (hE : Unif E) (hs : s ⊆ Finset.range j) (ht : t ⊆ Finset.range j) (hd : Disjoint s t) :
    Indep (digitsAtPlaces p s E) (digitsAtPlaces p t E) :=
  (unif_pair_iff.1 (unif_pair_digits_sdiff hE hs)).2.2.mono (fun _ _ e => e) (funOf_digits_mono (Finset.subset_sdiff.2 ⟨ht, hd.symm⟩))
theorem indep_digit_of_ne (hE : Unif E) {i l : ℕ} (hi : i < j) (hl : l < j) (h : i ≠ l) : Indep (dig p i ∘ E) (dig p l ∘ E) :=
  (indep_digits_of_disjoint hE (s := {i}) (t := {l}) (by simpa) (by simpa) (by simpa)).mono (digit_funOf_digits (by simp))
    (digit_funOf_digits (by simp))

variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K}
theorem varFiltration_reduction_eq_low_digits {i : ℕ} (hi : i ≤ j) : FZ W (red p i ∘ E) = FZ W (digitsAtPlaces p (Finset.range i) E) :=
  varFiltration_congr (funOf_digits_of_forall fun _ _ e => (red_eq_red hi).2 (by simpa using e))
    (funOf_digits_iff.2 fun _ _ e => by simpa using (red_eq_red hi).1 e)
theorem varFiltration_div_eq_high_digits {i : ℕ} (hi : i ≤ j) :
    FZ W (fun ω => (E ω).val / p ^ i) = FZ W (digitsAtPlaces p (Finset.range j \ Finset.range i) E) :=
  varFiltration_congr (funOf_digits_of_forall fun _ _ e => (div_eq_div hi).2 fun l h h' => e l (by simp [h, h']))
    (funOf_digits_iff.2 fun _ _ e l hl => (div_eq_div hi).1 e l (by simpa using (Finset.mem_sdiff.1 hl).2)
      (by simpa using (Finset.mem_sdiff.1 hl).1))
theorem FZ_digits_insert (hE : Unif E) {a : ℕ} (ha : a ∉ s) (hs : insert a s ⊆ Finset.range j) :
    FZ W (digitsAtPlaces p (insert a s) E) = FZ W (dig p a ∘ E) ⊞₂ FZ W (digitsAtPlaces p s E) := by
  obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
  have ind := (indep_digits_of_disjoint hE (s := {a}) (by simpa using ha') hs' (by simpa)).mono (digit_funOf_digits (i := a) (by simp))
    fun _ _ e => e
  rw [← (varFiltration_pair ind).1]
  refine varFiltration_congr (funOf_digits_iff.2 fun _ _ e i hi => ?_) (funOf_digits_of_forall fun _ _ e =>
    Prod.ext (e a (by simp)) (funext fun i => e i (by simp)))
  rcases Finset.mem_insert.1 hi with rfl | hi
  exacts [congrArg Prod.fst e, congrFun (congrArg Prod.snd e) ⟨i, hi⟩]
omit [Fact p.Prime] in
theorem FZ_digits_empty : FZ W (digitsAtPlaces p ∅ E) = 0 := by
  rw [← varFiltration_const (W := W) ()]
  exact varFiltration_congr (funOf_digits_iff.2 (by simp)) fun _ _ _ => rfl
theorem FZ_digits_mem_cone (hE : Unif E) {𝒦 : Set W.M.F} (h : IsCone 𝒦) (hd : ∀ i < j, FZ W (dig p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : FZ W (digitsAtPlaces p s E) ∈ 𝒦 := by
  induction s using Finset.induction_on with
  | empty => exact FZ_digits_empty (W := W) (E := E) ▸ h.zero
  | insert a s ha ih =>
    obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
    rw [FZ_digits_insert hE ha hs]
    exact h.box _ (hd a (by simpa using ha')) _ (ih hs')
theorem FZ_digits_eq_boxF (hE : Unif E) {𝒦 : Set W.M.F} (h : FlatCone 𝒦) (hd : ∀ i < j, FZ W (dig p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : FZ W (digitsAtPlaces p s E) = finsetBoxSum s fun i => FZ W (dig p i ∘ E) := by
  induction s using Finset.induction_on with
  | empty => exact FZ_digits_empty.trans (boxSum_empty _).symm
  | insert a s ha ih =>
    rw [FZ_digits_insert hE ha hs, ih (Finset.insert_subset_iff.1 hs).2,
      finsetBoxSum_insert h ha fun i hi => hd i (by simpa using hs hi)]
theorem FZ_eq_FZ_digits_range : FZ W E = FZ W (digitsAtPlaces p (Finset.range j) E) := by
  rw [← varFiltration_reduction_eq_low_digits le_rfl]
  exact congrArg _ (funext fun ω => (red_self _).symm)
theorem exists_block_split_digits (hE : Unif E) {B : Blk} (hB : B.GeneratesBlock E) (hs : s ⊆ Finset.range j) :
    ∃ B₁ B₂, B.Split B₁ B₂ ∧ B₁.GeneratesBlock (digitsAtPlaces p s E) ∧ B₂.GeneratesBlock (digitsAtPlaces p (Finset.range j \ s) E) := by
  refine Blk.exists_split ?_ (unif_pair_digits_sdiff hE hs)
  rw [Blk.GeneratesBlock, ← hB]
  refine le_antisymm (ker_le_of_funOf fun _ _ e => eq_of_digit_eq fun i hi => ?_) (ker_le_of_funOf fun _ _ e =>
    Prod.ext (funext fun i => congrArg (dig p i) e) (funext fun i => congrArg (dig p i) e))
  by_cases h : i ∈ s
  exacts [congrFun (congrArg Prod.fst e) ⟨i, h⟩, congrFun (congrArg Prod.snd e) ⟨i, by simp [h, hi]⟩]

variable [W.IsDense]
theorem exists_flat_digits (hE : Unif E) : ∃ 𝒦 : Set W.M.F, FlatCone 𝒦 ∧ ∀ i < j, FZ W (dig p i ∘ E) ∈ 𝒦 :=
  let ⟨𝒦, flat, mem, _⟩ := N_flat (unif_pi_iff.1 (unif_digits hE)).2 (x := fun i : Fin j => FZ W (dig p i ∘ E))
    fun i => ⟨inInvariantPolarCone_variableFiltration (uniform_digit hE i.2).1, fix_varFiltration (uniform_digit hE i.2).1⟩
  ⟨𝒦, flat, fun i hi => mem ⟨i, hi⟩⟩
theorem exists_grading_digits (hE : Unif E) {B : Blk} (hB : B.GeneratesBlock E) (hs : s ⊆ Finset.range j) {n n' : W.M.F}
    (hn : n = FZ W (digitsAtPlaces p s E)) (hn' : n' = FZ W (digitsAtPlaces p (Finset.range j \ s) E) ⊞₂ B.neg W) :
    n ⊞₂ n' = 0 ∧ (InInvariantPolarCone n ∧ OnFin n) ∧ (InInvariantPolarCone n' ∧ OnFin n') ∧ (∀ i < j, ∀ y, Fix (dig p i ∘ E) y → Par n n' y) ∧
      Par n n' (B.neg W) ∧ ∀ y, B.Off W y → Par n n' y := by
  obtain ⟨B₁, B₂, split, h₁, h₂⟩ := exists_block_split_digits hE hB hs
  obtain ⟨-, neg, neg₁⟩ := split.ends (W := W)
  rw [← h₁.top] at hn
  rw [← h₂.top, ← neg₁] at hn'
  subst hn hn'
  have on₁ : ∀ y : W.M.F, B₁.LivesOnBlock y → Par (B₁.top W) (B₁.neg W) y := fun y hy =>
    (B₁.opp.keeps_iff y).1 (Blk.keeps_on hy)
  have off₁ : ∀ y : W.M.F, B₁.Off W y → Par (B₁.top W) (B₁.neg W) y := fun y hy =>
    (B₁.opp.keeps_iff y).1 (Blk.keeps_off hy)
  refine ⟨B₁.opp, ⟨B₁.inN.1, B₁.on_top.1.onFin⟩, ⟨B₁.inN.2, B₁.on_top.2.onFin⟩, fun i hi y hy => ?_, ?_,
    fun y hy => off₁ y (split.off hy)⟩
  · by_cases h : i ∈ s
    · exact on₁ y ((hy.mono (digit_funOf_digits h)).on h₁.ge)
    · exact off₁ y (split.off_of_on ((hy.mono (digit_funOf_digits (by simp [h, hi]))).on h₂.ge))
  · rw [neg]
    exact Par.box B₁.opp (on₁ _ B₁.on_top.2) (off₁ _ (split.off_of_on B₂.on_top.2))

section Order
variable {Γ Δ Θ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] [AddCommGroup Δ] {x y x' y' : (NameSampleSpace → Γ) → W.M.F}
omit [W.IsDense] in
theorem le_congr (h : ShiftLe x y) (hx : ∀ E, Unif E → x E = x' E) (hy : ∀ E, Unif E → y E = y' E) : ShiftLe x' y' :=
  fun E E' hE => by
    obtain ⟨u, u', -⟩ := unif_pair_iff.1 hE
    rw [← hx _ (unif_pair_iff.1 (unif_add hE)).1, ← hx _ u, ← hy _ u', h E E' hE]
omit [W.IsDense] in
theorem le_comp (h : ShiftLe x y) {f : Δ → Γ} (hf : Balanced f) (add : ∀ a b, f (a + b) = f a + f b) :
    ShiftLe (fun E => x (f ∘ E)) fun E => y (f ∘ E) := fun E E' hE => by
  have := h _ _ (unif_pair_map hE hf hf)
  simpa only [Function.comp_def, add] using this
omit [W.IsDense] [AddCommGroup Γ] [AddCommGroup Δ] in
theorem isNormalPoint_comp_balanced (h : IsNormalPoint x) {f : Δ → Γ} (hf : Balanced f) : IsNormalPoint fun E => x (f ∘ E) :=
  ⟨h.eqv.comp hf, fun _ hE => h.inN _ (hE.comp hf)⟩
omit [W.IsDense] in
theorem leShift_of_le (h : ShiftLe x y) {E : NameSampleSpace → Γ} (hE : Unif E) : LeShift 0 x E id (y E) :=
  leUpToDist_iff_leShift.1 (le_iff.1 h) E hE
theorem le_box (hx : IsNormalPoint x) (hy : Eqv y) (hy' : Eqv y') (h : ShiftLe x y) : ShiftLe x fun E => y E ⊞₂ y' E :=
  le_iff.2 (leUpToDist_iff_leShift.2 fun _ hE => (leShift_of_le h hE).box hx (hy.fix hE) (hy'.fix hE))
theorem FZ_box_translate_of_le (hx : Eqv x) (h : ShiftLe x (FZ W)) {E : NameSampleSpace → Γ} {Z : NameSampleSpace → Θ} (hE : Unif E) (hi : Indep E Z) (κ : Θ → Γ) :
    FZ W Z ⊞₂ x (fun ω => E ω + κ (Z ω)) = FZ W Z ⊞₂ x E := by
  have := shift_box_eq hx (ϱ := 1) (by simpa only [one_smul] using h) hE hi κ
  rwa [one_smul, box_comm, box_comm (x E)] at this
end Order

end AbcFoundations.JetTheory.GradedStructure
