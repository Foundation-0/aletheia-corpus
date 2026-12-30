module

public import AbcConjecture.Foundations.Tiling.HolderIncrement

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.Thickening
open Flat (V1)
variable {Ω P P' : Type} [Fintype Ω] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
  {Z W : P → Type} {Z' : P' → Type}

open Classical in
def hold (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (z : ∀ p, Z p) : ℚ := ∑ x, if ∀ p, z p = f p x then w x else 0

theorem ite_iff {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b := if_congr h rfl rfl

open Classical in
theorem res_hold [∀ p, Fintype (Z p)] (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (R : ∀ p, W p → Ω → Prop)
    (hR : ∀ p z x x', f p x = f p x' → R p z x → R p z x') {S : (∀ p, W p) → ℚ}
    (hS : ∀ z, S z = ∑ x, if ∀ p, R p (z p) x then w x else 0) : Res S (hold w f) := by
  refine ⟨fun p z b => if ∃ x, f p x = b ∧ R p z x then 1 else 0, fun z => ?_⟩
  simp only [hS, tensorImage, hold, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single fun p => f p x]
  · have key : ∀ p, (∃ x', f p x' = f p x ∧ R p (z p) x') ↔ R p (z p) x :=
      fun p => ⟨fun ⟨x', h, h'⟩ => hR p _ x' x h h', fun h => ⟨x, rfl, h⟩⟩
    simp [key, Fintype.prod_boole]
  · intro b _ hb
    rw [ite_eq_right fun h => hb (funext h), mul_zero]
  · simp

omit [DecidableEq P] in
theorem exists_of_hold_ne_zero {w : Ω → ℚ} {f : ∀ p, Ω → Z p} {z : ∀ p, Z p} (h : hold w f z ≠ 0) :
    ∃ x, ∀ p, z p = f p x := by
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, by_contra fun h' => hx (ite_eq_right h')⟩

omit [DecidableEq P] in
theorem hold_ne_zero {w : Ω → ℚ} {f : ∀ p, Ω → Z p} (hw : w ≠ 0) (hf : ∀ x x', (∀ p, f p x = f p x') → x = x') :
    hold w f ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  refine Function.ne_iff.2 ⟨fun p => f p x, ?_⟩
  rw [hold, sum_eq_single x]
  · simpa using hx
  · exact fun x' _ h => ite_eq_right fun h' => h (hf x x' h').symm
  · simp

theorem val_hold_le {Q : Type} (F : PFun Q) [Nonempty P] [∀ p, Fintype (Z p)] [∀ p, Fintype (Z' p)] (w : Ω → ℚ)
    (f : ∀ p, Ω → Z p) (f' : ∀ p, Ω → Z' p) (y : P → Q) (y' : P' → Q)
    (h : ∀ p', (∀ x x', f' p' x = f' p' x') ∨ ∃ p, y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') :
    F.val (at' (hold w f') y') ≤ F.val (at' (hold w f) y) := by
  classical
  have h' : ∀ p', ∃ p, (∀ x x', f p x = f p x' → f' p' x = f' p' x') ∧
      ((∀ x x', f' p' x = f' p' x') ∨ y p = y' p') := fun p' => by
    rcases h p' with hc | ⟨p, hp, hr⟩
    exacts [⟨Classical.arbitrary P, fun x x' _ => hc x x', .inl hc⟩, ⟨p, hr, .inr hp⟩]
  choose π hread hplace using h'
  have merge : F.val (at' (hold w f') (y ∘ π)) ≤ F.val (at' (hold w f) y) := by
    rw [← F.push']
    refine F.res (res_hold w f (fun p (z : ∀ p', Z' p') x => ∀ p', π p' = p → z p' = f' p' x) ?_ fun z => ?_) y
    · rintro p z x x' hx hz p' rfl
      exact (hz p' rfl).trans (hread p' x x' hx)
    · refine sum_congr rfl fun x _ => ite_iff ⟨?_, fun hz p' => hz _ p' rfl⟩
      rintro hz p p' rfl
      exact hz p'
  have move := F.move_all (hold w f') (y ∘ π) y' (fun p' => univ.image (f' p')) fun z hz p' => by
    obtain ⟨x, hx⟩ := exists_of_hold_ne_zero hz
    exact mem_image.2 ⟨x, mem_univ _, (hx p').symm⟩
  rw [sum_eq_zero, add_zero] at move
  · exact move.trans merge
  intro p' _
  rcases hplace p' with hc | hp
  · have hcard : #(univ.image (f' p')) ≤ 1 := card_le_one.2 (by simpa using hc)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h0 <;> simp [h0]
  · rw [Function.comp, hp, F.d_self, mul_zero]

scoped instance fintypeQuotient (s : Setoid Ω) : Fintype (Quotient s) := Fintype.ofFinite _

def bits (s : Setoid Ω) : ℝ := Real.log (Nat.card (Quotient s))

def setoidFamilyValue (G : Flat) (w : Ω → ℚ) (y : P → E2) (κ : P → Setoid Ω) : ℝ :=
  G.val (at' (hold w fun p => Quotient.mk (κ p)) y)

def learn (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : Setoid Ω := if p ∈ N then κ p ⊓ σ else κ p

def vol (y : P → E2) (S : Finset P) : ℝ := HalfPerimeter (y '' S)

omit [Fintype Ω] in
theorem bits_nonneg (s : Setoid Ω) : 0 ≤ bits s := Real.log_natCast_nonneg _

theorem bits_anti {s s' : Setoid Ω} (h : s ≤ s') : bits s' ≤ bits s := by
  have hle : Nat.card (Quotient s') ≤ Nat.card (Quotient s) :=
    Nat.card_le_card_of_surjective (Quotient.map id h) fun a => Quotient.inductionOn a fun x => ⟨⟦x⟧, rfl⟩
  rcases Nat.eq_zero_or_pos (Nat.card (Quotient s')) with h0 | h0
  · rw [bits, h0, Nat.cast_zero, Real.log_zero]
    exact bits_nonneg s
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hle)

omit [Fintype Ω] [Fintype P] in
theorem learn_of_mem (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∈ N) :
    learn κ N σ p = κ p ⊓ σ := ite_eq_left h

omit [Fintype Ω] [Fintype P] in
theorem learn_of_notMem (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∉ N) :
    learn κ N σ p = κ p := ite_eq_right h

omit [Fintype Ω] [Fintype P] in
theorem learn_le (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : learn κ N σ p ≤ κ p := by
  unfold learn
  split_ifs
  exacts [inf_le_left, le_rfl]

omit [Fintype Ω] [Fintype P] in
theorem le_learn {κ : P → Setoid Ω} {N : Finset P} {σ s : Setoid Ω} {p : P} (h : s ≤ κ p) (h' : p ∈ N → s ≤ σ) :
    s ≤ learn κ N σ p := by
  unfold learn
  split_ifs with hp
  exacts [le_inf h (h' hp), h]

omit [Fintype Ω] [Fintype P] in
theorem learn_empty (κ : P → Setoid Ω) (σ : Setoid Ω) : learn κ ∅ σ = κ := by
  funext p
  simp [learn]

omit [Fintype Ω] [Fintype P] in
theorem learn_insert (κ : P → Setoid Ω) (N : Finset P) (q : P) (σ : Setoid Ω) :
    learn κ (insert q N) σ = learn (learn κ N σ) {q} σ := by
  funext p
  by_cases hq : p = q <;> by_cases hN : p ∈ N <;> simp_all [learn]

omit [Fintype P] [DecidableEq P] in
theorem V1_eq_vol (y : P → E2) (S : Finset P) : (V1 fun v : S => y v) = vol y S := by
  rw [V1_eq_halfPerimeter, vol, Set.image_eq_range]
  rfl

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem vol_le_V1 {y : P → E2} {S : Finset P} {y' : P' → E2} (h : ∀ p ∈ S, y p ∈ convexHull ℝ (Set.range y')) :
    vol y S ≤ V1 y' :=
  V1_eq_vol y S ▸ V1_le_of_mem_hull _ _ fun p => h p p.2

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem V1_le_vol {y : P → E2} {S : Finset P} {y' : P' → E2} (h : ∀ i, ∃ p ∈ S, y p = y' i) : V1 y' ≤ vol y S :=
  V1_eq_vol y S ▸ V1_le_of_mem_hull _ _ fun i =>
    let ⟨p, hp, e⟩ := h i
    subset_convexHull ℝ _ ⟨⟨p, hp⟩, e⟩

variable (G : Flat) (w : Ω → ℚ)

theorem setoidValue_le_of_forall_top_or_le [Nonempty P] {y : P → E2} {y' : P' → E2} {κ : P → Setoid Ω} {κ' : P' → Setoid Ω}
    (h : ∀ p', κ' p' = ⊤ ∨ ∃ p, y p = y' p' ∧ κ p ≤ κ' p') : setoidFamilyValue G w y' κ' ≤ setoidFamilyValue G w y κ := by
  refine val_hold_le G.toPFun w _ _ y y' fun p' => (h p').imp (fun h0 x x' => Quotient.sound ?_) ?_
  · rw [h0]; trivial
  · rintro ⟨p, hp, hle⟩
    exact ⟨p, hp, fun x x' hx => Quotient.sound (hle (Quotient.exact hx))⟩

theorem setoidValue_antitone [Nonempty P] (y : P → E2) {κ κ' : P → Setoid Ω} (h : ∀ p, κ p ≤ κ' p) :
    setoidFamilyValue G w y κ' ≤ setoidFamilyValue G w y κ :=
  setoidValue_le_of_forall_top_or_le G w fun p => .inr ⟨p, rfl, h p⟩

theorem val_hold_eq_setoidValue_ker [Nonempty P] [∀ p, Fintype (Z p)] (f : ∀ p, Ω → Z p) (y : P → E2) :
    G.val (at' (hold w f) y) = setoidFamilyValue G w y fun p => Setoid.ker (f p) :=
  le_antisymm (val_hold_le G.toPFun w _ _ y y fun p => .inr ⟨p, rfl, fun _ _ h => Quotient.exact h⟩)
    (val_hold_le G.toPFun w _ _ y y fun p => .inr ⟨p, rfl, fun _ _ h => Quotient.sound h⟩)

theorem setoidValue_nonpos_of_top_off_single (y : P → E2) {κ : P → Setoid Ω} (u : P) (h : ∀ p ≠ u, κ p = ⊤) : setoidFamilyValue G w y κ ≤ 0 := by
  have h1 : setoidFamilyValue G w y κ ≤ setoidFamilyValue G w (fun _ : Unit => y u) fun _ => κ u := setoidValue_le_of_forall_top_or_le G w fun p => by
    by_cases hp : p = u
    exacts [.inr ⟨(), by rw [hp], by rw [hp]⟩, .inl (h p hp)]
  exact h1.trans (G.onePlace _ _ fun _ _ => rfl).le

end AbcFoundations.Tiling.Thickening
