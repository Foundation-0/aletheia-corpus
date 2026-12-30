module
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.Statements
public import AbcConjecture.Preliminaries.WittJets.Truncation

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Aux
open WittJetsTheory

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : Fil S} {α m : ℕ} {γ δ : ℤ}
  {a b : WittVector p S}

omit [Fact p.Prime] in
theorem InBall.inI (hΦ : Monotone Φ.F) (ha : InBall p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    ComponentsInFiltration Φ (γ + α * j) j a := fun i hi =>
  hΦ (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)) (ha i (hi.trans hj))

omit [Fact p.Prime] in
theorem InBall.mono (hΦ : Monotone Φ.F) (ha : InBall p Φ α γ m a) (h : γ ≤ δ) : InBall p Φ α δ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem InBall.zero : InBall p Φ α γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]
  exact zero_mem _

theorem InBall.add (hΦ : Monotone Φ.F) (ha : InBall p Φ α γ m a) (hb : InBall p Φ α γ m b) :
    InBall p Φ α γ m (a + b) :=
  fun j hj => (ComponentsInFiltration.add (ha.inI hΦ hj) (hb.inI hΦ hj)) j le_rfl

theorem InBall.neg (hΦ : Monotone Φ.F) (ha : InBall p Φ α γ m a) : InBall p Φ α γ m (-a) :=
  fun j hj => (ComponentsInFiltration.neg (ha.inI hΦ hj)) j le_rfl

theorem InBall.sum (hΦ : Monotone Φ.F) {ι : Type} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, InBall p Φ α γ m (c i)) : InBall p Φ α γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact InBall.zero
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hΦ (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

omit [Fact p.Prime] in
theorem InBall.of_isobaric₂ (hΦ : Monotone Φ.F) (ha : ComponentsInFiltration Φ γ m a) : InBall p Φ α γ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
    (ha j hj)

omit [Fact p.Prime] in
theorem InBall.of_isobaric_of_coeff_zero (hΦ : Monotone Φ.F) (ha : ComponentsInFiltration Φ γ m a) (h0 : a.coeff 0 = 0) :
    InBall p Φ α (γ - α) m a := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [h0]
    exact zero_mem _
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha j hj)
    have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]

theorem InBall.vt {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + α * i) * (p : ℤ) ^ i)) :
    InBall p Φ α γ m (RFil.vt p i x) := by
  intro j _
  rw [RFil.coeff_wittSingle]
  split_ifs with h
  · subst h
    exact hx
  · exact zero_mem _

theorem InBall.congr (ha : InBall p Φ α γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : InBall p Φ α γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  rw [← this]
  exact ha j hj

theorem InBall.mul [CharP S p] (hΦ : Monotone Φ.F) (ha : InBall p Φ α γ m a) (hb : InBall p Φ α δ m b) :
    InBall p Φ α (γ + δ) m (a * b) := by
  refine InBall.congr (a := (∑ i ∈ Finset.range (m + 1), RFil.vt p i (a.coeff i)) *
    (∑ i ∈ Finset.range (m + 1), RFil.vt p i (b.coeff i))) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine InBall.sum hΦ fun i hi => InBall.sum hΦ fun l hl => ?_
    rw [RFil.wittSingle_mul]
    apply InBall.vt
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := Φ.pow (ha i hi') (p ^ l)
    have h2 := Φ.pow (hb l hl') (p ^ i)
    convert Φ.mul h1 h2 using 2
    push_cast
    ring
  · rw [map_mul, map_mul, ← RFil.truncate_sum, ← RFil.truncate_sum]

def ballSubgroup (hΦ : Monotone Φ.F) (α : ℕ) (γ : ℤ) (m : ℕ) : AddSubgroup (WittVector p S) where
  carrier := {a | InBall p Φ α γ m a}
  add_mem' ha hb := InBall.add hΦ ha hb
  zero_mem' := InBall.zero
  neg_mem' ha := InBall.neg hΦ ha

def ballFil [CharP S p] (hΦ : Monotone Φ.F) (α m : ℕ) : Fil (WittVector p S) where
  F γ := ballSubgroup hΦ α γ m
  one := by
    show InBall p Φ α 0 m 1
    exact InBall.of_isobaric₂ hΦ ComponentsInFiltration.one
  mul {x y u v} hu hv := by
    show InBall p Φ α (x + y) m (u * v)
    exact InBall.mul hΦ hu hv

theorem coeff_add_sub_sub_eq (j : ℕ) (a b : WittVector p S) :
    (a + b).coeff j - a.coeff j - b.coeff j
      = (WittVector.select (· < j) a + WittVector.select (· < j) b).coeff j := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have sel : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l
    simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  set a2 := WittVector.select (fun i => ¬P i) a
  set b2 := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ (x : WittVector p S), ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl
    rw [sel]
    simp [P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + b2)) := by
    have ea : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have eb : WittVector.select P b + b2 = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -ea - eb
  have hab := Iso.high_add (hi a) (hi b)
  have hcab := Iso.high_add (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · rw [sel]
    simp only [P, lt_irrefl, ↓reduceIte]
    have h1 : c2.coeff j = c.coeff j := by rw [sel]; simp [P]
    have h2 : a2.coeff j = a.coeff j := by rw [sel]; simp [P]
    have h3 : b2.coeff j = b.coeff j := by rw [sel]; simp [P]
    rw [h1, h2, h3]
    ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left
      rw [sel]
      simp [P, hl]

omit [Fact p.Prime] in
theorem InBall.isobaric_select (hΦ : Monotone Φ.F) (ha : InBall p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    ComponentsInFiltration Φ (γ - α + α * j) j (WittVector.select (· < j) a) := by
  intro l hl
  have sel : (WittVector.select (· < j) a).coeff l = if l < j then a.coeff l else 0 := by
    simp [WittVector.select]
  rw [sel]
  split_ifs with h
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha l (hl.trans hj))
    have h1 : (l : ℤ) + 1 ≤ j := by exact_mod_cast h
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]
  · exact zero_mem _

theorem InBall.carry_add (hΦ : Monotone Φ.F) (ha : InBall p Φ α γ m a) (hb : InBall p Φ α γ m b) {j : ℕ}
    (hj : j ≤ m) : (a + b).coeff j - a.coeff j - b.coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  rw [coeff_add_sub_sub_eq]
  exact (ComponentsInFiltration.add (ha.isobaric_select hΦ hj) (hb.isobaric_select hΦ hj)) j le_rfl

theorem InBall.carry_sum (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι) (c : ι → WittVector p S)
    (h : ∀ i ∈ t, InBall p Φ α γ m (c i)) {j : ℕ} (hj : j ≤ m) :
    (∑ i ∈ t, c i).coeff j - ∑ i ∈ t, (c i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, WittVector.zero_coeff, sub_self]
    exact zero_mem _
  | insert i t hi ih =>
    have hmem : ∀ l ∈ t, InBall p Φ α γ m (c l) := fun l hl => h l (Finset.mem_insert_of_mem hl)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have e : (c i + ∑ l ∈ t, c l).coeff j - ((c i).coeff j + ∑ l ∈ t, (c l).coeff j)
        = ((c i + ∑ l ∈ t, c l).coeff j - (c i).coeff j - (∑ l ∈ t, c l).coeff j)
          + ((∑ l ∈ t, c l).coeff j - ∑ l ∈ t, (c l).coeff j) := by ring
    rw [e]
    exact add_mem (InBall.carry_add hΦ (h i (Finset.mem_insert_self _ _)) (InBall.sum hΦ hmem) hj)
      (ih hmem)

end AbcNumberFields.SharpDiscriminant.Aux

theorem AbcNumberFields.SharpDiscriminant.Aux.wittBall : ∀ (p : ℕ) [Fact p.Prime], AbcNumberFields.SharpDiscriminant.Aux.WittBall p := by
  intro p _ S _ _ Φ α m hΦ
  refine ⟨⟨ballFil hΦ α m, fun γ δ h a ha => InBall.mono hΦ ha h, fun γ a => Iff.rfl⟩,
    fun γ a ha => ⟨InBall.of_isobaric₂ hΦ ha, fun h0 => InBall.of_isobaric_of_coeff_zero hΦ ha h0⟩,
    fun γ ι t c hc j _ hjm => InBall.carry_sum hΦ t c hc hjm⟩
