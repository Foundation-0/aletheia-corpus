module

public import AbcConjecture.Foundations.JetTheory.WindowJets.FlatCone

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.WindowJets
open HCone

section Pairs
variable {ι : Type} {n : ℕ}
def tail (A : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : ℝ≥0 := ∑ j : Fin n, if m ≤ (j : ℕ) then A (l, j) else 0

theorem tail_add (A B : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : tail (A + B) l m = tail A l m + tail B l m := by
  simp only [tail, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
theorem le_tail (A : ι × Fin n → ℝ≥0) (l : ι) {m : ℕ} {j : Fin n} (h : m ≤ j) : A (l, j) ≤ tail A l m :=
  (ite_eq_left h).ge.trans (Finset.single_le_sum (f := fun j : Fin n => if m ≤ (j : ℕ) then A (l, j) else 0)
    (fun _ _ => zero_le) (Finset.mem_univ j))
theorem tail_eq_zero {A : ι × Fin n → ℝ≥0} {l : ι} {m : ℕ} (h : ∀ j : Fin n, m ≤ j → A (l, j) = 0) :
    tail A l m = 0 := Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 (h j)

variable [DecidableEq ι]
theorem tail_single (l₀ : ι) (j₀ : Fin n) (t : ℝ≥0) (l : ι) (m : ℕ) :
    tail (Pi.single (l₀, j₀) t) l m = if l = l₀ ∧ m ≤ j₀ then t else 0 := by
  rw [tail, Finset.sum_eq_single j₀ (fun j _ e => by simp [e]) (by simp)]
  by_cases e : l = l₀ <;> simp [e]

private theorem split_off {κ : Type} [DecidableEq κ] (A : κ → ℝ≥0) (q : κ) {t : ℝ≥0} (h : t ≤ A q) :
    ∃ A' : κ → ℝ≥0, A = A' + Pi.single q t ∧ A' q = A q - t ∧ ∀ q' ≠ q, A' q' = A q' := by
  refine ⟨Function.update A q (A q - t), funext fun q' => ?_, by simp, fun q' e => by simp [e]⟩
  rcases eq_or_ne q' q with rfl | e
  · simp [tsub_add_cancel_of_le h]
  · simp [e]

variable [Fintype ι]
private def size (A : ι × Fin n → ℝ≥0) : ℕ := (Finset.univ.filter fun q => A q ≠ 0).card
omit [DecidableEq ι] in
private theorem size_le {A A' : ι × Fin n → ℝ≥0} {q t} (h : A' q = A q - t) (h' : ∀ q' ≠ q, A' q' = A q') :
    size A' ≤ size A ∧ (A q ≠ 0 → t = A q → size A' < size A) := by
  have sub : (Finset.univ.filter fun q => A' q ≠ 0) ⊆ Finset.univ.filter fun q => A q ≠ 0 :=
    Finset.monotone_filter_right _ fun q' _ hq' e => hq' (by
      rcases eq_or_ne q' q with rfl | ne
      · rw [h, e, zero_tsub]
      · rw [h' q' ne, e])
  exact ⟨Finset.card_le_card sub, fun h0 e => Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset sub).2 ⟨q, by simpa using h0, by simp [h, e]⟩)⟩

theorem pairs_induction (i : ℕ) {P : (ι × Fin n → ℝ≥0) → (ι × Fin n → ℝ≥0) → Prop}
    (add : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B')) (zero : ∀ B, P 0 B)
    (low : ∀ l (j : Fin n) t, (j : ℕ) < i → P (Pi.single (l, j) t) 0)
    (pair : ∀ l (j j' : Fin n) t, (j : ℕ) ≤ j' + i → P (Pi.single (l, j) t) (Pi.single (l, j') t))
    {A B : ι × Fin n → ℝ≥0} (h : ∀ l m, tail A l (m + i) ≤ tail B l m) : P A B := by
  induction hs : size A + size B using Nat.strong_induction_on generalizing A B with
  | _ N ih =>
  rcases (Finset.univ.filter fun q => A q ≠ 0).eq_empty_or_nonempty with e | ne
  · rw [show A = 0 from funext fun q => by simpa using Finset.filter_eq_empty_iff.1 e (Finset.mem_univ q)]
    exact zero B
  obtain ⟨⟨l, j⟩, hq, max⟩ := Finset.exists_max_image _ (fun q : ι × Fin n => q.2) ne
  replace hq : A (l, j) ≠ 0 := by simpa using hq
  rcases lt_or_ge (j : ℕ) i with hj | hj
  · obtain ⟨A', e, h₁, h₂⟩ := split_off A (l, j) le_rfl
    have lt := (size_le h₁ h₂).2 hq rfl
    have := add _ _ _ _ (ih _ (by omega) (A := A') (B := B) (fun l' m => le_trans ?_ (h l' m)) rfl)
      (low l j (A (l, j)) hj)
    · rwa [← e, add_zero] at this
    · rw [e, tail_add]; exact le_self_add
  obtain ⟨j', hj', hB⟩ : ∃ j' : Fin n, (j : ℕ) - i ≤ j' ∧ B (l, j') ≠ 0 := by
    by_contra! none
    have := (le_tail A l (Nat.sub_add_cancel hj).le).trans (h l (j - i))
    exact hq (le_zero_iff.1 (this.trans_eq (tail_eq_zero none)))
  obtain ⟨A', eA, a₁, a₂⟩ := split_off A (l, j) (min_le_left _ (B (l, j')))
  obtain ⟨B', eB, b₁, b₂⟩ := split_off B (l, j') (min_le_right (A (l, j)) _)
  have lt : size A' + size B' < size A + size B := by
    rcases le_total (A (l, j)) (B (l, j')) with hle | hle
    · exact add_lt_add_of_lt_of_le ((size_le a₁ a₂).2 hq (min_eq_left hle)) (size_le b₁ b₂).1
    · exact add_lt_add_of_le_of_lt (size_le a₁ a₂).1 ((size_le b₁ b₂).2 hB (min_eq_right hle))
  have := add _ _ _ _ (ih _ (hs ▸ lt) (A := A') (B := B') (fun l' m => ?_) rfl)
    (pair l j j' (min (A (l, j)) (B (l, j'))) (by omega))
  · rwa [← eA, ← eB] at this
  rcases le_or_gt (m + i) j with hm | hm
  · have := h l' m
    generalize min (A (l, j)) (B (l, j')) = t at eA eB
    rw [eA, eB, tail_add, tail_add, tail_single, tail_single] at this
    simpa only [hm, show m ≤ j' by omega, add_le_add_iff_right] using this
  · refine (tail_eq_zero fun k hk => ?_).trans_le zero_le
    have hk' : j < k := hm.trans_le hk
    rw [a₂ _ fun e => hk'.ne' (congrArg Prod.snd e)]
    by_contra hA
    exact (max (l', k) (by simpa using hA)).not_gt hk'
end Pairs

variable {p : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def Sh (κ : ZMod (p ^ n)) (x y : UniformVariablePoint W n) : Prop :=
  ∀ E E', Unif (pair E E') → x (fun ω => E ω + κ * E' ω) ⊞₂ y E' = x E ⊞₂ y E'

theorem unif_shear {E E' : NameSampleSpace → ZMod (p ^ n)} (hE : Unif (pair E E')) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    Unif (pair (fun ω => β * E ω + κ * E' ω) E') := by
  obtain ⟨h, h', ind⟩ := unif_pair_iff.1 hE
  have := ind.shear h fun y => β.mulLeft.trans (Equiv.addRight (κ * y))
  exact unif_pair_iff.2 ⟨this.1, h', this.2⟩
theorem unif_shear_one {E E' : NameSampleSpace → ZMod (p ^ n)} (hE : Unif (pair E E')) (κ : ZMod (p ^ n)) :
    Unif (pair (fun ω => E ω + κ * E' ω) E') := by simpa using unif_shear hE 1 κ

theorem Sh.smul {κ : ZMod (p ^ n)} {x y : UniformVariablePoint W n} (h : Sh κ x y) (t : ℝ≥0) :
    Sh κ (fun E => t • x E) fun E => t • y E := fun E E' hE => by rw [← smul_box, h E E' hE, smul_box]
theorem Sh.mul {κ : ZMod (p ^ n)} {x y : UniformVariablePoint W n} (h : Sh κ x y) (χ : ZMod (p ^ n)) : Sh (κ * χ) x y := by
  have nat : ∀ m : ℕ, Sh (κ * (m : ZMod (p ^ n))) x y := fun m => by
    induction m with
    | zero => exact fun E E' _ => by simp
    | succ m ih =>
      intro E E' hE
      rw [← ih E E' hE, ← h _ E' (unif_shear_one hE (κ * m))]
      simp only [Nat.cast_succ, mul_add, mul_one, add_mul, add_assoc]
  exact ZMod.natCast_zmod_val χ ▸ nat χ.val
theorem Sh.congr {κ : ZMod (p ^ n)} {x y x' y' : UniformVariablePoint W n} (h : Sh κ x y) (hx : ∀ E, Unif E → x' E = x E)
    (hy : ∀ E, Unif E → y' E = y E) : Sh κ x' y' := fun E E' hE => by
  rw [hx _ (unif_pair_iff.1 (unif_shear_one hE κ)).1, hx _ (unif_pair_iff.1 hE).1, hy _ (unif_pair_iff.1 hE).2.1,
    h E E' hE]
theorem sh_one {x y : UniformVariablePoint W n} : Sh 1 x y ↔ ShiftLe x y := by simp only [Sh, ShiftLe, one_mul]

theorem sh_jets {l : ℝ} (T : Window D n η l) (i : Fin 2) (χ : ZMod (p ^ n)) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n)
    (h : j ≤ j' + i) : Sh ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (T.G j) (T.G j') := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (sh_one.2 (T.G_le j j' hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    simpa using Sh.mul (κ := p) (T.G_shift j' hj) χ

variable [W.IsDense] (T : ∀ l : Λ, Window D n η l) (h : Wins p η Λ)
include h
omit T in
theorem box_box {T : ∀ l : Λ, Window D n η l} {E E' : NameSampleSpace → ZMod (p ^ n)} (hE : Unif (pair E E')) {x x' y y' : W.M.F}
    (hx : x ∈ cone T E) (hx' : x' ∈ cone T E) (hy : y ∈ cone T E') (hy' : y' ∈ cone T E') :
    (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := unif_pair_iff.1 hE
  exact (N_prod_var ind (cone_sub h₁ h hx).1 (cone_sub h₁ h hx').1
    (cone_sub h₁ h ((flat_cone T h₁ h).box _ hx _ hx')).1 (cone_sub h₁ h hx).2 (cone_sub h₁ h hx').2
    (cone_sub h₂ h hy).2 (cone_sub h₂ h hy').2).2.2.symm

open Classical in
theorem sh_comb (i : Fin 2) (χ : ZMod (p ^ n)) {A B : Λ × Fin n → ℝ≥0} (hAB : ∀ l m, tail A l (m + i) ≤ tail B l m) :
    Sh ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (comb₁ T A) (comb₁ T B) := by
  have single : ∀ l j t E, Unif E → comb₁ T (Pi.single (l, j) t) E = t • (T l).G (j + 1) E := fun l j t E hE => by
    rw [comb_single T hE h (l, j) fun _ e => by simp [e], Pi.single_eq_same]
  refine pairs_induction (P := fun A B => Sh ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (comb₁ T A) (comb₁ T B)) i
    (fun A B A' B' s s' E E' hE => ?_) (fun B E E' _ => by rw [comb_zero, comb_zero]) (fun l j t hj => ?_)
    (fun l j j' t hj => ?_) hAB
  · have hE' := unif_shear_one hE ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
    have m := comb_mem T
    rw [comb_add T (unif_pair_iff.1 hE').1 h, comb_add T (unif_pair_iff.1 hE).1 h,
      comb_add T (unif_pair_iff.1 hE).2.1 h, box_box h hE' (m _ _) (m _ _) (m _ _) (m _ _),
      box_box h hE (m _ _) (m _ _) (m _ _) (m _ _), s E E' hE, s' E E' hE]
  · exact ((sh_jets (T l) i χ j.2 n.zero_le (by omega)).smul t).congr (single l j t) fun E _ => by
      rw [comb_zero, (T l).G_zero, HCone.smul_zero]
  · exact ((sh_jets (T l) i χ j.2 j'.2 (by omega)).smul t).congr (single l j t) (single l j' t)

theorem flat_comb (a : Λ × Fin n → ℝ≥0) : ShiftLe (comb₁ T a) (comb₁ T a) := by
  simpa [sh_one] using sh_comb T h 0 1 (A := a) fun _ _ => le_rfl

private def topWt (Λ : Finset ℝ) (n : ℕ) (ϱ : ℝ≥0) : Λ × Fin n → ℝ≥0 := fun q => if (q.2 : ℕ) + 1 = n then ϱ else 0

private theorem comb_topWt (ϱ : ℝ≥0) {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E) :
    comb₁ T (topWt Λ n ϱ) E = ϱ • finsetBoxSum Finset.univ fun l => (T l).G n E := by
  have flat := flat_cone T hE h
  rw [comb₁, flat.finsetBoxSum_prod fun q => flat.smul _ _ (jet_mem T E q.1 q.2.2), smul_finsetBoxSum]
  refine finsetBoxSum_congr₃ fun l _ => ?_
  cases n with
  | zero => rw [(T l).G_zero, HCone.smul_zero, Finset.univ_eq_empty, finsetBoxSum_empty₃]
  | succ m =>
    rw [flat.finsetBoxSum_single₂ (Finset.mem_univ (Fin.last m)) (flat.smul _ _ (jet_mem T E l (Fin.last m).2))
      fun j _ e => by rw [topWt, ite_eq_right fun e' => e (Fin.ext (by simpa using e')), HCone.zero_smul]]
    simp [topWt]

theorem comb_le_F (a : Λ × Fin n → ℝ≥0) {ϱ : ℝ≥0} (ha : ∀ l, ∑ j, a (l, j) ≤ ϱ) :
    ShiftLe (comb₁ T a) fun E => ϱ • FZ W E := fun E E' hE => by
  have h₂ := (unif_pair_iff.1 hE).2.1
  have top : comb₁ T a (fun ω => E ω + E' ω) ⊞₂ comb₁ T (topWt Λ n ϱ) E' =
      comb₁ T a E ⊞₂ comb₁ T (topWt Λ n ϱ) E' := by
    refine sh_one.1 ?_ E E' hE
    simpa using sh_comb T h 0 1 (A := a) (B := topWt Λ n ϱ) fun l m => by
      rcases le_or_gt n m with hm | hm
      · exact (tail_eq_zero fun j hj => absurd (j.2.trans_le (hm.trans hj)) (lt_irrefl _)).trans_le zero_le
      · have last := le_tail (topWt Λ n ϱ) l (j := ⟨n - 1, Nat.sub_one_lt hm.ne_zero⟩) (Nat.le_sub_one_of_lt hm)
        rw [topWt, ite_eq_left (Nat.sub_one_add_one hm.ne_zero)] at last
        refine le_trans (Finset.sum_le_sum fun j _ => ?_) ((ha l).trans last)
        split_ifs <;> simp
  have assoc : ∀ L, Unif (pair L E') → comb₁ T a L ⊞₂ ϱ • FZ W E' =
      (comb₁ T a L ⊞₂ comb₁ T (topWt Λ n ϱ) E') ⊞₂ ϱ • ComplementaryDigitBandSum D n η Λ E' := fun L hL => by
    obtain ⟨h₁, -, ind⟩ := unif_pair_iff.1 hL
    have mem := cone_sub h₁ h (comb_mem T L a)
    rw [← jets_box_rest T h₂ h, smul_box, ← comb_topWt T h ϱ h₂]
    exact (N_cancel_var ind mem.1 mem.2 (cone_sub h₂ h (comb_mem T E' _)).2
      ((cone_fix E').1.smul ϱ _ (fix_rest h₂))).2
  beta_reduce
  rw [assoc E hE, assoc _ (by simpa using unif_shear_one hE 1), top]

end AbcFoundations.JetTheory.WindowJets
