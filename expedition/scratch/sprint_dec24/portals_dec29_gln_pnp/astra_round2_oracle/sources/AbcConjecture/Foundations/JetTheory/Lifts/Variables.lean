module

public import AbcConjecture.Foundations.JetTheory.Lifts.PrimeCounting
public import AbcConjecture.Foundations.JetTheory.Variables
import AbcConjecture.Foundations.JetTheory.Lifts.Variables.TwoDigits

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone

variable {Γ Δ : Type}

def iv {q : ℕ} (X : NameSampleSpace → ZMod q) : NameSampleSpace → ℤ := fun ω => ((X ω).val : ℤ)
def rs (m : ℕ) (V : NameSampleSpace → ℤ) : NameSampleSpace → ZMod m := fun ω => (V ω : ZMod m)
def sh {q : ℕ} (X : NameSampleSpace → ZMod q) (V : NameSampleSpace → ℤ) : NameSampleSpace → ZMod q := fun ω => X ω + (V ω : ZMod q)
def Hat (s : Sc) {m : ℕ} [NeZero m] (E : NameSampleSpace → ZMod m) (V : NameSampleSpace → ℤ) : Prop :=
  Unif E ∧ pr (fun ω => E ω ≠ rs m V ω) ≤ s.J⁻¹ ^ 4
instance instFactPrimeValNat_abcConjecture (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
instance instNeZeroNatValPrime (p : Nat.Primes) : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
def Fit (s : Sc) (n C₀ : ℕ) (V : NameSampleSpace → ℤ) : Prop := Loc V ∧ ∀ p : PrimeWindow₂ C₀ s.J,
  ∃ E : NameSampleSpace → ZMod ((p.1 : ℕ) ^ n), Unif E ∧ pr (fun ω => E ω ≠ rs _ V ω) ≤ 2 * s.J⁻¹ ^ 5
open Classical in
def HasSize (J z : ℝ) (L : NameSampleSpace → ℤ) : Prop :=
  ∃ I, Var.IsVariableOn (Setoid.ker L) I ∧ ∀ A : Set ℤ, |nameCountingProb I (fun ω => L ω ∈ A) -
    (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1)| ≤ J⁻¹ ^ 5
def sized (z : ℝ) (l : ℕ) : NameSampleSpace → ℤ := fun ω => iv (coord (2 * ⌊Real.exp z⌋₊ + 1) l) ω - ⌊Real.exp z⌋₊
def sizedName (z : ℝ) (l : ℕ) : Name := nm (2 * ⌊Real.exp z⌋₊ + 1) l

structure Box (q q' : ℕ) where
  lX : ℕ
  lY : ℕ
  ne : nm q lX ≠ nm q' lY
  g : ℕ → Ren
  g_add : ∀ v v', g (v + v') = g v * g v'
  ren : ∀ v, Renaming (g v).1 {nm q lX, nm q' lY}
  gX : ∀ v : ℕ, variableMap₂ (g v) (coord q lX) = sh (coord q lX) fun ω => v * iv (coord q' lY) ω
  shiftCoordSnd : ∀ v, variableMap₂ (g v) (coord q' lY) = coord q' lY
namespace Box
variable {q q' : ℕ} (B : Box q q')
abbrev X : NameSampleSpace → ZMod q := coord q B.lX
abbrev Y : NameSampleSpace → ZMod q' := coord q' B.lY
abbrev I : Finset Name := {nm q B.lX, nm q' B.lY}
theorem unif [NeZero q] [NeZero q'] (h : 2 ≤ q) (h' : 2 ≤ q') : Unif (pair B.X B.Y) :=
  unif_pair_iff.2 ⟨Vars.unif_coord_one h _, Vars.unif_coord_one h' _, Vars.indep_coord B.ne⟩
theorem funOf_coordinateRestriction₃ (h : 2 ≤ q) (h' : 2 ≤ q') : FunOf (pair B.X B.Y) (CoordinateRestriction₂ B.I) ∧ FunOf (CoordinateRestriction₂ B.I) (pair B.X B.Y) := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  refine ⟨fun ω ω' e => Prod.ext ?_ ?_, fun ω ω' e => funext fun ⟨n, hn⟩ => ?_⟩
  · exact congrArg (Vars.letter h _) (congrFun e ⟨nm q B.lX, by simp⟩)
  · exact congrArg (Vars.letter h' _) (congrFun e ⟨nm q' B.lY, by simp⟩)
  · rcases Finset.mem_insert.1 hn with rfl | hn
    · exact (Vars.letter h _).injective (congrArg Prod.fst e)
    · obtain rfl := Finset.mem_singleton.1 hn
      exact (Vars.letter h' _).injective (congrArg Prod.snd e)
end Box
set_option linter.unusedVariables false in
theorem exists_box {q q' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') {lX lY : ℕ} (ne : nm q lX ≠ nm q' lY) :
    ∃ B : Box q q', B.lX = lX ∧ B.lY = lY :=
  have : NeZero q := ⟨by omega⟩
  ⟨⟨lX, lY, ne, fun v => Vars.shiftRenaming h ne v, fun v v' => by rw [Nat.cast_add, Vars.shiftRenaming_add],
    fun v => Vars.shiftPerm_renaming h ne v, fun v => Vars.renameVar_shiftRenaming_left h ne v,
    fun v => Vars.renameVar_shiftRenaming_right h ne v⟩, rfl, rfl⟩
theorem exists_name_notMem (q : ℕ) (I : Finset Name) : ∃ l, nm q l ∉ I := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  exact ⟨l, fun h => hl (Finset.mem_image_of_mem Prod.snd h)⟩
theorem dependsOn_coord (q l : ℕ) : DependsOn (coord q l) (({nm q l} : Finset Name) : Set Name) :=
  Vars.dependsOn_coord q l
theorem exists_move_coord (q l : ℕ) (I : Finset Name) :
    ∃ (g : Ren) (l' : ℕ), nm q l' ∉ I ∧ variableMap₂ g (coord q l) = coord q l' := by
  obtain ⟨g, I', hd, τ, hg, -, hI, -⟩ := exists_exchange_disjoint {nm q l} I
  refine ⟨g, τ (q - 2) l, fun h => Finset.disjoint_left.1 hd ?_ (Finset.mem_union_right _ h), ?_⟩
  · exact hI ▸ Finset.mem_image_of_mem (nameMap τ) (Finset.mem_singleton_self (nm q l))
  · rw [variableMap₂, hg]
    rfl

theorem hat_fresh [Fintype Γ] {Z : NameSampleSpace → Δ} {V E₀ : NameSampleSpace → Γ} (hV : Loc V) (h₀ : Unif E₀) (hi : Indep E₀ Z)
    (I : Finset Name) : ∃ (E : NameSampleSpace → Γ) (U : Finset Name), Disjoint I U ∧ Unif E ∧ Indep E Z ∧
      pr (fun ω => E ω ≠ V ω) ≤ pr (fun ω => E₀ ω ≠ V ω) ∧ FunOf E (pair (pair Z V) (CoordinateRestriction₂ U)) :=
  Vars.hat_fresh hV h₀ hi I
theorem Hat.variableMap₆ {s : Sc} {m : ℕ} [NeZero m] {E : NameSampleSpace → ZMod m} {V : NameSampleSpace → ℤ} (h : Hat s E V) (hV : Loc V) (g : Ren) :
    Hat s (variableMap₂ g E) (variableMap₂ g V) :=
  ⟨h.1.variableMap₃ g, (prob_renameVar g (Vars.loc₂ h.1.1 hV fun e v => e ≠ (v : ZMod m))).trans_le h.2⟩
theorem prob_wrap_le {q : ℕ} [NeZero q] {X : NameSampleSpace → ZMod q} {V : NameSampleSpace → ℤ} (hX : Unif X) (hi : Indep X V) {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) : pr (fun ω => iv (sh X V) ω ≠ iv X ω + V ω) ≤ m / q :=
  Vars.prob_wrap_le₂ hX hi hm
theorem exists_split {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : NameSampleSpace → ZMod q} {Z : NameSampleSpace → Δ} (hX : Unif X)
    (hi : Indep X Z) : ∃ (E : NameSampleSpace → ZMod m) (Q : NameSampleSpace → Fin (q / m)), Unif (pair E Q) ∧ Indep (pair E Q) Z ∧
      pr (fun ω => iv X ω ≠ iv E ω + m * (Q ω : ℕ)) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, hEi, hτ⟩ := Vars.exists_digits (m := m) rfl hX hi
  exact ⟨E, fun ω => (Vars.finEquivZMod _).symm (K ω),
    hE.comp (balanced_equiv ((Equiv.refl _).prodCongr (Vars.finEquivZMod _).symm)),
    Vars.indep_left hEi fun _ _ e => congrArg (Prod.map id (Vars.finEquivZMod _).symm) e, hτ⟩
private theorem ev_base (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in adm, s.J ^ 20 ≤ s.base n C₀ ∧
    ∀ p : PrimeWindow₂ C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.base n C₀ := by
  filter_upwards [ev_Del n h, ev_J_ge 1] with s hs hJ
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by linarith [one_le_pow₀ (n := C₀) hJ]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2, fun p => le_trans ?_ hs.2.2⟩
  push_cast
  gcongr
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem small_of_le {J a q : ℝ} (hJ : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q) (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have h10 : (64 : ℝ) ≤ J ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hJ 10)
  refine ⟨(le_mul_of_one_le_right ha (one_le_pow₀ (by linarith))).trans h, ?_⟩
  rw [inv_pow, ← mul_div_assoc, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
  calc 64 * a * J ^ 5 ≤ J ^ 10 * a * J ^ 5 := by gcongr
    _ = a * J ^ 15 := by ring
    _ ≤ q := h
private theorem ev_hat (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in adm, ∀ (q : ℕ) [NeZero q] (X : NameSampleSpace → ZMod q)
    (c : ℤ), s.base n C₀ ≤ q → Unif X → ∀ p : PrimeWindow₂ C₀ s.J, ∃ E : NameSampleSpace → ZMod ((p.1 : ℕ) ^ n), Unif E ∧
      pr (fun ω => E ω ≠ rs _ (fun ω => iv X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [ev_base n h, ev_J_ge 2] with s hs hJ q _ X c hq hX p
  have hq' : (s.base n C₀ : ℝ) ≤ q := by exact_mod_cast hq
  have h15 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := small_of_le hJ (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, hE'⟩ := Vars.exists_res (Nat.cast_le.1 hm) hX (Vars.indep_const hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (balanced_equiv (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (Vars.prob_not_le_of_imp hE' fun ω e => by simp [rs, iv, e]).trans ?_⟩
  linarith [(by positivity : 0 ≤ (((p.1 : ℕ) ^ n : ℕ) : ℝ) / q)]
theorem eventually_fit_of_unif (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in adm, ∀ (q : ℕ) [NeZero q] (X : NameSampleSpace → ZMod q),
    s.base n C₀ ≤ q → Unif X → Fit s n C₀ (iv X) := by
  filter_upwards [ev_hat n h, ev_J_ge 0] with s hs hJ q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
theorem Fit.hat : ∀ᶠ s : Sc in adm, ∀ {n C₀ : ℕ} {V : NameSampleSpace → ℤ}, Fit s n C₀ V → ∀ p : PrimeWindow₂ C₀ s.J,
    ∃ E : NameSampleSpace → ZMod ((p.1 : ℕ) ^ n), Hat s E V := by
  filter_upwards [ev_J_ge 2] with s hJ n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2 * s.J⁻¹ ^ 5 ≤ s.J * s.J⁻¹ ^ 5 := by gcongr
    _ = s.J⁻¹ ^ 4 := by field_simp
theorem ev_fano (c : ℕ) : ∀ᶠ s : Sc in adm, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.ti c := by
  filter_upwards [ev_J 3 (4 * c), ev_J_ge 1, ev_lam_ge 1] with s hc hJ hl τ N h0 hτ hN
  have hJ0 : 0 < s.J := by linarith
  have hi : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ
  have h32 : s.J⁻¹ ^ 3 ≤ s.J⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hi (by norm_num)
  have hH : Real.binEntropy τ ≤ 2 * s.J⁻¹ :=
    (Vars.binEntropy_le h0 (hτ.trans (pow_le_one₀ (by positivity) hi))).trans
      (by gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, hτ.trans h32⟩)
  have hτN : τ * N ≤ s.J⁻¹ :=
    calc τ * N ≤ τ * s.J := by gcongr
      _ ≤ s.J⁻¹ ^ 2 * s.J := by gcongr; exact hτ.trans h32
      _ = s.J⁻¹ := by field_simp
  have hsq : √(Real.binEntropy τ + τ * N) ≤ s.lam⁻¹ ^ (2 * c) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (show _ ≤ 3 * s.J⁻¹ by linarith) ?_⟩
    rw [← pow_mul, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hJ0 (by positivity), one_mul,
      show 2 * c * 2 = 4 * c by ring]
    exact hc
  calc s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.lam ^ c * s.lam⁻¹ ^ (2 * c) := by gcongr
    _ = s.ti c := by rw [Sc.ti, two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity)]; simp

theorem HasSize.loc {J z : ℝ} {L : NameSampleSpace → ℤ} (h : HasSize J z L) : Loc L :=
  let ⟨I, hI, _⟩ := h
  ⟨I, dependsOn_iff_on.2 hI⟩
open Classical in
private theorem hasSize_iff {J z : ℝ} {L : NameSampleSpace → ℤ} : HasSize J z L ↔ Loc L ∧ ∀ A : Set ℤ, |pr (fun ω => L ω ∈ A) -
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤ J⁻¹ ^ 5 := by
  have box : ∀ A : Set ℤ, (𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0) =
      (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1) := fun A => by
    have c : (Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊).card = 2 * ⌊Real.exp z⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, c, ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    push_cast
    rfl
  have count : ∀ {I : Finset Name}, DependsOn L (I : Set Name) → ∀ A : Set ℤ,
      pr (fun ω => L ω ∈ A) = nameCountingProb I fun ω => L ω ∈ A := fun hI A => prob_eq_probOn fun _ _ e => by rw [hI e]
  simp only [box]
  exact ⟨fun ⟨I, hI, h⟩ => ⟨⟨I, dependsOn_iff_on.2 hI⟩, fun A => count (dependsOn_iff_on.2 hI) A ▸ h A⟩,
    fun ⟨⟨I, hI⟩, h⟩ => ⟨I, dependsOn_iff_on.1 hI, fun A => count hI A ▸ h A⟩⟩
private theorem two_le_size {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using hz)
  omega
open Classical in
private theorem prob_sized_mem {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : pr (fun ω => sized z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := Vars.unif_coord_one (two_le_size hz) l
  refine (Vars.prob_eq_expect_ite hX fun x => (x.val : ℤ) + -⌊Real.exp z⌋₊ ∈ A).trans
    ((Vars.expect_val _ _ fun a => if a ∈ A then (1 : ℝ) else 0).trans (Finset.expect_congr ?_ fun _ _ => rfl))
  ext a
  rw [Finset.mem_Ico, Finset.mem_Icc]
  omega
private theorem loc_sized (z : ℝ) (l : ℕ) : Loc (sized z l) :=
  Loc.comp ⟨_, dependsOn_coord _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem hasSize_sized {J z : ℝ} (hJ : 0 ≤ J) (hz : 0 ≤ z) (l : ℕ) : HasSize J z (sized z l) :=
  hasSize_iff.2 ⟨loc_sized z l, fun A => by rw [prob_sized_mem hz, sub_self, abs_zero]; positivity⟩
set_option linter.unusedVariables false in
theorem sized_le {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (ω : NameSampleSpace) : |(sized z l ω : ℝ)| ≤ Real.exp z := by
  have hlt := ZMod.val_lt (coord (2 * ⌊Real.exp z⌋₊ + 1) l ω)
  have hb : |sized z l ω| ≤ ⌊Real.exp z⌋₊ := by
    rw [sized, iv, abs_le]
    omega
  exact le_trans (by exact_mod_cast hb) (Nat.floor_le (Real.exp_pos z).le)
theorem dependsOn_sized (z : ℝ) (l : ℕ) : DependsOn (sized z l) (({sizedName z l} : Finset Name) : Set Name) :=
  fun _ _ e => by simp only [sized, iv, dependsOn_coord _ l e]
theorem HasSize.eventually_fit_of_hasSize₂ (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in adm, ∀ (z : ℝ) (L : NameSampleSpace → ℤ),
    s.Del n C₀ ≤ z → HasSize s.J z L → Fit s n C₀ L := by
  filter_upwards [ev_hat n h, ev_Del n h, ev_t 1] with s hs hD ht z L hz hL
  have hz0 : 0 ≤ z := by linarith [hD.1]
  refine ⟨hL.loc, fun p => ?_⟩
  have hq : s.base n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have : s.base n C₀ ≤ ⌊Real.exp z⌋₊ :=
      Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  obtain ⟨E, hE, hτ⟩ := hs _ _ ⌊Real.exp z⌋₊ hq (Vars.unif_coord_one (two_le_size hz0) 0) p
  obtain ⟨I, hI, hI'⟩ := Vars.exists_common (loc_sized z 0) hL.loc
  obtain ⟨g, -, hg⟩ := conj_near hI hI' (ε := s.J⁻¹ ^ 5) fun A => by
    rw [prob_sized_mem hz0]
    exact (abs_sub_le_iff.1 ((hasSize_iff.1 hL).2 A)).2
  replace hτ := (prob_renameVar g (Vars.loc₂ hE.1 (loc_sized z 0) fun e v => e ≠ (v : ZMod _))).trans_le hτ
  refine ⟨variableMap₂ g E, hE.variableMap₃ g, le_trans (Vars.prob_le_add₃ fun ω h₁ h₂ => ?_) ((add_le_add hτ hg).trans_eq (by ring))⟩
  rw [rs, ← not_not.1 h₂]
  exact h₁
theorem HasSize.conj {J z : ℝ} {L L' : NameSampleSpace → ℤ} (h : HasSize J z L) (h' : HasSize J z L') :
    ∃ g : Ren, pr (fun ω => variableMap₂ g L ω ≠ L' ω) ≤ 2 * J⁻¹ ^ 5 := by
  obtain ⟨I, hI, hI'⟩ := Vars.exists_common h.loc h'.loc
  obtain ⟨g, -, hg⟩ := conj_near hI hI' (ε := 2 * J⁻¹ ^ 5) fun A => by
    linarith [abs_sub_le_iff.1 ((hasSize_iff.1 h).2 A), abs_sub_le_iff.1 ((hasSize_iff.1 h').2 A)]
  exact ⟨g, hg⟩
def floorExpHalf (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
theorem dbl_vars (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in adm, ∀ (z : ℝ) (l l' : ℕ), 30 * s.Del n C₀ ≤ z →
    sizedName (z / 2 + s.Del n C₀) l ≠ sizedName (z - Real.log (floorExpHalf z)) l' →
    let X := sized (z / 2 + s.Del n C₀) l
    let Y := sized (z - Real.log (floorExpHalf z)) l'
    let L := fun ω => X ω + floorExpHalf z * Y ω
    HasSize s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : Ren,
      pr (fun ω => variableMap₂ g (pair X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : PrimeWindow₂ C₀ s.J, ∃ E : NameSampleSpace → ZMod ((p.1 : ℕ) ^ n), Unif E ∧ Indep E L ∧
      pr (fun ω => E ω ≠ rs _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [ev_base n h, ev_J_ge 2, ev_pos] with s hs hJ hpos z l l' hz ne X Y L
  set D : ℝ := (s.base n C₀ : ℝ)
  have h15 : ∀ a : ℝ, a ≤ s.J ^ 5 → a * s.J ^ 15 ≤ D := fun a ha =>
    le_trans (by rw [show 20 = 5 + 15 from rfl, pow_add]; gcongr) hs.1
  have hJ5 : s.J ≤ s.J ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hD : 2 ≤ D := (hJ.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hs.1
  have hD0 : 0 < D := by linarith
  have eD : Real.exp (s.Del n C₀) = D := Real.exp_log hD0
  have hΔ : 0 ≤ s.Del n C₀ := Real.log_nonneg (by linarith)
  have hx : D ^ 2 ≤ Real.exp (z / 2) := by
    rw [← eD, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hQ : 0 < floorExpHalf z := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
  have ez : Real.exp z = Real.exp (z / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨⟨hA, hB, hM₁, hM₂⟩, hk, e₁, e₂, e₃, e₄⟩ := Vars.dbl_num hD hx (A := ⌊Real.exp (z / 2 + s.Del n C₀)⌋₊)
    (B := ⌊Real.exp (z - Real.log (floorExpHalf z))⌋₊) (Q := floorExpHalf z) (M := ⌊Real.exp z⌋₊) (by rw [Real.exp_add, eD]) rfl
    (by rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hQ), ez]) (by rw [ez]) rfl
  have : NeZero (floorExpHalf z) := ⟨hQ.ne'⟩
  have : NeZero ((2 * ⌊Real.exp (z / 2 + s.Del n C₀)⌋₊ + 1) / floorExpHalf z) := ⟨fun e => by
    rw [e, Nat.cast_zero] at hk
    linarith⟩
  have hXY := unif_pair_iff.2 ⟨Vars.unif_coord_one (l := l) (by omega), Vars.unif_coord_one (l := l') (by omega),
    Vars.indep_coord ne⟩
  have small := (small_of_le hJ zero_le_one (h15 1 (by linarith)) hD0).2
  have e6 : 6 / D = 6 * (1 / D) := by ring
  have h0 : 0 ≤ 1 / D := by positivity
  refine ⟨hasSize_iff.2 ⟨Vars.loc₂ (loc_sized _ l) (loc_sized _ l') fun a b => a + floorExpHalf z * b, fun A =>
    (Vars.dbl_law rfl hXY hM₁ hM₂ A).trans (by linarith)⟩, fun v hv => ?_, fun p => ?_⟩
  · obtain ⟨g, hg⟩ := Vars.dbl_shift hXY v
    refine ⟨g, hg.trans ?_⟩
    have hv' := (small_of_le hJ (abs_nonneg (v : ℝ)) (h15 _ (by linarith [hpos.2.2])) hD0).2
    calc _ ≤ |(v : ℝ)| * (2 / D) := by rw [mul_div_assoc]; gcongr
      _ = 2 * (|(v : ℝ)| / D) := by ring
      _ ≤ _ := by linarith [(by positivity : 0 ≤ |(v : ℝ)| / D)]
  ·
    have hm : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * 4 * s.J ^ 15 ≤ D := by
      refine le_trans ?_ (hs.2 p)
      rw [mul_assoc, show 20 = 5 + 15 from rfl, pow_add]
      gcongr
      exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hJ 5)
    obtain ⟨hm₁, hm₂⟩ := small_of_le hJ (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (le_trans (by linarith) hk) (by linarith)
    obtain ⟨E, hE, hi, hτ⟩ := Vars.dbl_hat rfl (Nat.cast_le.1 hm₁) hXY
    have hJ0 : 0 ≤ s.J⁻¹ ^ 5 := by positivity
    exact ⟨E, hE, hi, hτ.trans (by linarith)⟩

end AbcFoundations.JetTheory
