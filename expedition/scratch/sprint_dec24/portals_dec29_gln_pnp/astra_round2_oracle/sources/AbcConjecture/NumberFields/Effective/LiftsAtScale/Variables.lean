module
public import AbcConjecture.Foundations.JetTheory.Lifts.PrimeCounting
public import AbcConjecture.Foundations.JetTheory.Variables
import AbcConjecture.Foundations.JetTheory.Lifts.Variables.TwoDigits
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.Foundations.JetTheory.Lifts.Variables

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone
variable {Γ Δ : Type}
namespace Box
variable {q q' : ℕ} (B : Box q q')
end Box
private theorem _root_.AbcNumberFields.LiftsT.ev_base_Vars (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, s.J ^ 20 ≤ s.base n C₀ ∧
    ∀ p : PrimeWindow₂ C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.base n C₀ := by
  filter_upwards [AbcNumberFields.LiftsT.ev_Del n h,
    AbcNumberFields.LiftsT.ev_J_ge 1 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s hs hJ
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
private theorem _root_.AbcNumberFields.LiftsT.ev_hat_Vars (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (q : ℕ) [NeZero q] (X : NameSampleSpace → ZMod q)
    (c : ℤ), s.base n C₀ ≤ q → Unif X → ∀ p : PrimeWindow₂ C₀ s.J, ∃ E : NameSampleSpace → ZMod ((p.1 : ℕ) ^ n), Unif E ∧
      pr (fun ω => E ω ≠ rs _ (fun ω => iv X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [AbcNumberFields.LiftsT.ev_base_Vars n h,
    AbcNumberFields.LiftsT.ev_J_ge 2 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s hs hJ q _ X c hq hX p
  have hq' : (s.base n C₀ : ℝ) ≤ q := by exact_mod_cast hq
  have h15 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := small_of_le hJ (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, hE'⟩ := Vars.exists_res (Nat.cast_le.1 hm) hX (Vars.indep_const hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (balanced_equiv (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (Vars.prob_not_le_of_imp hE' fun ω e => by simp [rs, iv, e]).trans ?_⟩
  linarith [(by positivity : 0 ≤ (((p.1 : ℕ) ^ n : ℕ) : ℝ) / q)]
theorem _root_.AbcNumberFields.LiftsT.eventually_fit_of_uniform_atScale (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (q : ℕ) [NeZero q] (X : NameSampleSpace → ZMod q),
    s.base n C₀ ≤ q → Unif X → Fit s n C₀ (iv X) := by
  filter_upwards [AbcNumberFields.LiftsT.ev_hat_Vars n h,
    AbcNumberFields.LiftsT.ev_J_ge 0 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s hs hJ q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
theorem _root_.AbcNumberFields.LiftsT.Fit_hat : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ {n C₀ : ℕ} {V : NameSampleSpace → ℤ}, Fit s n C₀ V → ∀ p : PrimeWindow₂ C₀ s.J,
    ∃ E : NameSampleSpace → ZMod ((p.1 : ℕ) ^ n), Hat s E V := by
  filter_upwards [AbcNumberFields.LiftsT.ev_J_ge 2 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s hJ n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2 * s.J⁻¹ ^ 5 ≤ s.J * s.J⁻¹ ^ 5 := by gcongr
    _ = s.J⁻¹ ^ 4 := by field_simp
theorem _root_.AbcNumberFields.LiftsT.ev_fano (c : ℕ)
    (hbe0 : 4 * c + 1 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.be) : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.ti c := by
  filter_upwards [AbcNumberFields.LiftsT.ev_J 3 (4 * c) (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_J_ge 1 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_lam_ge 1 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s hc hJ hl τ N h0 hτ hN
  clear hbe0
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
theorem _root_.AbcNumberFields.LiftsT.eventually_fit_of_hasSize_atScale (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (z : ℝ) (L : NameSampleSpace → ℤ),
    s.Del n C₀ ≤ z → HasSize s.J z L → Fit s n C₀ L := by
  filter_upwards [AbcNumberFields.LiftsT.ev_hat_Vars n h,
    AbcNumberFields.LiftsT.ev_Del n h,
    AbcNumberFields.LiftsT.ev_t 1 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s hs hD ht z L hz hL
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
theorem _root_.AbcNumberFields.LiftsT.dbl_vars (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (z : ℝ) (l l' : ℕ), 30 * s.Del n C₀ ≤ z →
    sizedName (z / 2 + s.Del n C₀) l ≠ sizedName (z - Real.log (floorExpHalf z)) l' →
    let X := sized (z / 2 + s.Del n C₀) l
    let Y := sized (z - Real.log (floorExpHalf z)) l'
    let L := fun ω => X ω + floorExpHalf z * Y ω
    HasSize s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : Ren,
      pr (fun ω => variableMap₂ g (pair X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : PrimeWindow₂ C₀ s.J, ∃ E : NameSampleSpace → ZMod ((p.1 : ℕ) ^ n), Unif E ∧ Indep E L ∧
      pr (fun ω => E ω ≠ rs _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [AbcNumberFields.LiftsT.ev_base_Vars n h,
    AbcNumberFields.LiftsT.ev_J_ge 2 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_pos] with s hs hJ hpos z l l' hz ne X Y L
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
