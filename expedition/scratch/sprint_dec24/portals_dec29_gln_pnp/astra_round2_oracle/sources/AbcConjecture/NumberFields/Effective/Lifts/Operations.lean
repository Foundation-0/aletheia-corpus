module
public import AbcConjecture.Foundations.JetTheory.Lifts.Variables
public import AbcConjecture.Foundations.JetTheory.Lifts.RationalFiltrations.Rounding
import AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums
public import AbcConjecture.NumberFields.Effective.Lifts.Scale
public import AbcConjecture.NumberFields.Effective.Lifts.Operations.Clipping
public import AbcConjecture.Foundations.JetTheory.Lifts.RationalFiltrations

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable [AbcNumberFields.Lifts.LiftLevel]
open HCone
variable {A : Arith} {d : Degree A} {C : ℝ}
private theorem _root_.AbcNumberFields.Lifts.eventually_mul_ti_succ_le (k : ℝ) (c : ℕ)
    (hT : k ≤ AbcNumberFields.Lifts.LiftLevel.T) :
    ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, 0 < s.ti (c + 1) ∧ k * s.ti (c + 1) ≤ s.ti c ∧ s.ti c ≤ 1 := by
  filter_upwards [AbcNumberFields.Lifts.eventually_mul_pow_mul_ti_le k 0 c hT,
    AbcNumberFields.Lifts.eventually_er_ti_pos_antitone] with s hk ⟨_, _, pos, anti⟩
  exact ⟨pos _, by simpa using hk, by simpa [Sc.ti] using anti (Nat.zero_le c)⟩
private theorem _root_.AbcNumberFields.Lifts.ev_most {C₀ : ℕ} (h₀ : 10 ≤ C₀) (b c : ℕ)
    (hbe0 : b + 2 * c + 1 ≤ AbcNumberFields.Lifts.LiftLevel.be) : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ f : Nat.Primes → ℝ, (∀ P, 0 ≤ f P) →
    (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ s.J ^ 6) →
    Most (s.ti c) fun p : PrimeWindow₂ C₀ s.J => s.lam ^ b * f p.1 ≤ s.ti c ^ 2 := by
  filter_upwards [AbcNumberFields.Lifts.eventually_pow_nine_le_primeCount₂ h₀,
    AbcNumberFields.Lifts.ev_J 1 c (AbcNumberFields.Lifts.T_num (by norm_num)) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_J 1 (b + 2 * c) (AbcNumberFields.Lifts.T_num (by norm_num)) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_J_ge 2 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_lam_ge 1 (AbcNumberFields.Lifts.T_num (by norm_num))] with s nP hc hb hJ hl f h0 sum
  clear hbe0
  rw [one_mul] at hc hb
  have hJ0 : 0 < s.J := by linarith
  have ti : s.ti c = (s.lam ^ c)⁻¹ := inv_pow _ _
  refine (Most.of_log_sum f h0 (inv_pos.2 hJ0) sum ?_).mono le_rfl fun p hp => ?_
  · calc 2 * s.J ^ 6 ≤ s.J * s.J ^ 6 := by gcongr
      _ = s.J⁻¹ * s.J⁻¹ * s.J ^ 9 := by field
      _ ≤ s.ti c * s.J⁻¹ * JetTheory.nP C₀ s.J := by rw [ti]; gcongr
  · calc s.lam ^ b * f p.1 ≤ s.lam ^ b * (s.lam ^ (b + 2 * c))⁻¹ := by
          gcongr
          exact hp.trans (by gcongr)
      _ = s.ti c ^ 2 := by rw [ti]; field
variable (hA : HeightLaws d C) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include hA
private theorem _root_.AbcNumberFields.Lifts.party_eventually_exists_isRat_dist_F_le (c : ℕ)
    [AbcNumberFields.Lifts.Bd (C : ℝ)] (hbe0 : 4 * c + 5 ≤ AbcNumberFields.Lifts.LiftLevel.be) : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ x : LeveledPartitionParty Name, x.Plus → nrm (A.F x) ^ 2 ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ 1) ∧ dist w (A.F x) ≤ s.ti c := by
  filter_upwards [AbcNumberFields.Lifts.eventually_dist_clip_le₃ (c + 1) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.eventually_mul_ti_succ_le 2 c (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_t 121 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_lam 1 2 (AbcNumberFields.Lifts.T_num (by norm_num)) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_lam (2 * C) 1 (AbcNumberFields.Lifts.T_2 C) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_lam_ge 1 (AbcNumberFields.Lifts.T_num (by norm_num))]
    with s clip ⟨δ₀, δ₁, δ₂⟩ ht hl hC hl₁ x hx norm
  clear hbe0
  have hn : nrm (A.F x) ≤ s.t := (pow_le_pow_iff_left₀ (nrm_nonneg _) (by linarith) two_ne_zero).1 norm
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = s.t ^ 2 - 1 := ⟨⟨_, by nlinarith⟩, rfl⟩
  have far : 10 * √s.t * nrm (A.F x) ≤ a := by
    have root : 11 ≤ √s.t := Real.le_sqrt_of_sq_le (by linarith)
    have sq : √s.t * √s.t = s.t := Real.mul_self_sqrt (by linarith)
    calc 10 * √s.t * nrm (A.F x) ≤ 10 * √s.t * s.t := by gcongr
      _ ≤ (s.t - 1) * s.t := by gcongr; nlinarith
      _ ≤ a := by nlinarith
  have tail := clip (A.F x) a (party_subG_F_of_plus hx) (by linarith [le_self_pow₀ hl₁ (c.add_one_ne_zero)]) far
  obtain ⟨fin, height⟩ := hA.partitionHeightBound x _ 0 δ₀ a hx
  have near : dist (((A.F x).round _ 0 δ₀).clip a) (A.F x) ≤ s.ti c := by
    have lip := (Fil.lipschitzWith_one_clip a).dist_le_mul (A.F x) ((A.F x).round _ 0 δ₀)
    have round := Fil.dist_round (θ := 0) δ₀ (A.F x)
    rw [mass_arith A, Real.sqrt_one, mul_one] at round
    rw [NNReal.coe_one, one_mul] at lip
    rw [dist_comm] at tail
    linarith [dist_triangle_left (((A.F x).round _ 0 δ₀).clip a) (A.F x) ((A.F x).clip a)]
  obtain ⟨ctr, mean⟩ := dist_centered_le (mass_arith A) (((A.F x).round _ 0 δ₀).clip a) (A.toLeveledPartitionPartyModel.mean_F hx).1
  refine ⟨_, (IsRat.ctr hA fin (inRange_clip_self a _)).mono (by linarith) (height.trans ?_), ctr.trans near⟩
  have := mul_le_mul_of_nonneg_left (show nrm (A.F x) + s.ti (c + 1) ≤ 2 * s.t by linarith) hA.nonneg
  rw [pow_one] at hC ⊢
  linarith
theorem _root_.AbcNumberFields.Lifts.op_F (c : ℕ)
    [AbcNumberFields.Lifts.Bd (C : ℝ)] (hbe0 : 4 * c + 5 ≤ AbcNumberFields.Lifts.LiftLevel.be) : ∃ C' : ℕ, C' = 1 ∧ (∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ {Γ : Type} (Z : NameSampleSpace → Γ), Loc Z → H Z ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (FZ A.toLeveledPartitionPartyModel Z) ≤ s.ti c) :=
  ⟨1, rfl, (AbcNumberFields.Lifts.party_eventually_exists_isRat_dist_F_le hA c (AbcNumberFields.Lifts.lv (by intro _ _; omega))).mono fun _ h _ _ hZ hH => h _ (plus_F hZ) ((norm_sq_varFiltration hZ).trans_le hH)⟩
theorem _root_.AbcNumberFields.Lifts.eventually_exists_isRat_dist_negT_le (c : ℕ)
    [AbcNumberFields.Lifts.Bd (C : ℝ)] (hbe0 : 4 * c + 5 ≤ AbcNumberFields.Lifts.LiftLevel.be) : ∃ C' : ℕ, C' = 1 ∧ (∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ I : Finset Name, H (CoordinateRestriction₂ I) ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (negCoordinateFiltration A.toLeveledPartitionPartyModel I) ≤ s.ti c) :=
  ⟨1, rfl, (AbcNumberFields.Lifts.party_eventually_exists_isRat_dist_F_le hA c (AbcNumberFields.Lifts.lv (by intro _ _; omega))).mono fun _ h I hH => h _ (plus_negCoordinatePartition I) ((subGaussian_negCoordinateFiltration I).2.trans_le hH)⟩
include h₀
private theorem _root_.AbcNumberFields.Lifts.ev_pair (c : ℕ)
    [AbcNumberFields.Lifts.Bd (C : ℝ)] (hbe0 : 3 * c + 4 ≤ AbcNumberFields.Lifts.LiftLevel.be) : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 → ∃ y' z' : A.M.F,
      dist y' y ≤ 2 * s.ti (c + 1) ∧ dist z' z ≤ 2 * s.ti (c + 1) ∧ A.Fin' (y' ⊞₂ z') ∧
      InRange (y' ⊞₂ z') (R + R' + 4 * s.ti (c + 1)) ∧ d.D (y' ⊞₂ z') ≤ B + B' + s.lam ^ (3 * c + 2) ∧
      Most (s.ti (c + 1)) fun p : PrimeWindow₂ C₀ s.J =>
        dist (A.reduceFiltration p.1 (y' ⊞₂ z')) (A.reduceFiltration p.1 y' ⊞₂ A.reduceFiltration p.1 z') ≤ s.ti (c + 1) ∧
        dist y' z' ≤ dist (A.reduceFiltration p.1 y') (A.reduceFiltration p.1 z') + s.ti (c + 1) := by
  filter_upwards [AbcNumberFields.Lifts.ev_most h₀ (c + 1) (c + 1) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.eventually_mul_ti_succ_le 2 c (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_lam_ge 16 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_lam_ge (8 * C) (AbcNumberFields.Lifts.T_8 C),
    AbcNumberFields.Lifts.ev_J 1 (3 * c + 2) (AbcNumberFields.Lifts.T_num (by norm_num)) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_J_ge 3 (AbcNumberFields.Lifts.T_num (by norm_num))] with s most ⟨δ₀, δ₁, δ₂⟩ hl hC hlJ hJ y z R R' B B' hy hz hR hR' hB hB'
  clear hbe0
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  obtain ⟨y', z', f, ny, nz, fin, range, height, f₀, sum, loc⟩ :=
    round_pair (S := 2 * s.lam ^ c) hA hy hz δ₀ (by linarith) (by linarith)
  have margin : C * (2 * s.lam ^ c) * (2 * (2 * s.lam ^ c) / s.ti (c + 1)) ≤ s.lam ^ (3 * c + 2) :=
    calc _ = 8 * C * s.lam ^ (3 * c + 1) := by rw [Sc.ti, inv_pow, div_inv_eq_mul]; ring
      _ ≤ s.lam * s.lam ^ (3 * c + 1) := by gcongr
      _ = _ := by ring
  have total : B + B' + s.lam ^ (3 * c + 2) ≤ s.J ^ 6 :=
    calc B + B' + s.lam ^ (3 * c + 2) ≤ 3 * s.J ^ 3 := by linarith [le_self_pow₀ (by linarith : 1 ≤ s.J) three_ne_zero]
      _ ≤ s.J ^ 3 * s.J ^ 3 := by gcongr; exact hJ.trans (le_self_pow₀ (by linarith) three_ne_zero)
      _ = s.J ^ 6 := by ring
  refine ⟨y', z', ny, nz, fin, range, by linarith,
    (most f f₀ fun T => by linarith [sum T]).mono le_rfl fun p hp => ?_⟩
  have small : 8 * (2 * s.lam ^ c) * f p.1 ≤ s.ti (c + 1) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by rw [pow_succ]; nlinarith) (f₀ _)) hp
  obtain ⟨sum, prod⟩ := loc p.1
  have := mul_nonneg (dist_nonneg (x := A.reduceFiltration p.1 y') (y := A.reduceFiltration p.1 z')) δ₀.le
  exact ⟨(pow_le_pow_iff_left₀ dist_nonneg δ₀.le two_ne_zero).1 (sum.trans small),
    (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (by nlinarith)⟩
theorem _root_.AbcNumberFields.Lifts.op_box (c : ℕ)
    [AbcNumberFields.Lifts.Bd (C : ℝ)] (hbe0 : 3 * c + 4 ≤ AbcNumberFields.Lifts.LiftLevel.be) : ∃ C' : ℕ, C' = 3 * c + 2 ∧ (∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 →
    ∃ w, IsRat d w (R + R' + 1) (B + B' + s.lam ^ C') ∧ dist w (y ⊞₂ z) ≤ s.ti c ∧
      Most (s.ti c) fun p : PrimeWindow₂ C₀ s.J => dist (A.reduceFiltration p.1 w) (A.reduceFiltration p.1 y ⊞₂ A.reduceFiltration p.1 z) ≤ s.ti c) := by
  refine ⟨3 * c + 2, by omega, ?_⟩
  filter_upwards [AbcNumberFields.Lifts.ev_pair hA h₀ c (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.eventually_mul_ti_succ_le 9 c (AbcNumberFields.Lifts.T_num (by norm_num))] with s pair ⟨δ₀, δ₁, δ₂⟩ y z R R' B B' hy hz hR hR' hB hB'
  clear hbe0
  obtain ⟨y', z', ny, nz, fin, range, height, most⟩ := pair y z R R' B B' hy hz hR hR' hB hB'
  have near := dist_box y' z' y z
  obtain ⟨ctr, mean⟩ := dist_centered_le (mass_arith A) (y' ⊞₂ z') (x := y ⊞₂ z)
    (by rw [Fil.mean_box, hy.mean, hz.mean, add_zero])
  refine ⟨_, (IsRat.ctr hA fin range).mono (by linarith) height, by linarith,
    most.mono (by linarith) fun p hp => ?_⟩
  have shift := lipschitz_dist_reduction_le p.1 (y' ⊞₂ z').ctr (y' ⊞₂ z')
  rw [Fil.ctr, Fil.dist_addConst_self (mass_arith A), abs_neg, ← Fil.ctr] at shift
  linarith [hp.1, lipschitz_dist_reduction_le p.1 y' y, lipschitz_dist_reduction_le p.1 z' z,
    dist_box (A.reduceFiltration p.1 y') (A.reduceFiltration p.1 z') (A.reduceFiltration p.1 y) (A.reduceFiltration p.1 z),
    dist_triangle4 (A.reduceFiltration p.1 (y' ⊞₂ z').ctr) (A.reduceFiltration p.1 (y' ⊞₂ z')) (A.reduceFiltration p.1 y' ⊞₂ A.reduceFiltration p.1 z')
      (A.reduceFiltration p.1 y ⊞₂ A.reduceFiltration p.1 z)]
private theorem _root_.AbcNumberFields.Lifts.op_boxSum (c : ℕ)
    [AbcNumberFields.Lifts.Bd (C : ℝ)] (hbe0 : 6 * c + 7 ≤ AbcNumberFields.Lifts.LiftLevel.be) : ∃ C' : ℕ, C' = 6 * c + 5 ∧ (∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ),
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (N * (R + 1)) (N * (B + s.lam ^ C')) ∧ dist w (boxSum u N) ≤ N * s.ti (2 * c + 1) ∧
      Most (N * s.ti (2 * c + 1)) fun p : PrimeWindow₂ C₀ s.J =>
        dist (A.reduceFiltration p.1 w) (boxSum (fun i => A.reduceFiltration p.1 (u i)) N) ≤ N * s.ti (2 * c + 1)) := by
  obtain ⟨C', eqn1, box⟩ := AbcNumberFields.Lifts.op_box hA h₀ (2 * c + 1) (AbcNumberFields.Lifts.lv (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [box,
    AbcNumberFields.Lifts.ev_lam_ge 2 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_J 3 c (AbcNumberFields.Lifts.T_num (by norm_num)) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_J 1 C' (AbcNumberFields.Lifts.T_num (by norm_num)) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_J_ge 2 (AbcNumberFields.Lifts.T_num (by norm_num))] with s box hl hc hC hJ u N R B hu hN hR hB
  clear hbe0 eqn1
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have range : s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ (2 * c + 1) :=
    calc s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ c * (s.lam ^ c * s.lam) := by gcongr; nlinarith
      _ = _ := by ring
  have height : s.lam ^ c * (3 * s.J ^ 2) ≤ s.J ^ 3 :=
    calc s.lam ^ c * (3 * s.J ^ 2) = 3 * s.lam ^ c * s.J ^ 2 := by ring
      _ ≤ s.J * s.J ^ 2 := by gcongr
      _ = _ := by ring
  induction N with
  | zero =>
    refine ⟨0, by simpa using IsRat.zero hA, by simp [boxSum], .of_forall (by simp) fun p => ?_⟩
    simpa [boxSum] using nrm_eq_zero.1 ((mean_reduction_and_norm_reduction (A := A) p.1 0).2.trans nrm_zero)
  | succ N ih =>
    have hN' : (N : ℝ) ≤ s.lam ^ c := le_trans (by simp) hN
    obtain ⟨w, rat, near, most⟩ := ih (fun i hi => hu i (hi.trans N.lt_succ_self)) hN'
    have hw : N * (R + 1) ≤ s.lam ^ (2 * c + 1) :=
      calc N * (R + 1) ≤ N * (s.lam ^ c + 1) := by gcongr
        _ ≤ _ := le_trans (by gcongr) range
    have hw' : N * (B + s.lam ^ C') ≤ s.J ^ 3 :=
      calc N * (B + s.lam ^ C') ≤ N * (3 * s.J ^ 2) := by gcongr; nlinarith
        _ ≤ _ := le_trans (by gcongr) height
    obtain ⟨w', rat', near', most'⟩ := box w (u N) _ _ _ _ rat (hu N N.lt_succ_self) hw (by nlinarith) hw'
      (by nlinarith)
    simp only [boxSum, Nat.cast_succ]
    refine ⟨w', rat'.mono (by linarith) (by linarith), ?_, (most.and most').mono (by linarith) fun p hp => ?_⟩
    · have := dist_box w (u N) (boxSum u N) (u N)
      rw [dist_self] at this
      linarith [dist_triangle w' (w ⊞₂ u N) (boxSum u N ⊞₂ u N)]
    · have := dist_box (A.reduceFiltration p.1 w) (A.reduceFiltration p.1 (u N)) (boxSum (fun i => A.reduceFiltration p.1 (u i)) N) (A.reduceFiltration p.1 (u N))
      rw [dist_self] at this
      linarith [hp.1, hp.2, dist_triangle (A.reduceFiltration p.1 w') (A.reduceFiltration p.1 w ⊞₂ A.reduceFiltration p.1 (u N))
        (boxSum (fun i => A.reduceFiltration p.1 (u i)) N ⊞₂ A.reduceFiltration p.1 (u N))]
theorem _root_.AbcNumberFields.Lifts.eventually_exists_isRat_dist_mean_le (c : ℕ)
    [AbcNumberFields.Lifts.Bd (C : ℝ)] (hbe0 : 6 * c + 7 ≤ AbcNumberFields.Lifts.LiftLevel.be) : ∃ C' : ℕ, C' = 6 * c + 5 ∧ (∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ), 0 < N →
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (sN u N) ≤ s.ti c ∧
      Most (s.ti c) fun p : PrimeWindow₂ C₀ s.J => dist (A.reduceFiltration p.1 w) (sN (fun i => A.reduceFiltration p.1 (u i)) N) ≤ s.ti c) := by
  obtain ⟨C', eqn1, sums⟩ := AbcNumberFields.Lifts.op_boxSum hA h₀ c (AbcNumberFields.Lifts.lv (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [sums,
    AbcNumberFields.Lifts.eventually_mul_pow_mul_ti_le 1 c c (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.eventually_er_ti_pos_antitone] with s sums small ⟨_, _, pos, anti⟩ u N R B N₀ hu hN hR hB
  clear hbe0 eqn1
  obtain ⟨w, rat, near, most⟩ := sums u N R B hu hN hR hB
  have cancel : ∀ r : ℝ, (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * r) = r := fun r => by
    rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 N₀.ne')]
  have mean : ∀ r : ℝ, r ≤ N * s.ti (2 * c + 1) → (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * r ≤ s.ti c := fun r hr =>
    (mul_le_mul_of_nonneg_left hr (NNReal.coe_nonneg _)).trans ((cancel _).trans_le (anti (by omega)))
  refine ⟨(N : ℝ≥0)⁻¹ • w, by simpa only [cancel] using rat.smul hA (N : ℝ≥0)⁻¹,
    (HCone.dist_smul _ _ _).trans_le (mean _ near), most.mono ?_ fun p hp => ?_⟩
  · rw [one_mul, ← two_mul] at small
    exact (mul_le_mul_of_nonneg_right hN (pos _).le).trans small
  · rw [Arith.reduceFil_smul]
    exact (HCone.dist_smul _ _ _).trans_le (mean _ hp)
theorem _root_.AbcNumberFields.Lifts.op_dist (c : ℕ)
    [AbcNumberFields.Lifts.Bd (C : ℝ)] (hbe0 : 3 * c + 4 ≤ AbcNumberFields.Lifts.LiftLevel.be) : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (y z : A.M.F) (R B : ℝ), IsRat d y R B → IsRat d z R B →
    R ≤ s.lam ^ c → B ≤ s.J ^ 3 →
    Most (s.ti c) fun p : PrimeWindow₂ C₀ s.J => dist y z ≤ dist (A.reduceFiltration p.1 y) (A.reduceFiltration p.1 z) + s.ti c := by
  filter_upwards [AbcNumberFields.Lifts.ev_pair hA h₀ c (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.eventually_mul_ti_succ_le 9 c (AbcNumberFields.Lifts.T_num (by norm_num))] with s pair ⟨δ₀, δ₁, _⟩ y z R B hy hz hR hB
  clear hbe0
  obtain ⟨y', z', ny, nz, -, -, -, most⟩ := pair y z R R B B hy hz hR hR hB hB
  refine most.mono (by linarith) fun p hp => ?_
  linarith [hp.2, lipschitz_dist_reduction_le p.1 y' y, lipschitz_dist_reduction_le p.1 z' z, dist_triangle4_left y' z' y z,
    dist_triangle4_right (A.reduceFiltration p.1 y') (A.reduceFiltration p.1 z') (A.reduceFiltration p.1 y) (A.reduceFiltration p.1 z)]
theorem _root_.AbcNumberFields.Lifts.op_fib (c : ℕ)
    [AbcNumberFields.Lifts.Bd (C : ℝ)] (hbe0 : 3 * c + 2 ≤ AbcNumberFields.Lifts.LiftLevel.be) : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ {k : ℕ} (E : Arith.IntegerNodeData A k), (E.RR : ℝ) ≤ s.lam ^ c →
    Real.log (2 * E.H * E.RR) ≤ s.lam ^ c → ∑ v, d.D (E.z v) ≤ s.J ^ 4 →
    Most (s.ti c) fun p : PrimeWindow₂ C₀ s.J => ∀ E' : HarderNarasimhan.Data (A.res p.1).M k, E.IsRed p.1 E' →
      ∀ x : ℤ × ℤ, E'.Off (x.1, x.2) →
      dist (A.reduceFiltration p.1 (E.fib (qq x))) (E'.fib (x.1, x.2)) ≤ s.ti c := by
  filter_upwards [AbcNumberFields.Lifts.ev_most h₀ (c + 1) c (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_lam_ge 4 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_J 4 c (AbcNumberFields.Lifts.T_num (by norm_num)) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_J C (3 * c) (AbcNumberFields.Lifts.T_self C) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_J_ge 1 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.eventually_er_ti_pos_antitone]
    with s most hl hc hC hJ ⟨_, _, pos, _⟩ k E hR hlog hD
  clear hbe0
  obtain ⟨exc, exc₀, sum, loc⟩ := hA.goodReduction E
  have C₀' := hA.nonneg
  have margin : C * E.RR ^ 2 * Real.log (2 * E.H * E.RR) ≤ s.J ^ 4 :=
    calc C * E.RR ^ 2 * Real.log (2 * E.H * E.RR) ≤ C * E.RR ^ 2 * s.lam ^ c := by gcongr
      _ ≤ C * (s.lam ^ c) ^ 2 * s.lam ^ c := by gcongr
      _ = C * s.lam ^ (3 * c) := by ring
      _ ≤ s.J ^ 4 := hC.trans (le_self_pow₀ hJ four_ne_zero)
  refine (most exc exc₀ fun T => (sum T).trans ?_).mono le_rfl fun p hp E' red x off => ?_
  · calc 2 * E.RR * (∑ v, d.D (E.z v) + C * E.RR ^ 2 * Real.log (2 * E.H * E.RR))
        ≤ 2 * E.RR * (2 * s.J ^ 4) := by gcongr; linarith
      _ = 4 * E.RR * s.J ^ 4 := by ring
      _ ≤ s.J * s.J ^ 4 := by gcongr; linarith
      _ = s.J ^ 5 := by ring
      _ ≤ s.J ^ 6 := pow_le_pow_right₀ hJ (by norm_num)
  · refine (pow_le_pow_iff_left₀ dist_nonneg (pos c).le two_ne_zero).1 (((loc p.1 E' red).2 x off).trans ?_)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (exc₀ _)) hp
    rw [pow_succ, mul_comm]
    gcongr
end AbcFoundations.JetTheory
