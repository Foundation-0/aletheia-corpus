import Ising.PaperII.Results.Definitions.Identification
import Ising.PaperII.Numerics.Estimates.Data
import Ising.PaperII.Numerics.Estimates.IntervalArithmetic

set_option autoImplicit false

/-!
# Paper II challenge: C59 and C60 (appendix D: the specific-heat fits)

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`IsingGaloisPressure/compare.py`). The proofs are kernel computations on
the data (no `native_decide`).
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

/-! ### Generic facts about the profile -/

/-- The residual sum of squares is nonnegative. -/
lemma chNH_aux_rss_nonneg (vc α : ℝ) (δs : List ℝ) (js : Finset ℕ) (rel : Bool)
    (A : Fin δs.length → ℝ) : 0 ≤ heatRSS vc α δs js rel A :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The residual sums of squares are bounded below. -/
lemma chNH_aux_bdd (vc α : ℝ) (δs : List ℝ) (js : Finset ℕ) (rel : Bool) :
    BddBelow (Set.range (heatRSS vc α δs js rel)) :=
  ⟨0, by rintro _ ⟨A, rfl⟩; exact chNH_aux_rss_nonneg vc α δs js rel A⟩

/-- The profile is at most the residual sum of squares at any amplitudes. -/
lemma chNH_aux_profile_le (vc α : ℝ) (δs : List ℝ) (js : Finset ℕ) (rel : Bool)
    (A : Fin δs.length → ℝ) : heatProfile vc δs js rel α ≤ heatRSS vc α δs js rel A :=
  ciInf_le (chNH_aux_bdd vc α δs js rel) A

/-- A common lower bound of the residual sums of squares bounds the profile. -/
lemma chNH_aux_le_profile {vc α : ℝ} {δs : List ℝ} {js : Finset ℕ} {rel : Bool} {x : ℝ}
    (h : ∀ A, x ≤ heatRSS vc α δs js rel A) : x ≤ heatProfile vc δs js rel α :=
  le_ciInf h

/-- If `u` is orthogonal to every column of `D`, every residual sum of squares is at least
`⟨y, u⟩²/‖u‖²` (Cauchy–Schwarz). -/
theorem chNH_aux_rss_lower {ι κ : Type*} (s : Finset ι) (t : Finset κ) (D : ι → κ → ℝ)
    (y u : ι → ℝ) (hu : ∀ c ∈ t, ∑ i ∈ s, D i c * u i = 0) (A : κ → ℝ) :
    (∑ i ∈ s, y i * u i) ^ 2 ≤
      (∑ i ∈ s, (∑ c ∈ t, A c * D i c - y i) ^ 2) * ∑ i ∈ s, u i ^ 2 := by
  have h0 : ∑ i ∈ s, (∑ c ∈ t, A c * D i c) * u i = 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun c hc ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum]; rw [hu c hc, mul_zero]
  have h1 : ∑ i ∈ s, y i * u i = -∑ i ∈ s, (∑ c ∈ t, A c * D i c - y i) * u i := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, h0]; ring
  rw [h1, neg_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq s _ _

/-- The Cauchy–Schwarz lower bound for the profile: `u` orthogonal to the weighted columns. -/
theorem chNH_aux_lower_bound (vc α : ℝ) (δs : List ℝ) (js : Finset ℕ) (rel : Bool)
    (u : ℕ → ℝ)
    (hu : ∀ i : Fin δs.length,
      ∑ j ∈ js, heatBasis α (δs.get i) j / (if rel then heatTarget vc j else 1) * u j = 0) :
    (∑ j ∈ js, heatTarget vc j / (if rel then heatTarget vc j else 1) * u j) ^ 2 ≤
      heatProfile vc δs js rel α * ∑ j ∈ js, u j ^ 2 := by
  have key : ∀ A, (∑ j ∈ js, heatTarget vc j / (if rel then heatTarget vc j else 1) * u j) ^ 2 ≤
      heatRSS vc α δs js rel A * ∑ j ∈ js, u j ^ 2 := by
    intro A
    have h := chNH_aux_rss_lower js Finset.univ
      (fun j i ↦ heatBasis α (δs.get i) j / (if rel then heatTarget vc j else 1))
      (fun j ↦ heatTarget vc j / (if rel then heatTarget vc j else 1)) u
      (fun i _ ↦ hu i) A
    convert h using 2
    unfold heatRSS
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_div, Finset.sum_div]
    simp only [mul_div_assoc]
  rcases (Finset.sum_nonneg fun j _ ↦ sq_nonneg (u j) :
      0 ≤ ∑ j ∈ js, u j ^ 2).eq_or_lt with h0 | h0
  · have := key (fun _ ↦ 0)
    rw [← h0] at this ⊢
    simpa using this
  · have := chNH_aux_le_profile (vc := vc) (α := α) (δs := δs) (js := js) (rel := rel)
      fun A ↦ (div_le_iff₀ h0).2 (key A)
    exact (div_le_iff₀ h0).1 this

/-- Strict form: if `U ‖u‖² < ⟨y, u⟩²` for an orthogonal `u`, then `U < L(α)`. -/
theorem chNH_aux_lt_profile (vc α : ℝ) (δs : List ℝ) (js : Finset ℕ) (rel : Bool)
    (u : ℕ → ℝ) (U : ℝ)
    (hu : ∀ i : Fin δs.length,
      ∑ j ∈ js, heatBasis α (δs.get i) j / (if rel then heatTarget vc j else 1) * u j = 0)
    (hlt : U * ∑ j ∈ js, u j ^ 2 <
      (∑ j ∈ js, heatTarget vc j / (if rel then heatTarget vc j else 1) * u j) ^ 2) :
    U < heatProfile vc δs js rel α := by
  by_contra h
  rw [not_lt] at h
  have h1 := chNH_aux_lower_bound vc α δs js rel u hu
  have h2 : heatProfile vc δs js rel α * ∑ j ∈ js, u j ^ 2 ≤ U * ∑ j ∈ js, u j ^ 2 :=
    mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun j _ ↦ sq_nonneg (u j))
  linarith


/-! ### Exact rational evaluation at rational exponents -/

/-- `heatBasis` over `ℚ`. -/
def chNH_aux_basisQ (α δ : ℚ) (j : ℕ) : ℚ :=
  (∏ i ∈ Finset.range (j - 1), (α - δ + ((i : ℚ) + 1))) / (j.factorial : ℚ)

/-- `heatBasis` at rational arguments is the cast of `chNH_aux_basisQ`. -/
lemma chNH_aux_basisQ_cast (α δ : ℚ) (j : ℕ) :
    heatBasis α δ j = (chNH_aux_basisQ α δ j : ℝ) := by
  simp [heatBasis, chNH_aux_basisQ]

/-- The fitted coefficient `[v^{2j}] c/k_B · v_c^{2j}` over `ℚ`, from the list of the data. -/
def chNH_aux_Tq (vq : ℚ) (j : ℕ) : ℚ := chND_aux_heatLit.getD (2 * j) 0 * vq ^ (2 * j)

/-- `heatTarget` at a rational `v_c` is the cast of `chNH_aux_Tq` (orders `2j ≤ 32`). -/
lemma chNH_aux_target_cast (vq : ℚ) (j : ℕ) (hj : 2 * j ≤ 32) :
    heatTarget vq j = (chNH_aux_Tq vq j : ℝ) := by
  rw [heatTarget, chND_aux_coeff_heat_table _ hj, chNH_aux_Tq]
  push_cast
  ring

/-- The weight of a residual over `ℚ`. -/
def chNH_aux_wq (vq : ℚ) (rel : Bool) (j : ℕ) : ℚ := if rel then chNH_aux_Tq vq j else 1

/-- The residual weight at a rational `v_c` is the cast of `chNH_aux_wq`. -/
lemma chNH_aux_weight_cast (vq : ℚ) (rel : Bool) (j : ℕ) (hj : 2 * j ≤ 32) :
    (if rel then heatTarget (vq : ℝ) j else 1) = (chNH_aux_wq vq rel j : ℝ) := by
  cases rel <;> simp [chNH_aux_wq, chNH_aux_target_cast vq j hj]

/-- The entries of a list of rationals cast to `ℝ`. -/
lemma chNH_aux_get_map (dq : List ℚ) (i : Fin (dq.map (Rat.cast : ℚ → ℝ)).length) :
    (dq.map (Rat.cast : ℚ → ℝ)).get i = ((dq.getD i 0 : ℚ) : ℝ) := by
  have hi : (i : ℕ) < dq.length := by simpa using i.2
  simp [List.getElem?_eq_getElem hi]

/-- The residual sum of squares over `ℚ`. -/
def chNH_aux_rssQ (vq aq : ℚ) (dq : List ℚ) (js : Finset ℕ) (rel : Bool) (amps : List ℚ) : ℚ :=
  ∑ j ∈ js, ((∑ i ∈ Finset.range dq.length, amps.getD i 0 * chNH_aux_basisQ aq (dq.getD i 0) j -
    chNH_aux_Tq vq j) / chNH_aux_wq vq rel j) ^ 2

/-- `heatRSS` at rational arguments is the cast of `chNH_aux_rssQ`. -/
lemma chNH_aux_rss_cast (vq aq : ℚ) (dq : List ℚ) (js : Finset ℕ) (rel : Bool)
    (amps : List ℚ) (hjs : ∀ j ∈ js, 2 * j ≤ 32) :
    heatRSS vq aq (dq.map Rat.cast) js rel (fun i ↦ ((amps.getD i 0 : ℚ) : ℝ)) =
      (chNH_aux_rssQ vq aq dq js rel amps : ℝ) := by
  unfold heatRSS chNH_aux_rssQ
  push_cast
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [chNH_aux_weight_cast vq rel j (hjs j hj), chNH_aux_target_cast vq j (hjs j hj)]
  congr 3
  simp_rw [chNH_aux_get_map, chNH_aux_basisQ_cast]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ((amps.getD i 0 : ℚ) : ℝ) *
    (chNH_aux_basisQ aq (dq.getD i 0) j : ℝ)), List.length_map]

/-- Upper bound for the profile from a rational evaluation. -/
lemma chNH_aux_profile_le_rat (vq aq : ℚ) (dq : List ℚ) (js : Finset ℕ) (rel : Bool)
    (amps : List ℚ) (U : ℚ) (hjs : ∀ j ∈ js, 2 * j ≤ 32)
    (h : chNH_aux_rssQ vq aq dq js rel amps ≤ U) :
    heatProfile vq (dq.map Rat.cast) js rel aq ≤ U := by
  refine (chNH_aux_profile_le _ _ _ _ _ (fun i ↦ ((amps.getD i 0 : ℚ) : ℝ))).trans ?_
  rw [chNH_aux_rss_cast vq aq dq js rel amps hjs]
  exact_mod_cast h

/-- Strict lower bound for the profile from an exactly orthogonal rational vector. -/
lemma chNH_aux_lt_profile_rat (vq aq : ℚ) (dq : List ℚ) (js : Finset ℕ) (rel : Bool)
    (u : ℕ → ℚ) (U : ℚ) (hjs : ∀ j ∈ js, 2 * j ≤ 32)
    (horth : ∀ i < dq.length,
      ∑ j ∈ js, chNH_aux_basisQ aq (dq.getD i 0) j / chNH_aux_wq vq rel j * u j = 0)
    (hlt : U * ∑ j ∈ js, u j ^ 2 <
      (∑ j ∈ js, chNH_aux_Tq vq j / chNH_aux_wq vq rel j * u j) ^ 2) :
    (U : ℝ) < heatProfile vq (dq.map Rat.cast) js rel aq := by
  refine chNH_aux_lt_profile _ _ _ _ _ (fun j ↦ (u j : ℝ)) _ (fun i ↦ ?_) ?_
  · have hi : (i : ℕ) < dq.length := by simpa using i.2
    have := congrArg (Rat.cast : ℚ → ℝ) (horth i hi)
    push_cast at this
    rw [← this]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [chNH_aux_get_map, chNH_aux_basisQ_cast, chNH_aux_weight_cast vq rel j (hjs j hj)]
  · have e : (∑ j ∈ js, heatTarget vq j / (if rel then heatTarget (vq : ℝ) j else 1) *
        ((u j : ℚ) : ℝ)) = ((∑ j ∈ js, chNH_aux_Tq vq j / chNH_aux_wq vq rel j * u j : ℚ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [chNH_aux_weight_cast vq rel j (hjs j hj), chNH_aux_target_cast vq j (hjs j hj)]
    rw [e]
    exact_mod_cast hlt

/-! ### Unverified exact least squares (only its output is checked) -/

/-- Dot product of lists. -/
def chNH_aux_dot (a b : List ℚ) : ℚ := (List.zipWith (· * ·) a b).sum

/-- A column of a list matrix. -/
def chNH_aux_col (D : List (List ℚ)) (c : ℕ) : List ℚ := D.map fun r ↦ r.getD c 0

/-- One step of Gaussian elimination. -/
def chNH_aux_gaussStep (rows : List (List ℚ)) (c : ℕ) : List (List ℚ) :=
  match (rows.drop c).findIdx? (fun r ↦ r.getD c 0 ≠ 0) with
  | none => rows
  | some p' =>
    let p := c + p'
    let piv := rows.getD p []
    let rows' := (rows.set p (rows.getD c [])).set c piv
    rows'.mapIdx fun i r ↦ if i = c then r else
      let f := r.getD c 0 / piv.getD c 1
      r.zipWith (fun a b ↦ a - f * b) piv

/-- Gauss–Jordan solution of `G x = b`. -/
def chNH_aux_solve (G : List (List ℚ)) (b : List ℚ) : List ℚ :=
  let m := b.length
  let red := (List.range m).foldl chNH_aux_gaussStep (G.zipWith (fun r x ↦ r ++ [x]) b)
  (List.range m).map fun i ↦ (red.getD i []).getD m 0 / (red.getD i []).getD i 1

/-- The weighted design matrix: rows `j ∈ jl`, columns `δ ∈ dq`. -/
def chNH_aux_design (vq aq : ℚ) (dq : List ℚ) (jl : List ℕ) (rel : Bool) : List (List ℚ) :=
  jl.map fun j ↦ dq.map fun δ ↦ chNH_aux_basisQ aq δ j / chNH_aux_wq vq rel j

/-- The weighted data vector. -/
def chNH_aux_yv (vq : ℚ) (jl : List ℕ) (rel : Bool) : List ℚ :=
  jl.map fun j ↦ chNH_aux_Tq vq j / chNH_aux_wq vq rel j

/-- Least-squares amplitudes by the normal equations. -/
def chNH_aux_amps (vq aq : ℚ) (dq : List ℚ) (jl : List ℕ) (rel : Bool) : List ℚ :=
  let D := chNH_aux_design vq aq dq jl rel
  let y := chNH_aux_yv vq jl rel
  let m := dq.length
  chNH_aux_solve ((List.range m).map fun a ↦ (List.range m).map fun b ↦
      chNH_aux_dot (chNH_aux_col D a) (chNH_aux_col D b))
    ((List.range m).map fun a ↦ chNH_aux_dot (chNH_aux_col D a) y)

/-- The least-squares residual `D A - y`. -/
def chNH_aux_resid (vq aq : ℚ) (dq : List ℚ) (jl : List ℕ) (rel : Bool) : List ℚ :=
  let D := chNH_aux_design vq aq dq jl rel
  let A := chNH_aux_amps vq aq dq jl rel
  (D.map fun r ↦ chNH_aux_dot r A).zipWith (· - ·) (chNH_aux_yv vq jl rel)


/-! ### Existence of a minimiser on a bracket -/

/-- `heatBasis` is continuous in the exponent. -/
lemma chNH_aux_basis_continuous (δ : ℝ) (j : ℕ) : Continuous fun α : ℝ ↦ heatBasis α δ j := by
  unfold heatBasis
  fun_prop

/-- The residual sum of squares is jointly continuous in the exponent and the amplitudes. -/
lemma chNH_aux_rss_continuous (vc : ℝ) (δs : List ℝ) (js : Finset ℕ) (rel : Bool) :
    Continuous fun p : ℝ × (Fin δs.length → ℝ) ↦ heatRSS vc p.1 δs js rel p.2 := by
  unfold heatRSS heatBasis
  fun_prop

/-- A uniform bound for the inverse of a continuous family of invertible matrices: every
amplitude vector is bounded by the values of the selected rows. -/
theorem chNH_aux_inverse_bound {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    (S : ℝ → Matrix (Fin n) (Fin n) ℝ) (hS : Continuous S)
    (hdet : ∀ α ∈ Set.Icc a b, (S α).det ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ α ∈ Set.Icc a b, ∀ A : Fin n → ℝ, ∀ i,
      |A i| ≤ M * ∑ k, |(Matrix.mulVec (S α) A) k| := by
  have hent : ∀ i k, ContinuousOn (fun α ↦ (S α)⁻¹ i k) (Set.Icc a b) := by
    intro i k
    have e : ∀ α, (S α)⁻¹ i k = ((S α).det)⁻¹ * (S α).adjugate i k := by
      intro α
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
      rfl
    simp_rw [e]
    refine (hS.matrix_det.continuousOn.inv₀ fun α hα ↦ hdet α hα).mul ?_
    exact ((continuous_apply k).comp ((continuous_apply i).comp hS.matrix_adjugate)).continuousOn
  have hG : ContinuousOn (fun α ↦ ∑ i, ∑ k, |(S α)⁻¹ i k|) (Set.Icc a b) :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun k _ ↦ (hent i k).abs
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a (Set.left_mem_Icc.2 hab))
  have hle : ∀ α ∈ Set.Icc a b, ∀ i k, |(S α)⁻¹ i k| ≤ M := by
    intro α hα i k
    refine le_trans ?_ ((Real.le_norm_self _).trans (hM α hα))
    refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun k _ ↦
      abs_nonneg ((S α)⁻¹ i k)) (Finset.mem_univ i))
    exact Finset.single_le_sum (fun k _ ↦ abs_nonneg ((S α)⁻¹ i k)) (Finset.mem_univ k)
  refine ⟨M, hM0, fun α hα A i ↦ ?_⟩
  have hu : IsUnit (S α).det := isUnit_iff_ne_zero.2 (hdet α hα)
  have hA : Matrix.mulVec (S α)⁻¹ (Matrix.mulVec (S α) A) = A := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  calc |A i| = |∑ k, (S α)⁻¹ i k * (Matrix.mulVec (S α) A) k| := by
        conv_lhs => rw [← hA]
        rfl
    _ ≤ ∑ k, |(S α)⁻¹ i k| * |(Matrix.mulVec (S α) A) k| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp only [abs_mul]
    _ ≤ ∑ k, M * |(Matrix.mulVec (S α) A) k| :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hle α hα i k) (abs_nonneg _)
    _ = M * ∑ k, |(Matrix.mulVec (S α) A) k| := (Finset.mul_sum _ _ _).symm

/-- `|t| ≤ 1 + Y` when `t² ≤ Y`. -/
lemma chNH_aux_abs_le_of_sq_le {t Y : ℝ} (h : t ^ 2 ≤ Y) : |t| ≤ 1 + Y := by
  by_contra h'
  rw [not_le] at h'
  have hY : 0 ≤ Y := (sq_nonneg t).trans h
  have h1 : (1 + Y) ^ 2 < |t| ^ 2 := by
    have : 0 ≤ 1 + Y := by linarith
    nlinarith
  rw [sq_abs] at h1
  nlinarith

/-- A minimiser of the profile on a bracket `[a, b]` whose end points are worse than an upper
bound `U` at an interior point: it lies in `(a, b)`. The amplitudes are confined to a compact box
by a square subsystem `rows` whose determinant does not vanish on `[a, b]`. -/
theorem chNH_aux_exists_min (vc : ℝ) (δs : List ℝ) (js : Finset ℕ) (rel : Bool) {a b m U : ℝ}
    (rows : Fin δs.length → ℕ) (hrows : ∀ k, rows k ∈ js)
    (hw : ∀ j ∈ js, (if rel then heatTarget vc j else 1) ≠ 0)
    (hdet : ∀ α ∈ Set.Icc a b,
      (Matrix.of fun k i ↦ heatBasis α (δs.get i) (rows k)).det ≠ 0)
    (hm : m ∈ Set.Icc a b) (hU : heatProfile vc δs js rel m ≤ U)
    (ha : U < heatProfile vc δs js rel a) (hb : U < heatProfile vc δs js rel b) :
    ∃ α₀ ∈ Set.Ioo a b, heatProfile vc δs js rel α₀ ≤ U ∧
      ∀ α ∈ Set.Icc a b, heatProfile vc δs js rel α₀ ≤ heatProfile vc δs js rel α := by
  classical
  have hab : a ≤ b := hm.1.trans hm.2
  set L := heatProfile vc δs js rel with hL
  set S : ℝ → Matrix (Fin δs.length) (Fin δs.length) ℝ :=
    fun α ↦ Matrix.of fun k i ↦ heatBasis α (δs.get i) (rows k) with hSdef
  have hS : Continuous S :=
    continuous_pi fun k ↦ continuous_pi fun i ↦ chNH_aux_basis_continuous _ _
  obtain ⟨M, hM0, hM⟩ := chNH_aux_inverse_bound hab S hS hdet
  set w : ℕ → ℝ := fun j ↦ if rel then heatTarget vc j else 1 with hwdef
  set Y : ℝ := heatRSS vc a δs js rel 0 with hYdef
  have hY : ∀ α, heatRSS vc α δs js rel 0 = Y := by
    intro α
    simp [hYdef, heatRSS]
  have hY0 : 0 ≤ Y := chNH_aux_rss_nonneg _ _ _ _ _ _
  set Γ : Fin δs.length → ℝ := fun k ↦ |heatTarget vc (rows k)| + |w (rows k)| * (1 + Y)
  set R : ℝ := M * ∑ k, Γ k with hRdef
  have hR0 : 0 ≤ R :=
    mul_nonneg hM0 (Finset.sum_nonneg fun k _ ↦ by positivity)
  -- small residual forces small amplitudes
  have hbox : ∀ α ∈ Set.Icc a b, ∀ A, heatRSS vc α δs js rel A ≤ Y → ∀ i, |A i| ≤ R := by
    intro α hα A hA i
    refine (hM α hα A i).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ ↦ ?_) hM0)
    have hterm : ((∑ i, A i * heatBasis α (δs.get i) (rows k) - heatTarget vc (rows k)) /
        w (rows k)) ^ 2 ≤ Y := by
      refine le_trans ?_ hA
      exact Finset.single_le_sum (f := fun j ↦ ((∑ i, A i * heatBasis α (δs.get i) j -
        heatTarget vc j) / w j) ^ 2) (fun j _ ↦ sq_nonneg _) (hrows k)
    have h1 := chNH_aux_abs_le_of_sq_le hterm
    rw [abs_div, div_le_iff₀ (abs_pos.2 (hw _ (hrows k)))] at h1
    have h2 : (Matrix.mulVec (S α) A) k = ∑ i, A i * heatBasis α (δs.get i) (rows k) := by
      simp only [Matrix.mulVec, dotProduct, hSdef, Matrix.of_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [h2]
    have h3 := abs_sub_abs_le_abs_sub (∑ i, A i * heatBasis α (δs.get i) (rows k))
      (heatTarget vc (rows k))
    simp only [Γ]
    linarith
  set K : Set (ℝ × (Fin δs.length → ℝ)) :=
    Set.Icc a b ×ˢ Set.pi Set.univ fun _ ↦ Set.Icc (-R) R with hKdef
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have h0K : ∀ α ∈ Set.Icc a b, (α, (0 : Fin δs.length → ℝ)) ∈ K := fun α hα ↦
    ⟨hα, fun i _ ↦ ⟨by simp only [Pi.zero_apply]; linarith, by simp only [Pi.zero_apply]; linarith⟩⟩
  obtain ⟨p₀, hp₀K, hp₀⟩ := hK.exists_isMinOn ⟨_, h0K a (Set.left_mem_Icc.2 hab)⟩
    (chNH_aux_rss_continuous vc δs js rel).continuousOn
  rw [isMinOn_iff] at hp₀
  have hlow : ∀ α ∈ Set.Icc a b, heatRSS vc p₀.1 δs js rel p₀.2 ≤ L α := by
    intro α hα
    refine chNH_aux_le_profile fun A ↦ ?_
    by_cases hA : heatRSS vc α δs js rel A ≤ Y
    · exact hp₀ (α, A) ⟨hα, fun i _ ↦ abs_le.1 (hbox α hα A hA i)⟩
    · rw [not_le] at hA
      have := hp₀ (p₀.1, 0) (h0K _ hp₀K.1)
      rw [hY] at this
      linarith
  have hup : L p₀.1 ≤ heatRSS vc p₀.1 δs js rel p₀.2 := chNH_aux_profile_le _ _ _ _ _ _
  have hmU : L p₀.1 ≤ U := hup.trans ((hlow m hm).trans hU)
  refine ⟨p₀.1, ⟨lt_of_le_of_ne hp₀K.1.1 ?_, lt_of_le_of_ne hp₀K.1.2 ?_⟩, hmU,
    fun α hα ↦ hup.trans (hlow α hα)⟩
  · rintro h
    rw [h] at ha
    linarith
  · rintro h
    rw [h] at hmU
    linarith

/-- A minimiser on a bracket that lies inside it is a local minimum. -/
lemma chNH_aux_isLocalMin {f : ℝ → ℝ} {a b α₀ : ℝ} (h : α₀ ∈ Set.Ioo a b)
    (hmin : ∀ α ∈ Set.Icc a b, f α₀ ≤ f α) : IsLocalMin f α₀ :=
  Filter.mem_of_superset (Ioo_mem_nhds h.1 h.2) fun α hα ↦ hmin α (Set.Ioo_subset_Icc_self hα)

/-! ### Integer polynomials (exact Taylor models in the exponent) -/

/-- Sum of two coefficient lists (lowest degree first). -/
def chNH_aux_addZ : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: chNH_aux_addZ p q

/-- A scalar multiple of a coefficient list. -/
def chNH_aux_smulZ (c : ℤ) (p : List ℤ) : List ℤ := p.map fun (a : ℤ) ↦ c * a

/-- Product of two coefficient lists. -/
def chNH_aux_mulZ : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => chNH_aux_addZ (chNH_aux_smulZ a q) (0 :: chNH_aux_mulZ p q)

/-- Difference of two coefficient lists. -/
def chNH_aux_subZ (p q : List ℤ) : List ℤ := chNH_aux_addZ p (chNH_aux_smulZ (-1) q)

/-- The value of a coefficient list at a real point (Horner). -/
def chNH_aux_evZ (p : List ℤ) (x : ℝ) : ℝ :=
  p.foldr (fun (a : ℤ) (acc : ℝ) ↦ (a : ℝ) + x * acc) 0

/-- `Σ_k |p_k| R^k`, a bound for `|p(x)|` on `|x| ≤ R`. -/
def chNH_aux_tailZ (p : List ℤ) (R : ℤ) : ℤ := p.foldr (fun (a acc : ℤ) ↦ |a| + R * acc) 0

@[simp] lemma chNH_aux_evZ_nil (x : ℝ) : chNH_aux_evZ [] x = 0 := rfl

@[simp] lemma chNH_aux_evZ_cons (a : ℤ) (p : List ℤ) (x : ℝ) :
    chNH_aux_evZ (a :: p) x = a + x * chNH_aux_evZ p x := rfl

/-- `chNH_aux_addZ` adds values. -/
lemma chNH_aux_evZ_addZ (p q : List ℤ) (x : ℝ) :
    chNH_aux_evZ (chNH_aux_addZ p q) x = chNH_aux_evZ p x + chNH_aux_evZ q x := by
  induction p generalizing q with
  | nil => simp [chNH_aux_addZ]
  | cons a p ih =>
    cases q with
    | nil => simp [chNH_aux_addZ]
    | cons b q =>
      simp only [chNH_aux_addZ, chNH_aux_evZ_cons, ih]
      push_cast
      ring

/-- `chNH_aux_smulZ` scales values. -/
lemma chNH_aux_evZ_smulZ (c : ℤ) (p : List ℤ) (x : ℝ) :
    chNH_aux_evZ (chNH_aux_smulZ c p) x = c * chNH_aux_evZ p x := by
  induction p with
  | nil => simp [chNH_aux_smulZ]
  | cons a p ih =>
    simp only [chNH_aux_smulZ, List.map_cons, chNH_aux_evZ_cons] at ih ⊢
    rw [ih]
    push_cast
    ring

/-- `chNH_aux_mulZ` multiplies values. -/
lemma chNH_aux_evZ_mulZ (p q : List ℤ) (x : ℝ) :
    chNH_aux_evZ (chNH_aux_mulZ p q) x = chNH_aux_evZ p x * chNH_aux_evZ q x := by
  induction p with
  | nil => simp [chNH_aux_mulZ]
  | cons a p ih =>
    simp only [chNH_aux_mulZ, chNH_aux_evZ_addZ, chNH_aux_evZ_smulZ, chNH_aux_evZ_cons, ih]
    push_cast
    ring

/-- `chNH_aux_subZ` subtracts values. -/
lemma chNH_aux_evZ_subZ (p q : List ℤ) (x : ℝ) :
    chNH_aux_evZ (chNH_aux_subZ p q) x = chNH_aux_evZ p x - chNH_aux_evZ q x := by
  simp only [chNH_aux_subZ, chNH_aux_evZ_addZ, chNH_aux_evZ_smulZ]
  push_cast
  ring

/-- `|p(x)| ≤ Σ_k |p_k| R^k` for `|x| ≤ R`. -/
lemma chNH_aux_abs_evZ_le (p : List ℤ) {x : ℝ} {R : ℤ} (hx : |x| ≤ R) :
    |chNH_aux_evZ p x| ≤ chNH_aux_tailZ p R := by
  have hR : (0 : ℝ) ≤ R := (abs_nonneg x).trans hx
  induction p with
  | nil => simp [chNH_aux_tailZ]
  | cons a p ih =>
    have e : chNH_aux_tailZ (a :: p) R = |a| + R * chNH_aux_tailZ p R := rfl
    rw [chNH_aux_evZ_cons, e]
    push_cast
    calc |(a : ℝ) + x * chNH_aux_evZ p x| ≤ |(a : ℝ)| + |x| * |chNH_aux_evZ p x| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |(a : ℝ)| + R * chNH_aux_tailZ p R := by gcongr

/-- A polynomial is positive on `|x| ≤ R` if its constant term beats the bound of the rest. -/
lemma chNH_aux_evZ_pos (g : List ℤ) {x : ℝ} {R : ℤ} (hx : |x| ≤ R)
    (h : R * chNH_aux_tailZ g.tail R < g.headD 0) : 0 < chNH_aux_evZ g x := by
  have hR : (0 : ℝ) ≤ R := (abs_nonneg x).trans hx
  cases g with
  | nil => simp [chNH_aux_tailZ] at h
  | cons a p =>
    simp only [List.tail_cons, List.headD_cons] at h
    have h1 := chNH_aux_abs_evZ_le p hx
    have h2 : |x * chNH_aux_evZ p x| ≤ R * chNH_aux_tailZ p R := by
      rw [abs_mul]; exact mul_le_mul hx h1 (abs_nonneg _) hR
    have h3 : ((R * chNH_aux_tailZ p R : ℤ) : ℝ) < a := by exact_mod_cast h
    rw [chNH_aux_evZ_cons]
    push_cast at h3
    linarith [neg_abs_le (x * chNH_aux_evZ p x)]

/-- `∏_{i < r} (C - δS + 10¹⁰ (11 + i) + τ)` as a coefficient list in `τ`. -/
@[irreducible] def chNH_aux_eZ (C δS : ℤ) (r : ℕ) : List ℤ :=
  (List.range r).foldr (fun (i : ℕ) (acc : List ℤ) ↦
    chNH_aux_mulZ [C - δS + 10 ^ 10 * (11 + (i : ℤ)), 1] acc) [1]

/-- The value of a product of linear factors built by a fold. -/
lemma chNH_aux_evZ_foldr (g : ℕ → ℤ) (l : List ℕ) (init : List ℤ) (x : ℝ) :
    chNH_aux_evZ (l.foldr (fun (i : ℕ) (acc : List ℤ) ↦ chNH_aux_mulZ [g i, 1] acc) init) x =
      (l.map fun i ↦ (g i : ℝ) + x).prod * chNH_aux_evZ init x := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldr_cons, chNH_aux_evZ_mulZ, ih, List.map_cons, List.prod_cons,
      chNH_aux_evZ_cons, chNH_aux_evZ_nil]
    ring

/-- The value of `chNH_aux_eZ` is the product of its linear factors. -/
lemma chNH_aux_evZ_eZ (C δS : ℤ) (r : ℕ) (x : ℝ) :
    chNH_aux_evZ (chNH_aux_eZ C δS r) x =
      ∏ i ∈ Finset.range r, (((C - δS + 10 ^ 10 * (11 + (i : ℤ)) : ℤ) : ℝ) + x) := by
  rw [chNH_aux_eZ, chNH_aux_evZ_foldr, ← List.prod_toFinset _ List.nodup_range,
    List.toFinset_range]
  simp

/-- The basis functions of rows `11 + r` share the factor of the first ten terms. -/
lemma chNH_aux_basis_factor (C δS : ℤ) (τ : ℝ) (r : ℕ) :
    heatBasis ((C + τ) / 10 ^ 10) (δS / 10 ^ 10) (11 + r) =
      (∏ i ∈ Finset.range 10, ((C + τ) / 10 ^ 10 - δS / 10 ^ 10 + ((i : ℝ) + 1))) *
        chNH_aux_evZ (chNH_aux_eZ C δS r) τ / (10 ^ (10 * r) * ((11 + r).factorial : ℝ)) := by
  rw [chNH_aux_evZ_eZ, heatBasis, show 11 + r - 1 = 10 + r by omega, Finset.prod_range_add]
  have e : ∏ i ∈ Finset.range r, ((C + τ) / 10 ^ 10 - δS / 10 ^ 10 + (((10 + i : ℕ) : ℝ) + 1)) =
      (∏ i ∈ Finset.range r, (((C - δS + 10 ^ 10 * (11 + (i : ℤ)) : ℤ) : ℝ) + τ)) /
        10 ^ (10 * r) := by
    have e1 : ∏ i ∈ Finset.range r, ((C + τ) / 10 ^ 10 - δS / 10 ^ 10 +
        (((10 + i : ℕ) : ℝ) + 1)) = ∏ i ∈ Finset.range r,
          ((((C - δS + 10 ^ 10 * (11 + (i : ℤ)) : ℤ) : ℝ) + τ) / 10 ^ 10) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    rw [e1, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]
  rw [e]
  field_simp

/-! ### The global cells of the selected fit (C59) -/

/-- `tanh K_c ≃ 0.2180942730`. -/
def chNH_aux_vq59 : ℚ := 2180942730 / 10 ^ 10

/-- The correction exponents `0, 0.60` of the selected fit. -/
def chNH_aux_dq59 : List ℚ := [0, 3 / 5]

/-- The common scale of the integer weights. -/
def chNH_aux_lam : ℚ := 204020680877685546875 * 10 ^ 223

/-- The weight of row `11 + r`: `λ T_{11+r} 10^{10 r} (11 + r)!`. -/
def chNH_aux_Wq (r : ℕ) : ℚ :=
  chNH_aux_lam * chNH_aux_Tq chNH_aux_vq59 (11 + r) * 10 ^ (10 * r) * ((11 + r).factorial : ℚ)

/-- The weight of row `11 + r` as an integer. -/
@[irreducible] def chNH_aux_W (r : ℕ) : ℤ := (chNH_aux_Wq r).num

/-- The weights are integers. -/
lemma chNH_aux_W_den : ∀ r < 6, (chNH_aux_Wq r).den = 1 := by decide +kernel

/-- The fitted coefficients of rows `11, …, 16` do not vanish. -/
lemma chNH_aux_T59_ne : ∀ j ∈ Finset.Icc 11 16, chNH_aux_Tq chNH_aux_vq59 j ≠ 0 := by
  decide +kernel

/-- The fitted coefficients of rows `11, …, 16` do not vanish (real form). -/
lemma chNH_aux_target59_ne (j : ℕ) (hj : j ∈ Finset.Icc 11 16) :
    heatTarget (chNH_aux_vq59 : ℝ) j ≠ 0 := by
  have h := Finset.mem_Icc.1 hj
  rw [chNH_aux_target_cast _ _ (by omega)]
  exact_mod_cast chNH_aux_T59_ne j hj

/-- The integer weight of row `11 + r` is `λ T_{11+r} 10^{10 r} (11 + r)!`. -/
lemma chNH_aux_W_cast (r : ℕ) (hr : r < 6) :
    (chNH_aux_W r : ℝ) = (chNH_aux_lam : ℝ) * heatTarget chNH_aux_vq59 (11 + r) *
      10 ^ (10 * r) * ((11 + r).factorial : ℝ) := by
  have h : ((chNH_aux_W r : ℤ) : ℚ) = chNH_aux_Wq r := by
    rw [chNH_aux_W]
    exact Rat.intCast_num_of_den_eq_one (chNH_aux_W_den r hr)
  rw [chNH_aux_target_cast _ _ (by omega)]
  have h' := congrArg (Rat.cast : ℚ → ℝ) h
  push_cast [chNH_aux_Wq] at h'
  exact h'

/-- One weighted term of the orthogonality relation, with the common factor pulled out. -/
lemma chNH_aux_term (C δS : ℤ) (τ : ℝ) (j : ℕ) (hj : j ∈ Finset.Icc 11 16) (v : ℝ) :
    heatBasis ((C + τ) / 10 ^ 10) (δS / 10 ^ 10) j / heatTarget chNH_aux_vq59 j *
        ((chNH_aux_W (j - 11) : ℝ) * v) =
      chNH_aux_lam * (∏ i ∈ Finset.range 10, ((C + τ) / 10 ^ 10 - δS / 10 ^ 10 + ((i : ℝ) + 1))) *
        (chNH_aux_evZ (chNH_aux_eZ C δS (j - 11)) τ * v) := by
  have h := Finset.mem_Icc.1 hj
  have hT := chNH_aux_target59_ne j hj
  obtain ⟨r, rfl⟩ : ∃ r, j = 11 + r := ⟨j - 11, by omega⟩
  rw [show 11 + r - 11 = r by omega] at *
  rw [chNH_aux_basis_factor, chNH_aux_W_cast r (by omega)]
  field_simp

/-- A sum over the rows `11, …, 16`, written out. -/
lemma chNH_aux_sum_Icc (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 11 16, f j = f 11 + f 12 + f 13 + f 14 + f 15 + f 16 := by
  simp [Finset.sum_Icc_succ_top]

/-- A cell `[(C - R)/10¹⁰, (C + R)/10¹⁰]` of exponents with the coefficients of its null
vector. -/
structure chNH_aux_Cell where
  /-- The centre, in units of `10⁻¹⁰`. -/
  C : ℤ
  /-- The radius, in units of `10⁻¹⁰`. -/
  R : ℤ
  /-- The coefficient of the null vector through row 13. -/
  c2 : ℤ
  /-- The coefficient of the null vector through row 14. -/
  c3 : ℤ
  /-- The coefficient of the null vector through row 15. -/
  c4 : ℤ
  /-- The coefficient of the null vector through row 16. -/
  c5 : ℤ

/-- `Σ_l c_l e_l` for the column `δ = 0` (rows `11 + l`, `l = 2, …, 5`). -/
@[irreducible] def chNH_aux_P0Z (c : chNH_aux_Cell) : List ℤ :=
  chNH_aux_addZ (chNH_aux_addZ (chNH_aux_smulZ c.c2 (chNH_aux_eZ c.C 0 2))
    (chNH_aux_smulZ c.c3 (chNH_aux_eZ c.C 0 3))) (chNH_aux_addZ
    (chNH_aux_smulZ c.c4 (chNH_aux_eZ c.C 0 4)) (chNH_aux_smulZ c.c5 (chNH_aux_eZ c.C 0 5)))

/-- `Σ_l c_l e_l` for the column `δ = 0.60`. -/
@[irreducible] def chNH_aux_P1Z (c : chNH_aux_Cell) : List ℤ :=
  chNH_aux_addZ (chNH_aux_addZ (chNH_aux_smulZ c.c2 (chNH_aux_eZ c.C 6000000000 2))
    (chNH_aux_smulZ c.c3 (chNH_aux_eZ c.C 6000000000 3))) (chNH_aux_addZ
    (chNH_aux_smulZ c.c4 (chNH_aux_eZ c.C 6000000000 4))
    (chNH_aux_smulZ c.c5 (chNH_aux_eZ c.C 6000000000 5)))

/-- The entry of row 11 of the null vector. -/
@[irreducible] def chNH_aux_v0Z (c : chNH_aux_Cell) : List ℤ :=
  chNH_aux_subZ (chNH_aux_mulZ (chNH_aux_eZ c.C 0 1) (chNH_aux_P1Z c))
    (chNH_aux_mulZ (chNH_aux_eZ c.C 6000000000 1) (chNH_aux_P0Z c))

/-- The entry of row 12 of the null vector. -/
@[irreducible] def chNH_aux_v1Z (c : chNH_aux_Cell) : List ℤ :=
  chNH_aux_subZ (chNH_aux_mulZ (chNH_aux_eZ c.C 6000000000 0) (chNH_aux_P0Z c))
    (chNH_aux_mulZ (chNH_aux_eZ c.C 0 0) (chNH_aux_P1Z c))

/-- The minor of rows 11, 12 (the entries of rows 13–16 are its multiples). -/
@[irreducible] def chNH_aux_mZ (c : chNH_aux_Cell) : List ℤ :=
  chNH_aux_subZ (chNH_aux_mulZ (chNH_aux_eZ c.C 0 0) (chNH_aux_eZ c.C 6000000000 1))
    (chNH_aux_mulZ (chNH_aux_eZ c.C 0 1) (chNH_aux_eZ c.C 6000000000 0))

/-- `den (Σ u)² - num Σ u²` (with `U = num/den`) as a polynomial in `τ = 10¹⁰ α - C`. -/
@[irreducible] def chNH_aux_gZ (c : chNH_aux_Cell) : List ℤ :=
  let v0 := chNH_aux_v0Z c
  let v1 := chNH_aux_v1Z c
  let m := chNH_aux_mZ c
  let W0 := chNH_aux_W 0
  let W1 := chNH_aux_W 1
  let E := chNH_aux_W 2 * c.c2 + chNH_aux_W 3 * c.c3 + chNH_aux_W 4 * c.c4 + chNH_aux_W 5 * c.c5
  let K := (chNH_aux_W 2 * c.c2) ^ 2 + (chNH_aux_W 3 * c.c3) ^ 2 + (chNH_aux_W 4 * c.c4) ^ 2 +
    (chNH_aux_W 5 * c.c5) ^ 2
  let f := chNH_aux_addZ (chNH_aux_addZ (chNH_aux_smulZ W0 v0) (chNH_aux_smulZ W1 v1))
    (chNH_aux_smulZ E m)
  let q := chNH_aux_addZ (chNH_aux_addZ (chNH_aux_smulZ (W0 ^ 2) (chNH_aux_mulZ v0 v0))
    (chNH_aux_smulZ (W1 ^ 2) (chNH_aux_mulZ v1 v1))) (chNH_aux_smulZ K (chNH_aux_mulZ m m))
  chNH_aux_subZ (chNH_aux_smulZ (10 ^ 20) (chNH_aux_mulZ f f)) (chNH_aux_smulZ 98334056 q)

/-- The check of a cell: the polynomial `chNH_aux_gZ` is positive on `|τ| ≤ R`. -/
def chNH_aux_cellOK (c : chNH_aux_Cell) : Bool :=
  let g := chNH_aux_gZ c
  decide (c.R * chNH_aux_tailZ g.tail c.R < g.headD 0)

/-- The null vector of the cell (rows `11 + r`), as a real function of `τ`. -/
def chNH_aux_vt (c : chNH_aux_Cell) (τ : ℝ) : ℕ → ℝ
  | 0 => chNH_aux_evZ (chNH_aux_v0Z c) τ
  | 1 => chNH_aux_evZ (chNH_aux_v1Z c) τ
  | 2 => c.c2 * chNH_aux_evZ (chNH_aux_mZ c) τ
  | 3 => c.c3 * chNH_aux_evZ (chNH_aux_mZ c) τ
  | 4 => c.c4 * chNH_aux_evZ (chNH_aux_mZ c) τ
  | _ => c.c5 * chNH_aux_evZ (chNH_aux_mZ c) τ

/-- The null vector is orthogonal to both columns. -/
lemma chNH_aux_orth (c : chNH_aux_Cell) (τ : ℝ) (δS : ℤ) (hδ : δS = 0 ∨ δS = 6000000000) :
    ∑ j ∈ Finset.Icc 11 16, heatBasis ((c.C + τ) / 10 ^ 10) (δS / 10 ^ 10) j /
      heatTarget chNH_aux_vq59 j * ((chNH_aux_W (j - 11) : ℝ) * chNH_aux_vt c τ (j - 11)) = 0 := by
  rw [Finset.sum_congr rfl fun j hj ↦ chNH_aux_term c.C δS τ j hj _, ← Finset.mul_sum,
    chNH_aux_sum_Icc]
  simp only [Nat.reduceSub, chNH_aux_vt, chNH_aux_v0Z, chNH_aux_v1Z, chNH_aux_mZ, chNH_aux_P0Z,
    chNH_aux_P1Z, chNH_aux_evZ_subZ, chNH_aux_evZ_mulZ, chNH_aux_evZ_addZ, chNH_aux_evZ_smulZ]
  rcases hδ with rfl | rfl <;> ring

/-- On a cell that passes the check, the profile of the selected fit exceeds `U`. -/
theorem chNH_aux_cell_sound (c : chNH_aux_Cell) (hc : chNH_aux_cellOK c = true) (α : ℝ)
    (h1 : ((c.C - c.R : ℤ) : ℝ) / 10 ^ 10 ≤ α) (h2 : α ≤ ((c.C + c.R : ℤ) : ℝ) / 10 ^ 10) :
    ((98334056 / 10 ^ 20 : ℚ) : ℝ) <
      heatProfile (chNH_aux_vq59 : ℝ) (chNH_aux_dq59.map Rat.cast) (Finset.Icc 11 16) true α := by
  have hchk : c.R * chNH_aux_tailZ (chNH_aux_gZ c).tail c.R < (chNH_aux_gZ c).headD 0 := by
    simp only [chNH_aux_cellOK, decide_eq_true_eq] at hc
    exact hc
  clear hc
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 10 ^ 10 * α - c.C := ⟨_, rfl⟩
  have hα : α = (c.C + τ) / 10 ^ 10 := by rw [hτ]; ring
  have hx : |τ| ≤ c.R := by
    rw [div_le_iff₀ (by norm_num)] at h1
    rw [le_div_iff₀ (by norm_num)] at h2
    push_cast at h1 h2
    rw [abs_le]
    constructor <;> linarith
  have hg := chNH_aux_evZ_pos (chNH_aux_gZ c) hx hchk
  clear hchk
  refine chNH_aux_lt_profile _ _ _ _ _
    (fun j ↦ (chNH_aux_W (j - 11) : ℝ) * chNH_aux_vt c τ (j - 11)) _ (fun i ↦ ?_) ?_
  · rw [chNH_aux_get_map]
    have hi : (i : ℕ) < 2 := by simpa [chNH_aux_dq59] using i.2
    have hδ : (((chNH_aux_dq59.getD i 0 : ℚ) : ℝ) = ((0 : ℤ) : ℝ) / 10 ^ 10) ∨
        (((chNH_aux_dq59.getD i 0 : ℚ) : ℝ) = ((6000000000 : ℤ) : ℝ) / 10 ^ 10) := by
      interval_cases h : (i : ℕ) <;> norm_num [chNH_aux_dq59, h]
    simp only [↓reduceIte]
    rcases hδ with hδ | hδ <;> rw [hδ, hα]
    · exact chNH_aux_orth c τ 0 (Or.inl rfl)
    · exact chNH_aux_orth c τ 6000000000 (Or.inr rfl)
  · simp only [↓reduceIte]
    have e : ∑ j ∈ Finset.Icc 11 16, heatTarget (chNH_aux_vq59 : ℝ) j /
        heatTarget (chNH_aux_vq59 : ℝ) j * ((chNH_aux_W (j - 11) : ℝ) * chNH_aux_vt c τ (j - 11)) =
        ∑ j ∈ Finset.Icc 11 16, (chNH_aux_W (j - 11) : ℝ) * chNH_aux_vt c τ (j - 11) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [div_self (chNH_aux_target59_ne j hj), one_mul]
    rw [e, chNH_aux_sum_Icc, chNH_aux_sum_Icc]
    simp only [Nat.reduceSub, chNH_aux_vt]
    simp only [chNH_aux_gZ, chNH_aux_evZ_addZ, chNH_aux_evZ_subZ, chNH_aux_evZ_mulZ,
      chNH_aux_evZ_smulZ] at hg
    push_cast at hg ⊢
    linear_combination (1 / 10 ^ 20 : ℝ) * hg

/-- The check that the cells cover `[x, X1]` (in units of `10⁻¹⁰`). -/
def chNH_aux_coverOK (x X1 : ℤ) : List chNH_aux_Cell → Bool
  | [] => decide (X1 < x)
  | c :: cs => decide (c.C - c.R ≤ x) && chNH_aux_cellOK c && chNH_aux_coverOK (c.C + c.R) X1 cs

/-- A checked cover bounds the profile of the selected fit from below by `U`. -/
theorem chNH_aux_cover_sound : ∀ (cs : List chNH_aux_Cell) (x X1 : ℤ),
    chNH_aux_coverOK x X1 cs = true → ∀ α : ℝ, (x : ℝ) / 10 ^ 10 ≤ α → α ≤ (X1 : ℝ) / 10 ^ 10 →
      ((98334056 / 10 ^ 20 : ℚ) : ℝ) <
        heatProfile (chNH_aux_vq59 : ℝ) (chNH_aux_dq59.map Rat.cast) (Finset.Icc 11 16) true α
  | [], x, X1, h, α, h1, h2 => by
    simp only [chNH_aux_coverOK, decide_eq_true_eq] at h
    have : (X1 : ℝ) / 10 ^ 10 < (x : ℝ) / 10 ^ 10 := by
      have : (X1 : ℝ) < x := by exact_mod_cast h
      linarith
    linarith
  | c :: cs, x, X1, h, α, h1, h2 => by
    simp only [chNH_aux_coverOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hlo, hc⟩, hrest⟩ := h
    by_cases hα : α ≤ ((c.C + c.R : ℤ) : ℝ) / 10 ^ 10
    · refine chNH_aux_cell_sound c hc α (le_trans ?_ h1) hα
      have : ((c.C - c.R : ℤ) : ℝ) ≤ x := by exact_mod_cast hlo
      linarith
    · exact chNH_aux_cover_sound cs _ X1 hrest α (le_of_lt (not_le.1 hα)) h2

/-- The cells covering `[-0.25, 0.098175]`. -/
def chNH_aux_cellsL : List chNH_aux_Cell := [
    ⟨-1764480313, 735519688,
      -23926614295709862732254809094461458076288530254764382928401,
      -138429124629904060079684527397494477005202531008,
      18677038599208894609797078497330436,
      10000000000000000000000000⟩,
    ⟨-526282969, 502677657,
      -24032538796910181777589878262240510269927960870914541346631,
      -142139312413821796641309557892655220117700435760,
      -7903558007394678219364685949339729,
      10000000000000000000000000⟩,
    ⟨227733516, 251338828,
      -24097772717661641588018494041710825666638859322704422397108,
      -144341660576113096280161920191280590477795306844,
      -23821651721200734596041109561280218,
      10000000000000000000000000⟩,
    ⟨604741758, 125669414,
      -24141456180449993065359741984820616986678592635927017934729,
      -145369111401339097304299002008307561710246821357,
      -31210665244729803584829870336576227,
      10000000000000000000000000⟩,
    ⟨793245879, 62834707,
      -24188016379188873882428159884621449393123987405241269954783,
      -145747567741910666510289261774542515686811065084,
      -33763654375457222314323633991255940,
      10000000000000000000000000⟩,
    ⟨887497939, 31417354,
      -24261553715281025284758667940453447283408114028306979733232,
      -145668273739596325776728836043732254437580414399,
      -32748694328122144816687821796926090,
      10000000000000000000000000⟩,
    ⟨934623970, 15708677,
      -24399835864101558571436800535369835438113661932112070449934,
      -145087843098635523770918205255865857522744561648,
      -27620045732622962133110996805535668,
      10000000000000000000000000⟩,
    ⟨958186985, 7854339,
      -24675503366501693436652944639736322927191297870212960000458,
      -143697818767966244599603631481836025158441686288,
      -15655913653053514667489153797310552,
      10000000000000000000000000⟩,
    ⟨969968493, 3927169,
      -25240766331476710596220696309196652185599978858890752177386,
      -140726732441337686498334370686639303867447688799,
      9779623650732055506747812445637088,
      10000000000000000000000000⟩,
    ⟨975859246, 1963585,
      -26440187641048867939490488003707714787964703684174435637498,
      -134359280749884184802685593346882497720549198806,
      64222880465310223268579712179045159,
      10000000000000000000000000⟩,
    ⟨978804623, 981793,
      -29163122506822414871437396252642059846850777623087216517381,
      -119869386949870926227477550019646472102458323057,
      188077928681398181795909344013887846,
      10000000000000000000000000⟩,
    ⟨980277312, 490896,
      -36408193752667471391590678895817307009290945189411048836609,
      -81294254627599637595266020630113872994783136035,
      517783454230464111640525377874322837,
      10000000000000000000000000⟩,
    ⟨981013656, 245448,
      -68017950241300492148242540092251238558820419067961613860601,
      87025238448900159399819203253455351325665177436,
      1956406899293532438644534456097122931,
      10000000000000000000000000⟩,
    ⟨981418645, 159541,
      -81247236634760161680061287024323699890209813463371395177374,
      707813090372673375707559367249734553583044120292,
      4837047146745817265978023644315347611,
      -10000000000000000000000000⟩,
    ⟨981634025, 55840,
      -13382634465882309911371706512551692383138344983373424970487,
      346434854217244864639161646145122394843661980401,
      1748359201280758542672743539160391605,
      -10000000000000000000000000⟩,
    ⟨981719933, 30068,
      -5715290594313887520659105389010322966205848250507700720955,
      305606538573712585772830910232193170855965383716,
      1399400707037273656924340855610931496,
      -10000000000000000000000000⟩]

/-- The cells covering `[0.098185, 0.42]`. -/
def chNH_aux_cellsR : List chNH_aux_Cell := [
    ⟨981913836, 63837,
      3707339915441995566570894277383584872056653960507150184420,
      255431679902416682994068582229853393159715296270,
      970557253117924115602651048129562917,
      -10000000000000000000000000⟩,
    ⟨982143640, 165968,
      9268780416111521265932042627817513918898454878579425055962,
      225817773292461958560325316966031802042815019527,
      717447412403649512360707475210998084,
      -10000000000000000000000000⟩,
    ⟨982702392, 392784,
      15189858520655970658164191564950390600253011141169866823365,
      194289883532474220123525149757075980401512155605,
      447977659931475699330038028168358127,
      -10000000000000000000000000⟩,
    ⟨983880553, 785377,
      19272886525042467320719224064357388008127675737055765152241,
      172551655310591637692886668659438498986431333572,
      262177610695057839776453675098906764,
      -10000000000000000000000000⟩,
    ⟨986706913, 2040983,
      21814129287529971299798348921406096623140571456361396618014,
      159028877044024670031215732156638510143727588544,
      146588892676605884604780512162247496,
      -10000000000000000000000000⟩,
    ⟨992824680, 4076784,
      23046281256999688353416828315884854006303487458545539904825,
      152487877867421764164172549381233098500707019373,
      90661554587911990121257917315038665,
      -10000000000000000000000000⟩,
    ⟨1007474190, 10572726,
      23656603632321371394854820443910529581767114342755470757256,
      149286293705052714274485549270223538741553524743,
      63245932889769468197731780431276234,
      -10000000000000000000000000⟩,
    ⟨1042905924, 24859008,
      23934705932545897130047627563661014264262345261435317775606,
      147922357874766626882825675576609685179925715663,
      51463385590404294837825180469740710,
      -10000000000000000000000000⟩,
    ⟨1116706104, 48941173,
      24050686995534681423686693983619216910796243572888763190626,
      147548101154411739493622862491125524974516860331,
      48005250898856498013611111836861299,
      -10000000000000000000000000⟩,
    ⟨1288917856, 123270579,
      24114044246158215250929920011422586304224619771200204914262,
      147777154013754187245276679769409329669767017619,
      49363215535827508382773957904825346,
      -10000000000000000000000000⟩,
    ⟨1760664880, 348476446,
      24169299847650653032853334783065490600044939599995185747969,
      149024640605678379044019866160549088641960981199,
      58420877851077140253427177619571634,
      -10000000000000000000000000⟩,
    ⟨3154570663, 1045429338,
      24263646868626081810356562040085294932553215159134124031909,
      152998483500459163853645926144896479227205925037,
      87929960725172785171222670358244987,
      -10000000000000000000000000⟩]

/-- The cells cover `[-0.25, 0.098175]` and pass their checks. -/
lemma chNH_aux_coverL : chNH_aux_coverOK (-2500000000) 981750000 chNH_aux_cellsL = true := by
  decide +kernel

/-- The cells cover `[0.098185, 0.42]` and pass their checks. -/
lemma chNH_aux_coverR : chNH_aux_coverOK 981850000 4200000000 chNH_aux_cellsR = true := by
  decide +kernel

/-! ### Monotonicity of the basis and the square subsystems on the brackets -/

/-- `heatBasis` is nonnegative and increasing in the exponent when all factors are nonnegative. -/
lemma chNH_aux_basis_mono {a α b δ : ℝ} (j : ℕ) (h1 : a ≤ α) (h2 : α ≤ b)
    (h0 : 0 ≤ a - δ + 1) :
    0 ≤ heatBasis a δ j ∧ heatBasis a δ j ≤ heatBasis α δ j ∧
      heatBasis α δ j ≤ heatBasis b δ j := by
  unfold heatBasis
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hnn : ∀ x : ℝ, a ≤ x → ∀ i : ℕ, 0 ≤ x - δ + ((i : ℝ) + 1) := fun x hx i ↦ by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  refine ⟨div_nonneg (Finset.prod_nonneg fun i _ ↦ hnn a le_rfl i) hf.le, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (Finset.prod_le_prod₀ (fun i _ ↦ hnn a le_rfl i)
      fun i _ ↦ by linarith) hf.le
  · exact div_le_div_of_nonneg_right (Finset.prod_le_prod₀ (fun i _ ↦ hnn α h1 i)
      fun i _ ↦ by linarith) hf.le

/-- Monotonicity of a product of three nonnegative factors. -/
lemma chNH_aux_mul3_le {x y z X Y Z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h1 : x ≤ X)
    (h2 : y ≤ Y) (h3 : z ≤ Z) : x * y * z ≤ X * Y * Z :=
  mul_le_mul (mul_le_mul h1 h2 hy (hx.trans h1)) h3 hz
    (mul_nonneg (hx.trans h1) (hy.trans h2))

/-- The rows `11, 16` of the selected fit. -/
def chNH_aux_rows59 (k : Fin (chNH_aux_dq59.map (Rat.cast : ℚ → ℝ)).length) : ℕ := 11 + 5 * k.val

/-- The determinant bound of the selected fit is negative. -/
lemma chNH_aux_det59_check :
    chNH_aux_basisQ (981850000 / 10 ^ 10) 0 11 * chNH_aux_basisQ (981850000 / 10 ^ 10) (3 / 5) 16 -
      chNH_aux_basisQ (981750000 / 10 ^ 10) (3 / 5) 11 *
        chNH_aux_basisQ (981750000 / 10 ^ 10) 0 16 < 0 := by
  decide +kernel

/-- The rows `11, 16` of the selected fit are independent on its bracket. -/
lemma chNH_aux_det59 :
    ∀ α ∈ Set.Icc ((981750000 / 10 ^ 10 : ℚ) : ℝ) ((981850000 / 10 ^ 10 : ℚ) : ℝ),
    (Matrix.of fun k i ↦ heatBasis α ((chNH_aux_dq59.map (Rat.cast : ℚ → ℝ)).get i)
      (chNH_aux_rows59 k)).det ≠ 0 := by
  intro α hα
  change (Matrix.of fun (k i : Fin 2) ↦ heatBasis α
    ((chNH_aux_dq59.map (Rat.cast : ℚ → ℝ)).get i) (chNH_aux_rows59 k)).det ≠ 0
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  change heatBasis α ((0 : ℚ) : ℝ) 11 * heatBasis α ((3 / 5 : ℚ) : ℝ) 16 -
    heatBasis α ((3 / 5 : ℚ) : ℝ) 11 * heatBasis α ((0 : ℚ) : ℝ) 16 ≠ 0
  obtain ⟨n00, l00, u00⟩ := chNH_aux_basis_mono (δ := ((0 : ℚ) : ℝ)) 11 hα.1 hα.2 (by norm_num)
  obtain ⟨n11, l11, u11⟩ :=
    chNH_aux_basis_mono (δ := ((3 / 5 : ℚ) : ℝ)) 16 hα.1 hα.2 (by norm_num)
  obtain ⟨n01, l01, u01⟩ :=
    chNH_aux_basis_mono (δ := ((3 / 5 : ℚ) : ℝ)) 11 hα.1 hα.2 (by norm_num)
  obtain ⟨n10, l10, u10⟩ := chNH_aux_basis_mono (δ := ((0 : ℚ) : ℝ)) 16 hα.1 hα.2 (by norm_num)
  have p1 := mul_le_mul u00 u11 (n11.trans l11) (n00.trans (l00.trans u00))
  have p2 := mul_le_mul l01 l10 n10 (n01.trans l01)
  simp only [chNH_aux_basisQ_cast] at p1 p2
  have hc : ((chNH_aux_basisQ (981850000 / 10 ^ 10) 0 11 : ℚ) : ℝ) *
      chNH_aux_basisQ (981850000 / 10 ^ 10) (3 / 5) 16 -
      chNH_aux_basisQ (981750000 / 10 ^ 10) (3 / 5) 11 *
        chNH_aux_basisQ (981750000 / 10 ^ 10) 0 16 < 0 := by exact_mod_cast chNH_aux_det59_check
  exact ne_of_lt (by linarith)

/-! ### C59 -/

/-- The orders `2j` of the rows up to `16` are at most `32`. -/
lemma chNH_aux_hjs (j0 : ℕ) : ∀ j ∈ Finset.Icc j0 16, 2 * j ≤ 32 := by
  intro j hj
  have := (Finset.mem_Icc.1 hj).2
  omega

/-- The selected fit: `L(0.0981782) ≤ U`. -/
lemma chNH_aux_upper59 :
    chNH_aux_rssQ chNH_aux_vq59 (981782 / 10 ^ 7) chNH_aux_dq59 (Finset.Icc 11 16) true
      (chNH_aux_amps chNH_aux_vq59 (981782 / 10 ^ 7) chNH_aux_dq59 ((List.range 6).map (· + 11))
        true) ≤ 98334056 / 10 ^ 20 := by
  decide +kernel

/-- C59: the selected fit has its minimum over `[-0.25, 0.42]` at an `α` rounding to `0.09818`. -/
theorem chNH_aux_fit59 :
    ∃ α : ℝ, RoundsTo α 9818 5 ∧
      IsLocalMin (heatProfile 0.2180942730 [0, 0.60] (Finset.Icc 11 16) true) α ∧
      IsMinOn (heatProfile 0.2180942730 [0, 0.60] (Finset.Icc 11 16) true)
        (Set.Icc (-0.25) 0.42) α := by
  have hv : (0.2180942730 : ℝ) = (chNH_aux_vq59 : ℝ) := by norm_num [chNH_aux_vq59]
  have hd : ([0, 0.60] : List ℝ) = chNH_aux_dq59.map (Rat.cast : ℚ → ℝ) := by
    norm_num [chNH_aux_dq59]
  rw [hv, hd]
  have hm := chNH_aux_profile_le_rat _ _ _ _ _ _ _ (chNH_aux_hjs 11)
    chNH_aux_upper59
  have hL := chNH_aux_cover_sound _ _ _ chNH_aux_coverL
  have hR := chNH_aux_cover_sound _ _ _ chNH_aux_coverR
  have ha := hL ((981750000 / 10 ^ 10 : ℚ) : ℝ) (by norm_num) (by norm_num)
  have hb := hR ((981850000 / 10 ^ 10 : ℚ) : ℝ) (by norm_num) (by norm_num)
  obtain ⟨α₀, hα₀, hU, hmin⟩ := chNH_aux_exists_min _ _ _ _ chNH_aux_rows59
    (fun k ↦ by
      have hk : k.val < 2 := k.2
      simp only [chNH_aux_rows59, Finset.mem_Icc]
      omega)
    (fun j hj ↦ by simpa using chNH_aux_target59_ne j hj) chNH_aux_det59
    (m := ((981782 / 10 ^ 7 : ℚ) : ℝ)) (by norm_num) hm ha hb
  refine ⟨α₀, ?_, chNH_aux_isLocalMin hα₀ hmin, fun α hα ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hα₀
    unfold RoundsTo
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  · obtain ⟨h1, h2⟩ := hα
    by_cases hlo : α < ((981750000 / 10 ^ 10 : ℚ) : ℝ)
    · have := hL α (by push_cast; linarith) (by push_cast at hlo ⊢; linarith)
      exact hU.trans this.le
    by_cases hhi : ((981850000 / 10 ^ 10 : ℚ) : ℝ) < α
    · have := hR α (by push_cast at hhi ⊢; linarith) (by push_cast; linarith)
      exact hU.trans this.le
    exact hmin α ⟨not_lt.1 hlo, not_lt.1 hhi⟩

/-! ### C60: the end points -/

/-- Bounds for an entry of a square subsystem on a bracket. -/
lemma chNH_aux_entry (aq bq δq : ℚ) (j : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (aq : ℝ) bq)
    (h0 : 0 ≤ aq - δq + 1) :
    0 ≤ (chNH_aux_basisQ aq δq j : ℝ) ∧ (chNH_aux_basisQ aq δq j : ℝ) ≤ heatBasis α δq j ∧
      heatBasis α δq j ≤ chNH_aux_basisQ bq δq j := by
  have h0' : (0 : ℝ) ≤ (aq : ℝ) - δq + 1 := by exact_mod_cast h0
  have := chNH_aux_basis_mono j hα.1 hα.2 h0'
  simpa only [chNH_aux_basisQ_cast] using this

/-- The exponents `0, 0.4, 1` of the low end point fit. -/
def chNH_aux_dqLo : List ℚ := [0, 2 / 5, 1]

/-- The rows `7, 11, 16` of the low end point fit. -/
def chNH_aux_rowsLo (k : Fin (chNH_aux_dqLo.map (Rat.cast : ℚ → ℝ)).length) : ℕ :=
  [7, 11, 16].getD k.val 0

/-- The upper bound for the determinant of rows `7, 11, 16` on the bracket. -/
def chNH_aux_detLoHi (a b : ℚ) : ℚ :=
  chNH_aux_basisQ b 0 7 * chNH_aux_basisQ b (2 / 5) 11 * chNH_aux_basisQ b 1 16 -
    chNH_aux_basisQ a 0 7 * chNH_aux_basisQ a 1 11 * chNH_aux_basisQ a (2 / 5) 16 -
    chNH_aux_basisQ a (2 / 5) 7 * chNH_aux_basisQ a 0 11 * chNH_aux_basisQ a 1 16 +
    chNH_aux_basisQ b (2 / 5) 7 * chNH_aux_basisQ b 1 11 * chNH_aux_basisQ b 0 16 +
    chNH_aux_basisQ b 1 7 * chNH_aux_basisQ b 0 11 * chNH_aux_basisQ b (2 / 5) 16 -
    chNH_aux_basisQ a 1 7 * chNH_aux_basisQ a (2 / 5) 11 * chNH_aux_basisQ a 0 16

/-- The determinant bound of the low end point fit is negative. -/
lemma chNH_aux_detLo_check : chNH_aux_detLoHi (85355 / 10 ^ 6) (85365 / 10 ^ 6) < 0 := by
  decide +kernel

/-- The rows `7, 11, 16` of the low end point fit are independent on its bracket. -/
lemma chNH_aux_detLo : ∀ α ∈ Set.Icc ((85355 / 10 ^ 6 : ℚ) : ℝ) ((85365 / 10 ^ 6 : ℚ) : ℝ),
    (Matrix.of fun k i ↦ heatBasis α ((chNH_aux_dqLo.map (Rat.cast : ℚ → ℝ)).get i)
      (chNH_aux_rowsLo k)).det ≠ 0 := by
  intro α hα
  change (Matrix.of fun (k i : Fin 3) ↦ heatBasis α
    ((chNH_aux_dqLo.map (Rat.cast : ℚ → ℝ)).get i) (chNH_aux_rowsLo k)).det ≠ 0
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  change heatBasis α ((0 : ℚ) : ℝ) 7 * heatBasis α ((2 / 5 : ℚ) : ℝ) 11 *
      heatBasis α ((1 : ℚ) : ℝ) 16 -
    heatBasis α ((0 : ℚ) : ℝ) 7 * heatBasis α ((1 : ℚ) : ℝ) 11 * heatBasis α ((2 / 5 : ℚ) : ℝ) 16 -
    heatBasis α ((2 / 5 : ℚ) : ℝ) 7 * heatBasis α ((0 : ℚ) : ℝ) 11 * heatBasis α ((1 : ℚ) : ℝ) 16 +
    heatBasis α ((2 / 5 : ℚ) : ℝ) 7 * heatBasis α ((1 : ℚ) : ℝ) 11 * heatBasis α ((0 : ℚ) : ℝ) 16 +
    heatBasis α ((1 : ℚ) : ℝ) 7 * heatBasis α ((0 : ℚ) : ℝ) 11 * heatBasis α ((2 / 5 : ℚ) : ℝ) 16 -
    heatBasis α ((1 : ℚ) : ℝ) 7 * heatBasis α ((2 / 5 : ℚ) : ℝ) 11 *
      heatBasis α ((0 : ℚ) : ℝ) 16 ≠ 0
  have e := fun (δq : ℚ) (j : ℕ) (h0 : 0 ≤ (85355 / 10 ^ 6 : ℚ) - δq + 1) ↦
    chNH_aux_entry _ _ δq j hα h0
  obtain ⟨n1, l1, u1⟩ := e 0 7 (by norm_num)
  obtain ⟨n2, l2, u2⟩ := e (2 / 5) 11 (by norm_num)
  obtain ⟨n3, l3, u3⟩ := e 1 16 (by norm_num)
  obtain ⟨n4, l4, u4⟩ := e 1 11 (by norm_num)
  obtain ⟨n5, l5, u5⟩ := e (2 / 5) 16 (by norm_num)
  obtain ⟨n6, l6, u6⟩ := e (2 / 5) 7 (by norm_num)
  obtain ⟨n7, l7, u7⟩ := e 0 11 (by norm_num)
  obtain ⟨n8, l8, u8⟩ := e 0 16 (by norm_num)
  obtain ⟨n9, l9, u9⟩ := e 1 7 (by norm_num)
  have p1 := chNH_aux_mul3_le (n1.trans l1) (n2.trans l2) (n3.trans l3) u1 u2 u3
  have p2 := chNH_aux_mul3_le n1 n4 n5 l1 l4 l5
  have p3 := chNH_aux_mul3_le n6 n7 n3 l6 l7 l3
  have p4 := chNH_aux_mul3_le (n6.trans l6) (n4.trans l4) (n8.trans l8) u6 u4 u8
  have p5 := chNH_aux_mul3_le (n9.trans l9) (n7.trans l7) (n5.trans l5) u9 u7 u5
  have p6 := chNH_aux_mul3_le n9 n2 n8 l9 l2 l8
  have hc : ((chNH_aux_detLoHi (85355 / 10 ^ 6) (85365 / 10 ^ 6) : ℚ) : ℝ) < 0 := by
    exact_mod_cast chNH_aux_detLo_check
  simp only [chNH_aux_detLoHi] at hc
  push_cast at hc
  exact ne_of_lt (by linarith)

/-- The row `7` of the high end point fit. -/
def chNH_aux_rowsHi (_k : Fin (([0] : List ℚ).map (Rat.cast : ℚ → ℝ)).length) : ℕ := 7

/-- The row `7` of the high end point fit does not vanish on its bracket. -/
lemma chNH_aux_detHi : ∀ α ∈ Set.Icc ((117525 / 10 ^ 6 : ℚ) : ℝ) ((117535 / 10 ^ 6 : ℚ) : ℝ),
    (Matrix.of fun k i ↦ heatBasis α ((([0] : List ℚ).map (Rat.cast : ℚ → ℝ)).get i)
      (chNH_aux_rowsHi k)).det ≠ 0 := by
  intro α hα
  change (Matrix.of fun (k i : Fin 1) ↦ heatBasis α
    ((([0] : List ℚ).map (Rat.cast : ℚ → ℝ)).get i) (chNH_aux_rowsHi k)).det ≠ 0
  rw [Matrix.det_fin_one]
  change heatBasis α ((0 : ℚ) : ℝ) 7 ≠ 0
  obtain ⟨-, l, -⟩ := chNH_aux_entry _ _ 0 7 hα (by norm_num)
  have h : (0 : ℚ) < chNH_aux_basisQ (117525 / 10 ^ 6) 0 7 := by decide +kernel
  have h' : (0 : ℝ) < chNH_aux_basisQ (117525 / 10 ^ 6) 0 7 := by exact_mod_cast h
  exact ne_of_gt (h'.trans_le l)

/-- The rows `7, …, 16` as a list. -/
def chNH_aux_jl7 : List ℕ := (List.range 10).map (· + 7)

/-- The low end point fit: `U < L(0.085355)`. -/
lemma chNH_aux_lo_a : ((27484895 / 10 ^ 21 : ℚ) : ℝ) < heatProfile (chNH_aux_vq59 : ℝ)
    (chNH_aux_dqLo.map Rat.cast) (Finset.Icc 7 16) false ((85355 / 10 ^ 6 : ℚ) : ℝ) :=
  chNH_aux_lt_profile_rat _ _ _ _ _ (fun j ↦ (chNH_aux_resid chNH_aux_vq59 (85355 / 10 ^ 6)
    chNH_aux_dqLo chNH_aux_jl7 false).getD (j - 7) 0) _ (chNH_aux_hjs 7)
    (by decide +kernel) (by decide +kernel)

/-- The low end point fit: `U < L(0.085365)`. -/
lemma chNH_aux_lo_b : ((27484895 / 10 ^ 21 : ℚ) : ℝ) < heatProfile (chNH_aux_vq59 : ℝ)
    (chNH_aux_dqLo.map Rat.cast) (Finset.Icc 7 16) false ((85365 / 10 ^ 6 : ℚ) : ℝ) :=
  chNH_aux_lt_profile_rat _ _ _ _ _ (fun j ↦ (chNH_aux_resid chNH_aux_vq59 (85365 / 10 ^ 6)
    chNH_aux_dqLo chNH_aux_jl7 false).getD (j - 7) 0) _ (chNH_aux_hjs 7)
    (by decide +kernel) (by decide +kernel)

/-- The low end point fit: `L(0.0853639) ≤ U`. -/
lemma chNH_aux_lo_m : heatProfile (chNH_aux_vq59 : ℝ) (chNH_aux_dqLo.map Rat.cast)
    (Finset.Icc 7 16) false ((853639 / 10 ^ 7 : ℚ) : ℝ) ≤ ((27484895 / 10 ^ 21 : ℚ) : ℝ) :=
  chNH_aux_profile_le_rat _ _ _ _ _ (chNH_aux_amps chNH_aux_vq59 (853639 / 10 ^ 7) chNH_aux_dqLo
    chNH_aux_jl7 false) _ (chNH_aux_hjs 7) (by decide +kernel)

/-- `tanh K_c ≃ 0.2180978294`. -/
def chNH_aux_vqHi : ℚ := 2180978294 / 10 ^ 10

/-- The high end point fit: `U < L(0.117525)`. -/
lemma chNH_aux_hi_a : ((57912800 / 10 ^ 17 : ℚ) : ℝ) < heatProfile (chNH_aux_vqHi : ℝ)
    (([0] : List ℚ).map Rat.cast) (Finset.Icc 7 16) false ((117525 / 10 ^ 6 : ℚ) : ℝ) :=
  chNH_aux_lt_profile_rat _ _ _ _ _ (fun j ↦ (chNH_aux_resid chNH_aux_vqHi (117525 / 10 ^ 6)
    [0] chNH_aux_jl7 false).getD (j - 7) 0) _ (chNH_aux_hjs 7)
    (by decide +kernel) (by decide +kernel)

/-- The high end point fit: `U < L(0.117535)`. -/
lemma chNH_aux_hi_b : ((57912800 / 10 ^ 17 : ℚ) : ℝ) < heatProfile (chNH_aux_vqHi : ℝ)
    (([0] : List ℚ).map Rat.cast) (Finset.Icc 7 16) false ((117535 / 10 ^ 6 : ℚ) : ℝ) :=
  chNH_aux_lt_profile_rat _ _ _ _ _ (fun j ↦ (chNH_aux_resid chNH_aux_vqHi (117535 / 10 ^ 6)
    [0] chNH_aux_jl7 false).getD (j - 7) 0) _ (chNH_aux_hjs 7)
    (by decide +kernel) (by decide +kernel)

/-- The high end point fit: `L(0.1175288) ≤ U`. -/
lemma chNH_aux_hi_m : heatProfile (chNH_aux_vqHi : ℝ) (([0] : List ℚ).map Rat.cast)
    (Finset.Icc 7 16) false ((1175288 / 10 ^ 7 : ℚ) : ℝ) ≤ ((57912800 / 10 ^ 17 : ℚ) : ℝ) :=
  chNH_aux_profile_le_rat _ _ _ _ _ (chNH_aux_amps chNH_aux_vqHi (1175288 / 10 ^ 7) [0]
    chNH_aux_jl7 false) _ (chNH_aux_hjs 7) (by decide +kernel)

/-- C60 (i): the low end point fit has a local minimum rounding to `0.08536`. -/
theorem chNH_aux_endLo : ∃ α : ℝ, RoundsTo α 8536 5 ∧
    IsLocalMin (heatProfile 0.2180942730 [0, 0.4, 1] (Finset.Icc 7 16) false) α := by
  have hv : (0.2180942730 : ℝ) = (chNH_aux_vq59 : ℝ) := by norm_num [chNH_aux_vq59]
  have hd : ([0, 0.4, 1] : List ℝ) = chNH_aux_dqLo.map (Rat.cast : ℚ → ℝ) := by
    norm_num [chNH_aux_dqLo]
  rw [hv, hd]
  have hrows : ∀ k < 3, [7, 11, 16].getD k 0 ∈ Finset.Icc 7 16 := by decide
  obtain ⟨α₀, hα₀, -, hmin⟩ := chNH_aux_exists_min _ _ _ _ chNH_aux_rowsLo
    (fun k ↦ hrows k.val k.2) (fun j _ ↦ by simp) chNH_aux_detLo
    (m := ((853639 / 10 ^ 7 : ℚ) : ℝ)) (by norm_num) chNH_aux_lo_m chNH_aux_lo_a chNH_aux_lo_b
  refine ⟨α₀, ?_, chNH_aux_isLocalMin hα₀ hmin⟩
  obtain ⟨h1, h2⟩ := hα₀
  unfold RoundsTo
  push_cast at h1 h2 ⊢
  constructor <;> linarith

/-- C60 (iii): the high end point fit has a local minimum rounding to `0.11753`. -/
theorem chNH_aux_endHi : ∃ α : ℝ, RoundsTo α 11753 5 ∧
    IsLocalMin (heatProfile 0.2180978294 [0] (Finset.Icc 7 16) false) α := by
  have hv : (0.2180978294 : ℝ) = (chNH_aux_vqHi : ℝ) := by norm_num [chNH_aux_vqHi]
  have hd : ([0] : List ℝ) = ([0] : List ℚ).map (Rat.cast : ℚ → ℝ) := by norm_num
  rw [hv, hd]
  obtain ⟨α₀, hα₀, -, hmin⟩ := chNH_aux_exists_min _ _ _ _ chNH_aux_rowsHi
    (fun _ ↦ Finset.mem_Icc.2 ⟨le_rfl, by simp [chNH_aux_rowsHi]⟩) (fun j _ ↦ by simp)
    chNH_aux_detHi
    (m := ((1175288 / 10 ^ 7 : ℚ) : ℝ)) (by norm_num) chNH_aux_hi_m chNH_aux_hi_a chNH_aux_hi_b
  refine ⟨α₀, ?_, chNH_aux_isLocalMin hα₀ hmin⟩
  obtain ⟨h1, h2⟩ := hα₀
  unfold RoundsTo
  push_cast at h1 h2 ⊢
  constructor <;> linarith

/-! ### The D.1 estimate at `(δ, w) = (1.00, 5)` -/

/-- The coefficients `c_0, …, c_32` of `χ₂` (C55). -/
def chNH_aux_chiQL : List ℚ := [
  1, 6, 30, 150, 726, 3510, 16710, 79494, 375174, 1769686, 8306862, 38975286, 182265822,
  852063558, 3973784886, 18527532310, 86228667894, 401225368086, 1864308847838, 8660961643254,
  40190947325670, 186475398518726, 864404776466406, 4006394107568934, 18554916271112254,
  85923704942057238, 397637244058624494, 1839992653230056950, 8509528288325589438,
  39350934581190850230, 181885145332015353030, 840628109226856546326, 3883554493872938687622]

/-- `c_r` from the list. -/
def chNH_aux_cq (r : ℕ) : ℚ := chNH_aux_chiQL.getD r 0

/-- `c_r` from the list (C55). -/
lemma chNH_aux_chiCoeff_eq (r : ℕ) (hr : r ≤ 32) : (chiCoeff r : ℝ) = (chNH_aux_cq r : ℝ) := by
  have h := congrArg (fun l : List ℚ ↦ l.getD r 0) susceptibility_coefficients.1
  simp only at h
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range] at h
  rw [h]
  rfl

/-- Enclosure of `ℓ_j`. -/
def chNH_aux_ellI (j : ℕ) : Option NumI.QI :=
  (NumI.QI.pt (chNH_aux_cq (j - 2) ^ 2 / (chNH_aux_cq j * chNH_aux_cq (j - 4)))).log 20

/-- Soundness of `chNH_aux_ellI`. -/
lemma chNH_aux_ellI_sound {j : ℕ} (hj : j ≤ 32) {I : NumI.QI} (h : chNH_aux_ellI j = some I) :
    I.Mem (ellMR j) := by
  have := NumI.QI.mem_log (NumI.QI.mem_pt _) h
  rw [ellMR, chNH_aux_chiCoeff_eq _ (by omega), chNH_aux_chiCoeff_eq _ hj,
    chNH_aux_chiCoeff_eq _ (by omega)]
  push_cast at this
  exact this

/-- Enclosure of `s_j`. -/
def chNH_aux_sI (j : ℕ) : Option NumI.QI :=
  (chNH_aux_ellI j).bind fun e1 ↦ e1.inv.bind fun a ↦
    (chNH_aux_ellI (j - 1)).bind fun e2 ↦ e2.inv.bind fun b ↦ some (a.add b).half

/-- Soundness of `chNH_aux_sI`. -/
lemma chNH_aux_sI_sound {j : ℕ} (hj : j ≤ 32) {I : NumI.QI} (h : chNH_aux_sI j = some I) :
    I.Mem (sMR j) := by
  simp only [chNH_aux_sI, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨e1, he1, a, ha, e2, he2, b, hb, rfl⟩ := h
  exact NumI.QI.mem_half (NumI.QI.mem_add (NumI.QI.mem_inv (chNH_aux_ellI_sound hj he1) ha)
    (NumI.QI.mem_inv (chNH_aux_ellI_sound (by omega) he2) hb))

/-- Enclosure of the modified ratio approximant `M_r`. -/
def chNH_aux_MI (r : ℕ) : Option NumI.QI :=
  (chNH_aux_sI r).bind fun s ↦ (chNH_aux_sI (r - 2)).bind fun s2 ↦
    ((s.add s2).div ((s.mul (s.sub s2)).add (s.mul (s.sub s2)))).bind fun e ↦
      (e.exp 20).bind fun ex ↦
        ((NumI.QI.pt (chNH_aux_cq (r - 2) * chNH_aux_cq (r - 3) /
          (chNH_aux_cq r * chNH_aux_cq (r - 1)))).root 4).bind fun rt ↦ some (rt.mul ex)

/-- Soundness of `chNH_aux_MI`. -/
lemma chNH_aux_MI_sound {r : ℕ} (hr : r ≤ 32) {I : NumI.QI} (h : chNH_aux_MI r = some I) :
    I.Mem (modRatio r) := by
  simp only [chNH_aux_MI, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨s, hs, s2, hs2, e, he, ex, hex, rt, hrt, rfl⟩ := h
  have hs' := chNH_aux_sI_sound hr hs
  have hs2' := chNH_aux_sI_sound (by omega) hs2
  have hden : ((s.mul (s.sub s2)).add (s.mul (s.sub s2))).Mem
      (2 * sMR r * (sMR r - sMR (r - 2))) := by
    have := NumI.QI.mem_add (NumI.QI.mem_mul hs' (NumI.QI.mem_sub hs' hs2'))
      (NumI.QI.mem_mul hs' (NumI.QI.mem_sub hs' hs2'))
    convert this using 1
    ring
  have he' := NumI.QI.mem_div (NumI.QI.mem_add hs' hs2') hden he
  have hrt' := NumI.QI.mem_root (NumI.QI.mem_pt _) hrt
  push_cast at hrt'
  rw [modRatio, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num, chNH_aux_chiCoeff_eq _ (by omega),
    chNH_aux_chiCoeff_eq _ (by omega), chNH_aux_chiCoeff_eq _ hr,
    chNH_aux_chiCoeff_eq _ (by omega)]
  exact NumI.QI.mem_mul hrt' (NumI.QI.mem_exp he' hex)

/-- The orders `32 - p, 30 - p, …` (five of them). -/
def chNH_aux_ordersL (p : ℕ) : List ℕ := (List.range 5).map fun i ↦ 32 - p - 2 * i

/-- The last five orders of parity `p` as a list. -/
lemma chNH_aux_lastOrders_eq (p : ℕ) : lastOrders 5 p = (chNH_aux_ordersL p).toFinset := by
  ext a
  simp [lastOrders, chNH_aux_ordersL]

/-- `M_r` with a default. -/
def chNH_aux_MIt (r : ℕ) : NumI.QI := (chNH_aux_MI r).getD ⟨0, 0⟩

/-- The point `r^{-2}`. -/
def chNH_aux_XI (r : ℕ) : NumI.QI := NumI.QI.pt (1 / (r : ℚ) ^ 2)

/-- Enclosure of the estimate for `(δ, w) = (1, 5)`. -/
def chNH_aux_vcI : Option NumI.QI :=
  (NumI.lsI (chNH_aux_ordersL 0) chNH_aux_XI chNH_aux_MIt).bind fun e ↦
    (NumI.lsI (chNH_aux_ordersL 1) chNH_aux_XI chNH_aux_MIt).bind fun o ↦ some (e.add o).half

/-- Soundness of the interval least-squares intercept for `δ = 1`, `w = 5`. -/
lemma chNH_aux_fit_sound {p : ℕ} (hp : p ≤ 1)
    (hok : (chNH_aux_ordersL p).all (fun r ↦ (chNH_aux_MI r).isSome) = true) {I : NumI.QI}
    (h : NumI.lsI (chNH_aux_ordersL p) chNH_aux_XI chNH_aux_MIt = some I) :
    I.Mem (parityIntercept 1.00 5 p) := by
  simp only [List.all_eq_true, Option.isSome_iff_exists] at hok
  have hnd : (chNH_aux_ordersL p).Nodup :=
    (List.nodup_range).map_on fun a ha b hb hab ↦ by
      simp only [List.mem_range] at ha hb
      omega
  have hmem : ∀ r ∈ chNH_aux_ordersL p, 20 ≤ r ∧ r ≤ 32 := fun r hr ↦ by
    simp only [chNH_aux_ordersL, List.mem_map, List.mem_range] at hr
    obtain ⟨i, hi, rfl⟩ := hr
    omega
  have := NumI.lsI_sound hnd (x := fun r ↦ (r : ℝ) ^ (-1 - (1.00 : ℝ))) (y := modRatio)
    (fun r hr ↦ ?_) (fun r hr ↦ ?_) h
  · rw [parityIntercept, chNH_aux_lastOrders_eq]
    exact this
  · have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    rw [show (-1 - (1.00 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0,
      Real.rpow_natCast]
    have := NumI.QI.mem_pt (1 / (r : ℚ) ^ 2)
    push_cast at this
    simpa [chNH_aux_XI] using this
  · obtain ⟨J, hJ⟩ := hok r hr
    simp only [chNH_aux_MIt, hJ, Option.getD_some]
    exact chNH_aux_MI_sound (hmem r hr).2 hJ

/-- The kernel check of the enclosure of the D.1 estimate at `(1.00, 5)`. -/
lemma chNH_aux_vc_check :
    (chNH_aux_ordersL 0).all (fun r ↦ (chNH_aux_MI r).isSome) = true ∧
      (chNH_aux_ordersL 1).all (fun r ↦ (chNH_aux_MI r).isSome) = true ∧
      NumI.checkIn chNH_aux_vcI (21809782936 / 10 ^ 11) (21809782940 / 10 ^ 11) = true := by
  decide +kernel

/-- C60 (ii): the D.1 estimate at `(δ, w) = (1.00, 5)` rounds to `0.2180978294`. -/
theorem chNH_aux_d1 : RoundsTo (tanhKcEst 1.00 5) 2180978294 10 := by
  obtain ⟨h0, h1, hc⟩ := chNH_aux_vc_check
  have h := NumI.checkIn_sound (x := tanhKcEst 1.00 5) (fun I hI ↦ ?_) hc
  · unfold RoundsTo
    push_cast at h ⊢
    constructor <;> linarith [h.1, h.2]
  · simp only [chNH_aux_vcI, Option.bind_eq_some_iff, Option.some.injEq] at hI
    obtain ⟨e, he, o, ho, rfl⟩ := hI
    exact NumI.QI.mem_half (NumI.QI.mem_add (chNH_aux_fit_sound (by norm_num) h0 he)
      (chNH_aux_fit_sound (by norm_num) h1 ho))

/-- **C59 (appendix D.2, the specific-heat fit `α ≃ 0.09818`).** With `tanh K_c` replaced by the
estimate `0.2180942730` of (eq:critical-coupling), the fit of (eq:heat-fit) with `δ ∈ {0, 0.60}`
to the six coefficients of orders `22, 24, …, 32` (`j = 11, …, 16`) with relative residuals: its
profile `L(α)` (the least residual over the amplitudes) attains its minimum over the exponents
scanned by ref. [DataSet], `-0.25 ≤ α ≤ 0.42`, at an `α` that rounds to `0.09818`, and this is a
local minimum of `L`. -/
theorem specific_heat_exponent_fit :
    ∃ α : ℝ, RoundsTo α 9818 5 ∧
      IsLocalMin (heatProfile 0.2180942730 [0, 0.60] (Finset.Icc 11 16) true) α ∧
      IsMinOn (heatProfile 0.2180942730 [0, 0.60] (Finset.Icc 11 16) true)
        (Set.Icc (-0.25) 0.42) α :=
  chNH_aux_fit59

/-- **C60 (appendix D.2, the end points of the specific-heat range `[0.08536, 0.11753]`; partial).**
The two fits of ref. [DataSet] that give the end points: (i) at `tanh K_c = 0.2180942730`, the
fit with `δ ∈ {0, 0.4, 1}` to the ten coefficients `j = 7, …, 16` with absolute residuals has a
local minimum of its profile at an `α` that rounds to `0.08536`; (ii) the estimate of D.1 with
`(δ, w) = (1.00, 5)` (the higher `K_c`, `k_B T_c/J ≃ 4.51145322`) rounds to `0.2180978294`, and at
that value the fit with `δ = 0` alone to `j = 7, …, 16` with absolute residuals has a local minimum
at an `α` that rounds to `0.11753`.

Partial: that no other fit of the family gives a value outside the range is not stated. Both end
points come from fits with absolute residuals, a variation the paper does not list ("varying the
corrections, the fitted interval and the critical coupling"). -/
theorem specific_heat_range_endpoints :
    (∃ α : ℝ, RoundsTo α 8536 5 ∧
        IsLocalMin (heatProfile 0.2180942730 [0, 0.4, 1] (Finset.Icc 7 16) false) α) ∧
      RoundsTo (tanhKcEst 1.00 5) 2180978294 10 ∧
      ∃ α : ℝ, RoundsTo α 11753 5 ∧
        IsLocalMin (heatProfile 0.2180978294 [0] (Finset.Icc 7 16) false) α :=
  ⟨chNH_aux_endLo, chNH_aux_d1, chNH_aux_endHi⟩

end IsingGalois
