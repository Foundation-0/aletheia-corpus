import Conjectures.RandomCayleyIndependence.Independence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The second moment of the largest weight of an independent set

Edge colours are retained independently with probability `q`.  For every fixed weight vector the
largest weight of an independent set has second moment at most `C B(Δ/q) ‖a‖²`, where
`B(t) = t log² (2t)`, with no dependence on the number of vertices.
-/

namespace RandomCayleyIndependence

open Finset Matrix

set_option linter.unusedSectionVars false

variable {V γ : Type*} [Fintype V] [DecidableEq V] [Fintype γ] [DecidableEq γ]

instance (f : Sym2 V → γ) (ξ : γ → Bool) : DecidablePred (IsIndep f ξ) := fun I => by
  unfold IsIndep; infer_instance

/-- The independent subsets of `B`. -/
def indepSets (f : Sym2 V → γ) (ξ : γ → Bool) (B : Finset V) : Finset (Finset V) :=
  B.powerset.filter (IsIndep f ξ)

/-- The independence number of the graph induced on `B`. -/
def alpha (f : Sym2 V → γ) (ξ : γ → Bool) (B : Finset V) : ℕ := (indepSets f ξ B).sup card

lemma empty_mem_indepSets (f : Sym2 V → γ) (ξ : γ → Bool) (B : Finset V) :
    ∅ ∈ indepSets f ξ B := by simp [indepSets, IsIndep]

lemma mem_indepSets {f : Sym2 V → γ} {ξ : γ → Bool} {B S : Finset V} :
    S ∈ indepSets f ξ B ↔ S ⊆ B ∧ IsIndep f ξ S := by simp [indepSets]

lemma exists_alpha (f : Sym2 V → γ) (ξ : γ → Bool) (B : Finset V) :
    ∃ S ⊆ B, IsIndep f ξ S ∧ S.card = alpha f ξ B := by
  obtain ⟨S, hS, h⟩ := exists_mem_eq_sup _ ⟨_, empty_mem_indepSets f ξ B⟩ card
  rw [mem_indepSets] at hS
  exact ⟨S, hS.1, hS.2, h.symm⟩

lemma card_le_alpha {f : Sym2 V → γ} {ξ : γ → Bool} {B S : Finset V} (hS : S ⊆ B)
    (h : IsIndep f ξ S) : S.card ≤ alpha f ξ B :=
  le_sup (f := card) (mem_indepSets.2 ⟨hS, h⟩)

lemma alpha_le_card (f : Sym2 V → γ) (ξ : γ → Bool) (B : Finset V) : alpha f ξ B ≤ B.card :=
  Finset.sup_le fun _ hS => card_le_card (mem_indepSets.1 hS).1

/-- The largest total weight `∑ |a v|` of an independent set. -/
noncomputable def weight (f : Sym2 V → γ) (ξ : γ → Bool) (a : V → ℝ) : ℝ :=
  (indepSets f ξ univ).sup' ⟨_, empty_mem_indepSets f ξ univ⟩ fun S => ∑ v ∈ S, |a v|

lemma le_weight {f : Sym2 V → γ} {ξ : γ → Bool} {S : Finset V} (h : IsIndep f ξ S) (a : V → ℝ) :
    ∑ v ∈ S, |a v| ≤ weight f ξ a :=
  le_sup' (fun S => ∑ v ∈ S, |a v|) (mem_indepSets.2 ⟨subset_univ _, h⟩)

lemma exists_weight (f : Sym2 V → γ) (ξ : γ → Bool) (a : V → ℝ) :
    ∃ S, IsIndep f ξ S ∧ ∑ v ∈ S, |a v| = weight f ξ a := by
  obtain ⟨S, hS, h⟩ := exists_mem_eq_sup' ⟨_, empty_mem_indepSets f ξ univ⟩
    fun S => ∑ v ∈ S, |a v|
  exact ⟨S, (mem_indepSets.1 hS).2, h.symm⟩

lemma weight_nonneg (f : Sym2 V → γ) (ξ : γ → Bool) (a : V → ℝ) : 0 ≤ weight f ξ a := by
  obtain ⟨S, _, h⟩ := exists_weight f ξ a
  rw [← h]; exact sum_nonneg fun _ _ => abs_nonneg _

/-- Removing colours keeps independent sets independent. -/
lemma IsIndep.mono {f : Sym2 V → γ} {ξ ξ' : γ → Bool} {S : Finset V} (h : IsIndep f ξ S)
    (hle : ∀ c, ξ' c = true → ξ c = true) : IsIndep f ξ' S := by
  intro v hv w hw hne
  have := h v hv w hw hne
  by_contra hc
  rw [Bool.not_eq_false] at hc
  rw [hle _ hc] at this
  exact absurd this (by decide)

lemma weight_mono {f : Sym2 V → γ} {ξ ξ' : γ → Bool} (hle : ∀ c, ξ' c = true → ξ c = true)
    (a : V → ℝ) : weight f ξ a ≤ weight f ξ' a := by
  obtain ⟨S, hS, h⟩ := exists_weight f ξ a
  rw [← h]; exact le_weight (hS.mono hle) a

/-! ### General facts on expectations -/

lemma Ex_comm {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (p q : ℝ)
    (F : (ι → Bool) → (κ → Bool) → ℝ) :
    Ex p (fun a => Ex q (fun b => F a b)) = Ex q (fun b => Ex p (fun a => F a b)) := by
  unfold Ex
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

lemma sq_Ex_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (f : (ι → Bool) → ℝ) (k : ℕ) : (Ex p f) ^ (2 * k) ≤ Ex p (fun ξ => f ξ ^ (2 * k)) := by
  have even : ∀ x : ℝ, |x| ^ (2 * k) = x ^ (2 * k) := fun x => (even_two_mul k).pow_abs x
  rw [← even]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_Ex_le h0 h1 f) _).trans ?_
  refine (pow_Ex_le h0 h1 (fun _ => abs_nonneg _) _).trans_eq ?_
  simp only [even]

/-! ### The first estimate on the independence number: matrix moments -/

section Matrices

variable (f : Sym2 V → γ) (B : Finset V)

/-- The adjacency matrix of colour `c` on the vertex set `B`. -/
def classMatrix (c : γ) : Matrix B B ℝ :=
  of fun v w => if (v:V) ≠ w ∧ f s((v:V), w) = c then 1 else 0

lemma classMatrix_symm (c : γ) : (classMatrix f B c)ᵀ = classMatrix f B c := by
  ext v w
  simp only [classMatrix, transpose_apply, of_apply, ne_comm, Sym2.eq_swap]

/-- A combination of the colour matrices. -/
def combo (t : γ → ℝ) : Matrix B B ℝ := ∑ c, t c • classMatrix f B c

lemma combo_symm (t : γ → ℝ) : (combo f B t)ᵀ = combo f B t := by
  simp [combo, transpose_sum, transpose_smul, classMatrix_symm]

lemma combo_apply (t : γ → ℝ) (v w : B) :
    combo f B t v w = if (v:V) ≠ w then t (f s((v:V), w)) else 0 := by
  rw [combo, Matrix.sum_apply]
  split_ifs with h
  · have hvw : ¬ v = w := fun e => h (congrArg Subtype.val e)
    simp [classMatrix, hvw]
  · have hvw : v = w := Subtype.ext (not_not.1 h)
    simp [classMatrix, hvw]

lemma qf_combo (t : γ → ℝ) (u : B → ℝ) :
    qf (combo f B t) u = ∑ c, t c * qf (classMatrix f B c) u := by
  unfold qf combo
  rw [sum_mulVec, dotProduct_sum]
  exact sum_congr rfl fun c _ => by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

variable {f B}

/-- The normalised indicator of an independent set tests the centred matrix. -/
lemma test_indep {ξ : γ → Bool} {S : Finset V} (hS : S ⊆ B) (hI : IsIndep f ξ S)
    (hpos : 0 < S.card) (q : ℝ) :
    ∃ u : B → ℝ, u ⬝ᵥ u = 1 ∧
      qf (combo f B fun c => bit (ξ c) - q) u = -(q * ((S.card:ℝ) - 1)) := by
  set T : Finset B := S.subtype (· ∈ B) with hT
  have hTc : T.card = S.card := by
    rw [hT, card_subtype, filter_true_of_mem fun x hx => hS hx]
  set h : ℝ := (S.card:ℝ) with hh
  have h0 : 0 < h := by rw [hh]; exact_mod_cast hpos
  set s : ℝ := (√h)⁻¹ with hs
  have hss : s * s = h⁻¹ := by rw [hs, ← mul_inv, Real.mul_self_sqrt h0.le]
  refine ⟨fun v => if v ∈ T then s else 0, ?_, ?_⟩
  · unfold dotProduct
    simp only [ite_mul, zero_mul, mul_ite, mul_zero]
    have : ∀ x : B, (if x ∈ T then if x ∈ T then s * s else 0 else 0)
        = if x ∈ T then h⁻¹ else 0 := by
      intro x; split <;> simp [hss]
    simp_rw [this]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, hTc, ← hh, mul_inv_cancel₀ h0.ne']
  · have inner : ∀ v ∈ T, ∑ w ∈ T, combo f B (fun c => bit (ξ c) - q) v w = -(q * (h - 1)) := by
      intro v hv
      have e : ∀ w ∈ T, combo f B (fun c => bit (ξ c) - q) v w = if v ≠ w then -q else 0 := by
        intro w hw
        rw [combo_apply]
        rw [hT, mem_subtype] at hv hw
        by_cases hvw : v = w
        · subst hvw; simp
        · have hvw' : (v:V) ≠ w := fun e => hvw (Subtype.ext e)
          rw [ite_eq_left hvw', ite_eq_left hvw, hI _ hv _ hw hvw']
          simp [bit]
      rw [sum_congr rfl e, ← sum_filter, filter_ne, sum_const, card_erase_of_mem hv, hTc,
        nsmul_eq_mul, Nat.cast_sub (by omega), ← hh]
      push_cast; ring
    have mv : ∀ v : B, (combo f B (fun c => bit (ξ c) - q) *ᵥ fun w => if w ∈ T then s else 0) v
        = s * ∑ w ∈ T, combo f B (fun c => bit (ξ c) - q) v w := by
      intro v
      unfold mulVec dotProduct
      simp only [mul_ite, mul_zero]
      rw [sum_ite_mem, univ_inter, mul_sum]
      exact sum_congr rfl fun w _ => mul_comm _ _
    unfold qf dotProduct
    simp only [mv, ite_mul, zero_mul]
    rw [sum_ite_mem, univ_inter]
    have : ∀ v ∈ T, s * (s * ∑ w ∈ T, combo f B (fun c => bit (ξ c) - q) v w)
        = h⁻¹ * -(q * (h - 1)) := by
      intro v hv
      rw [inner v hv, ← mul_assoc, hss]
    rw [sum_congr rfl this, sum_const, hTc, nsmul_eq_mul, ← hh]
    field_simp

/-- The degree of `v` in the selected graph on `B`. -/
def degB (f : Sym2 V → γ) (ξ : γ → Bool) (B : Finset V) (v : V) : ℕ :=
  (B.filter fun w => w ≠ v ∧ ξ (f s(v, w)) = true).card

/-- The maximal degree. -/
def maxDeg (f : Sym2 V → γ) (ξ : γ → Bool) (B : Finset V) : ℕ := B.sup (degB f ξ B)

/-- The number of neighbours of `v` through colour `c`. -/
def colourCount (f : Sym2 V → γ) (B : Finset V) (v : V) (c : γ) : ℕ :=
  (B.filter fun w => w ≠ v ∧ f s(v, w) = c).card

lemma sum_colourCount (v : V) (g : γ → ℝ) :
    ∑ c, (colourCount f B v c : ℝ) * g c = ∑ w ∈ B.filter (· ≠ v), g (f s(v, w)) := by
  have : ∀ c, (colourCount f B v c : ℝ) * g c
      = ∑ w ∈ B.filter (· ≠ v), if f s(v, w) = c then g c else 0 := by
    intro c
    rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, colourCount]
  simp_rw [this]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => by simp

lemma sum_colourCount_bit (ξ : γ → Bool) (v : V) :
    ∑ c, (colourCount f B v c : ℝ) * bit (ξ c) = degB f ξ B v := by
  rw [sum_colourCount, degB, natCast_card_filter, sum_filter]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : w ≠ v <;> simp [h, bit]

lemma sum_colourCount_le (v : V) : ∑ c, (colourCount f B v c : ℝ) ≤ B.card := by
  have := sum_colourCount (f := f) (B := B) v (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul] at this
  rw [this]
  exact_mod_cast card_filter_le _ _

lemma row_classMatrix (v : B) (c : γ) :
    ∑ w : B, classMatrix f B c v w = colourCount f B v c := by
  simp only [classMatrix, of_apply]
  rw [sum_coe_sort B (fun w => if (v:V) ≠ w ∧ f s((v:V), w) = c then (1:ℝ) else 0), sum_boole,
    colourCount]
  congr 2
  exact filter_congr fun w _ => by rw [ne_comm]

lemma colourCount_le {Δ : ℕ} (hf : LocalDegreeLE f Δ) (v : V) (c : γ) :
    colourCount f B v c ≤ Δ :=
  (card_le_card (filter_subset_filter _ (subset_univ B))).trans (hf v c)

/-- Schur's test for a symmetric matrix with nonnegative entries. -/
lemma qf_le_of_row {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ} (hN : Nᵀ = N)
    (h0 : ∀ i j, 0 ≤ N i j) {v : ℝ} (hr : ∀ i, ∑ j, N i j ≤ v) (x : ι → ℝ) :
    qf N x ≤ v * (x ⬝ᵥ x) := by
  have e : qf N x = ∑ i, ∑ j, x i * (N i j * x j) := by
    unfold qf dotProduct mulVec dotProduct
    exact sum_congr rfl fun i _ => mul_sum _ _ _
  have sym : ∑ i, ∑ j, N i j * x j ^ 2 = ∑ i, ∑ j, N i j * x i ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show N j i = N i j by conv_lhs => rw [← hN, transpose_apply]]
  have step : qf N x ≤ ∑ i, ∑ j, (N i j * x i ^ 2 / 2 + N i j * x j ^ 2 / 2) := by
    rw [e]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    nlinarith [mul_nonneg (h0 i j) (sq_nonneg (x i - x j))]
  have e2 : ∑ i, ∑ j, (N i j * x i ^ 2 / 2 + N i j * x j ^ 2 / 2)
      = ∑ i, ∑ j, N i j * x i ^ 2 := by
    simp_rw [sum_add_distrib, ← sum_div]
    rw [sym]; ring
  refine step.trans (e2.le.trans ?_)
  unfold dotProduct
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_mul, ← sq]
  exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)

/-- The variance matrix of the symmetrised sum. -/
lemma variance_le {Δ : ℕ} (hf : LocalDegreeLE f Δ) (ξ ξ' : γ → Bool) (x : B → ℝ) :
    qf (∑ c, ((bit (ξ c) - bit (ξ' c)) • classMatrix f B c)
        * ((bit (ξ c) - bit (ξ' c)) • classMatrix f B c)) x
      ≤ (Δ * ((maxDeg f ξ B : ℝ) + maxDeg f ξ' B)) * (x ⬝ᵥ x) := by
  set w : γ → ℝ := fun c => bit (ξ c) + bit (ξ' c) with hw
  set N : Matrix B B ℝ := ∑ c, w c • (classMatrix f B c * classMatrix f B c) with hN
  have qsum : ∀ t : γ → ℝ, qf (∑ c, t c • (classMatrix f B c * classMatrix f B c)) x
      = ∑ c, t c * qf (classMatrix f B c * classMatrix f B c) x := by
    intro t
    unfold qf
    rw [sum_mulVec, dotProduct_sum]
    exact sum_congr rfl fun c _ => by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have le1 : qf (∑ c, ((bit (ξ c) - bit (ξ' c)) • classMatrix f B c)
        * ((bit (ξ c) - bit (ξ' c)) • classMatrix f B c)) x ≤ qf N x := by
    have e : ∀ c, ((bit (ξ c) - bit (ξ' c)) • classMatrix f B c)
        * ((bit (ξ c) - bit (ξ' c)) • classMatrix f B c)
        = (bit (ξ c) - bit (ξ' c)) ^ 2 • (classMatrix f B c * classMatrix f B c) := by
      intro c
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
    simp_rw [e]
    rw [hN, qsum, qsum]
    refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ ?_
    · simp only [hw]
      cases ξ c <;> cases ξ' c <;> norm_num [bit]
    · rw [qf_sq (classMatrix_symm f B c)]
      exact sum_nonneg fun i _ => mul_self_nonneg _ |>.trans_eq (by ring)
  have Msym : Nᵀ = N := by
    simp [hN, transpose_sum, transpose_smul, classMatrix_symm]
  have w0 : ∀ c, 0 ≤ w c := fun c => add_nonneg (bit_nonneg _) (bit_nonneg _)
  have M0 : ∀ c i j, 0 ≤ classMatrix f B c i j := by
    intro c i j
    simp only [classMatrix, of_apply]; split <;> norm_num
  have N0 : ∀ i j, 0 ≤ N i j := by
    intro i j
    rw [hN, Matrix.sum_apply]
    refine sum_nonneg fun c _ => mul_nonneg (w0 c) ?_
    rw [Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (M0 c i k) (M0 c k j)
  refine le1.trans (qf_le_of_row Msym N0 (fun i => ?_) x)
  have row : ∑ j, N i j ≤ ∑ c, w c * (Δ * colourCount f B i c) := by
    simp_rw [hN, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [sum_comm]
    refine sum_le_sum fun c _ => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (w0 c)
    simp_rw [Matrix.mul_apply]
    rw [sum_comm, ← row_classMatrix i c, mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [← mul_sum, mul_comm (Δ:ℝ), row_classMatrix]
    refine mul_le_mul_of_nonneg_left ?_ (M0 c i k)
    exact_mod_cast colourCount_le hf _ _
  refine row.trans ?_
  have e : ∑ c, w c * (Δ * (colourCount f B i c : ℝ))
      = Δ * ((degB f ξ B i : ℝ) + degB f ξ' B i) := by
    rw [← sum_colourCount_bit ξ (i:V), ← sum_colourCount_bit ξ' (i:V), ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun c _ => by simp only [hw]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
  · exact_mod_cast le_sup (f := degB f ξ B) i.2
  · exact_mod_cast le_sup (f := degB f ξ' B) i.2

/-- Moments of the degrees. -/
lemma Ex_deg_pow {Δ : ℕ} (hΔ : 0 < Δ) (hf : LocalDegreeLE f Δ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {k : ℕ} (hk : 0 < k) (v : V) :
    Ex q (fun ξ : γ → Bool => (degB f ξ B v : ℝ) ^ k)
      ≤ (Real.exp 2 * (k * Δ + q * B.card)) ^ k := by
  have hΔR : (0:ℝ) < Δ := by exact_mod_cast hΔ
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  set r : ℝ := q * B.card / Δ with hr
  have r0 : 0 ≤ r := by positivity
  set lam : ℝ := k / (k + r) with hlam
  have lam0 : 0 < lam := div_pos hkR (by linarith)
  have lam1 : lam ≤ 1 := by rw [hlam, div_le_one (by linarith)]; linarith
  set n : γ → ℝ := fun c => colourCount f B v c with hn
  have n0 : ∀ c, 0 ≤ n c := fun c => Nat.cast_nonneg _
  have nΔ : ∀ c, n c ≤ Δ := fun c => by
    simp only [hn]; exact_mod_cast colourCount_le hf v c
  have pt : ∀ ξ : γ → Bool, (degB f ξ B v : ℝ) ^ k
      ≤ ((Δ:ℝ) * (k / lam)) ^ k * ∏ c, Real.exp (lam / Δ * n c * bit (ξ c)) := by
    intro ξ
    set d : ℝ := (degB f ξ B v : ℝ) with hd
    have d0 : 0 ≤ d := Nat.cast_nonneg _
    have ex : ∏ c, Real.exp (lam / Δ * n c * bit (ξ c)) = Real.exp (lam * d / Δ) := by
      rw [← Real.exp_sum]
      congr 1
      rw [hd, ← sum_colourCount_bit ξ v, mul_sum, sum_div]
      exact sum_congr rfl fun c _ => by simp only [hn]; ring
    rw [ex]
    set z : ℝ := lam * d / Δ / k with hz
    have z0 : 0 ≤ z := by positivity
    have h1 : z ^ k ≤ Real.exp (lam * d / Δ) := by
      have h2 : z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
      refine (pow_le_pow_left₀ z0 h2 k).trans_eq ?_
      rw [← Real.exp_nat_mul, hz]
      congr 1; field_simp
    have e : d = (Δ:ℝ) * (k / lam) * z := by
      have a := lam0.ne'
      have b := hΔR.ne'
      have c := hkR.ne'
      clear_value d lam
      rw [hz]; field_simp
    clear_value d z
    conv_lhs => rw [e]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h1
      (pow_nonneg (mul_nonneg hΔR.le (div_nonneg hkR.le lam0.le)) k)
  refine (Ex_mono hq0 hq1 pt).trans ?_
  rw [Ex_const_mul, Ex_prod q (fun c b => Real.exp (lam / Δ * n c * bit b))]
  have each : ∀ c, q * Real.exp (lam / Δ * n c * bit true)
      + (1 - q) * Real.exp (lam / Δ * n c * bit false) ≤ Real.exp (2 * q * (lam / Δ) * n c) := by
    intro c
    set z := lam / Δ * n c with hz
    have z0 : 0 ≤ z := mul_nonneg (by positivity) (n0 c)
    have z1 : z ≤ 1 := by
      rw [hz, div_mul_eq_mul_div, div_le_one hΔR]
      exact (mul_le_of_le_one_left (n0 c) lam1).trans (nΔ c)
    have e1 : bit true = 1 := rfl
    have e2 : bit false = 0 := rfl
    rw [e1, e2, mul_one, mul_zero, Real.exp_zero, mul_one]
    have h1 := (abs_le.1 (Real.abs_exp_sub_one_le (x := z) (by rwa [abs_of_nonneg z0]))).2
    rw [abs_of_nonneg z0] at h1
    have h2 := Real.add_one_le_exp (2 * q * z)
    have h3 : 2 * q * (lam / Δ) * n c = 2 * q * z := by rw [hz]; ring
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_left h1 hq0]
  have prodle : ∏ c, (q * Real.exp (lam / Δ * n c * bit true)
      + (1 - q) * Real.exp (lam / Δ * n c * bit false)) ≤ Real.exp (2 * k) := by
    refine (prod_le_prod₀ (fun c _ => add_nonneg (mul_nonneg hq0 (Real.exp_pos _).le)
      (mul_nonneg (by linarith) (Real.exp_pos _).le)) fun c _ => each c).trans ?_
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.2
    rw [← mul_sum]
    have h1 : ∑ c, n c ≤ B.card := by simp only [hn]; exact sum_colourCount_le v
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have h2 : lam * r ≤ k := by
      rw [hlam, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    have e : 2 * q * (lam / Δ) * B.card = 2 * (lam * r) := by rw [hr]; ring
    rw [e]; linarith
  refine (mul_le_mul_of_nonneg_left prodle
    (pow_nonneg (mul_nonneg hΔR.le (div_nonneg hkR.le lam0.le)) k)).trans_eq ?_
  have e : (Δ:ℝ) * (k / lam) = k * Δ + q * B.card := by
    rw [hlam, hr]
    have : (k:ℝ) + q * B.card / Δ ≠ 0 := by rw [← hr]; positivity
    field_simp
  have e2 : Real.exp (2 * k) = Real.exp 2 ^ k := by
    rw [mul_comm, Real.exp_nat_mul]
  rw [e, e2, ← mul_pow, mul_comm]

lemma Ex_maxDeg_pow {Δ : ℕ} (hΔ : 0 < Δ) (hf : LocalDegreeLE f Δ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {k : ℕ} (hk : 0 < k) :
    Ex q (fun ξ : γ → Bool => (maxDeg f ξ B : ℝ) ^ k)
      ≤ B.card * (Real.exp 2 * (k * Δ + q * B.card)) ^ k := by
  have pt : ∀ ξ : γ → Bool, (maxDeg f ξ B : ℝ) ^ k ≤ ∑ v ∈ B, (degB f ξ B v : ℝ) ^ k := by
    intro ξ
    rcases B.eq_empty_or_nonempty with h | h
    · have : maxDeg f ξ B = 0 := by rw [maxDeg, h, sup_empty]; rfl
      rw [this, Nat.cast_zero, zero_pow hk.ne']
      exact sum_nonneg fun _ _ => by positivity
    · obtain ⟨v, hv, e⟩ := exists_mem_eq_sup B h (degB f ξ B)
      rw [maxDeg, e]
      exact single_le_sum (f := fun v => (degB f ξ B v : ℝ) ^ k) (fun _ _ => by positivity) hv
  refine (Ex_mono hq0 hq1 pt).trans ?_
  rw [Ex_sum]
  refine (sum_le_sum fun v _ => Ex_deg_pow hΔ hf hq0 hq1 hk v).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]

end Matrices

/-- Symmetrisation: swapping the two samples in the coordinates with a negative sign. -/
lemma Ex_symmetrise (q : ℝ) (F : (γ → ℝ) → ℝ) (s : γ → Bool) :
    Ex q (fun ξ : γ → Bool => Ex q (fun ξ' : γ → Bool =>
        F fun c => sg (s c) * (bit (ξ c) - bit (ξ' c))))
      = Ex q (fun ξ : γ → Bool => Ex q (fun ξ' : γ → Bool => F fun c => bit (ξ c) - bit (ξ' c))) := by
  have pair : ∀ G : (γ → Bool) → (γ → Bool) → ℝ, Ex q (fun a => Ex q (fun b => G a b))
      = ∑ x : (γ → Bool) × (γ → Bool), wt q x.1 * wt q x.2 * G x.1 x.2 := by
    intro G
    unfold Ex
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => by
      rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
  rw [pair, pair]
  let φ : (γ → Bool) × (γ → Bool) → (γ → Bool) × (γ → Bool) := fun x =>
    (fun c => if s c then x.1 c else x.2 c, fun c => if s c then x.2 c else x.1 c)
  have inv : Function.Involutive φ := by
    intro x
    refine Prod.ext (funext fun c => ?_) (funext fun c => ?_) <;>
      simp only [φ] <;> split <;> rfl
  refine Fintype.sum_equiv (inv.toPerm φ) _ _ fun x => ?_
  have w : wt q (φ x).1 * wt q (φ x).2 = wt q x.1 * wt q x.2 := by
    unfold wt
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun c _ => ?_
    simp only [φ]
    by_cases h : s c = true <;> simp [h, mul_comm]
  have d : (fun c => bit ((φ x).1 c) - bit ((φ x).2 c))
      = fun c => sg (s c) * (bit (x.1 c) - bit (x.2 c)) := by
    funext c
    simp only [φ]
    cases s c
    · simp only [Bool.false_eq_true, ite_false, sg]; ring
    · simp only [ite_true, sg]; ring
  change _ = wt q (φ x).1 * wt q (φ x).2 * F fun c => bit ((φ x).1 c) - bit ((φ x).2 c)
  rw [w, d]

section Moments

variable {f : Sym2 V → γ} {B : Finset V}

/-- The high moment of the independence number. -/
lemma Ex_alpha_moment {Δ : ℕ} (hΔ : 0 < Δ) (hf : LocalDegreeLE f Δ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {k : ℕ} (hk : 0 < k) :
    Ex q (fun ξ : γ → Bool => (q * ((alpha f ξ B - 1 : ℕ) : ℝ)) ^ (2 * k))
      ≤ 2 * (B.card:ℝ) ^ 2 * (4 * k * Δ * (Real.exp 2 * (k * Δ + q * B.card))) ^ k := by
  set d : (γ → Bool) → (γ → Bool) → γ → ℝ := fun ξ ξ' c => bit (ξ c) - bit (ξ' c) with hd
  set F : (γ → ℝ) → ℝ := fun t => trace (combo f B t ^ (2 * k)) with hF
  have tr0 : ∀ t : γ → ℝ, 0 ≤ F t := by
    intro t
    have e : combo f B t ^ (2 * k) = (combo f B t ^ k)ᵀ * combo f B t ^ k := by
      rw [transpose_pow, combo_symm, two_mul, pow_add]
    simp only [hF, e, trace, diag_apply, Matrix.mul_apply, transpose_apply]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_self_nonneg _
  have step1 : ∀ ξ : γ → Bool, (q * ((alpha f ξ B - 1 : ℕ) : ℝ)) ^ (2 * k)
      ≤ Ex q (fun ξ' => F (d ξ ξ')) := by
    intro ξ
    rcases Nat.lt_or_ge (alpha f ξ B) 2 with h | h
    · rw [show alpha f ξ B - 1 = 0 by omega, Nat.cast_zero, mul_zero, zero_pow (by omega)]
      exact Ex_nonneg hq0 hq1 fun _ => tr0 _
    obtain ⟨S, hS, hI, hc⟩ := exists_alpha f ξ B
    obtain ⟨u, hu, hq⟩ := test_indep hS hI (by omega) q
    have mean : qf (combo f B fun c => bit (ξ c) - q) u
        = Ex q (fun ξ' => qf (combo f B (d ξ ξ')) u) := by
      simp_rw [qf_combo]
      rw [Ex_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [Ex_mul_const]
      simp only [hd]
      rw [Ex_sub, Ex_const, Ex_bit]
    have e : (q * ((alpha f ξ B - 1 : ℕ) : ℝ)) ^ (2 * k)
        = (qf (combo f B fun c => bit (ξ c) - q) u) ^ (2 * k) := by
      rw [hq, (even_two_mul k).neg_pow, hc, Nat.cast_sub (by omega), Nat.cast_one]
    rw [e, mean]
    refine (sq_Ex_le hq0 hq1 _ k).trans (Ex_mono hq0 hq1 fun ξ' => ?_)
    exact qf_pow_le_trace (combo_symm f B _) hu k
  refine (Ex_mono hq0 hq1 step1).trans ?_
  -- symmetrisation
  have sym : Ex q (fun ξ : γ → Bool => Ex q (fun ξ' => F (d ξ ξ')))
      = Ex q (fun ξ : γ → Bool => Ex q (fun ξ' =>
          Ex (1 / 2) (fun s : γ → Bool => F fun c => sg (s c) * d ξ ξ' c))) := by
    have inner : ∀ ξ : γ → Bool, Ex q (fun ξ' : γ → Bool =>
        Ex (1 / 2) (fun s : γ → Bool => F fun c => sg (s c) * d ξ ξ' c))
        = Ex (1 / 2) (fun s : γ → Bool => Ex q (fun ξ' : γ → Bool =>
            F fun c => sg (s c) * d ξ ξ' c)) := fun ξ => Ex_comm _ _ _
    simp_rw [inner]
    rw [Ex_comm q (1 / 2)]
    have : ∀ s : γ → Bool, Ex q (fun ξ : γ → Bool => Ex q (fun ξ' : γ → Bool =>
          F fun c => sg (s c) * d ξ ξ' c))
        = Ex q (fun ξ : γ → Bool => Ex q (fun ξ' => F (d ξ ξ'))) :=
      fun s => Ex_symmetrise q F s
    simp_rw [this]
    rw [Ex_const]
  rw [sym]
  set D : (γ → Bool) → ℝ := fun ξ => (maxDeg f ξ B : ℝ) with hD
  have D0 : ∀ ξ, 0 ≤ D ξ := fun _ => Nat.cast_nonneg _
  set K : ℝ := (4 * k * Δ) ^ k * B.card with hK
  have K0 : 0 ≤ K := by positivity
  have step2 : ∀ ξ ξ' : γ → Bool, Ex (1 / 2) (fun s : γ → Bool => F fun c => sg (s c) * d ξ ξ' c)
      ≤ K * (D ξ ^ k + D ξ' ^ k) := by
    intro ξ ξ'
    set A : γ → Matrix B B ℝ := fun c => d ξ ξ' c • classMatrix f B c with hA
    have e : ∀ s : γ → Bool, combo f B (fun c => sg (s c) * d ξ ξ' c) = rad A s := by
      intro s
      unfold combo rad
      exact sum_congr rfl fun c _ => by rw [hA, smul_smul]
    simp only [hF, e]
    have m := moment_bound (A := A) (fun c => by rw [hA]; simp [classMatrix_symm])
      (v := Δ * (D ξ + D ξ')) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (D0 _) (D0 _)))
      (fun x => variance_le hf ξ ξ' x) k
    refine m.trans ?_
    rw [Fintype.card_coe]
    have two : (D ξ + D ξ') ^ k ≤ 2 ^ k * (D ξ ^ k + D ξ' ^ k) := by
      have h1 : D ξ + D ξ' ≤ 2 * max (D ξ) (D ξ') := by
        have := le_max_left (D ξ) (D ξ')
        have := le_max_right (D ξ) (D ξ')
        linarith
      refine (pow_le_pow_left₀ (add_nonneg (D0 _) (D0 _)) h1 k).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases le_total (D ξ) (D ξ') with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg (D0 _) _)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg (D0 _) _)
    have e2 : (2 * k * ((Δ:ℝ) * (D ξ + D ξ'))) ^ k = (2 * k * Δ) ^ k * (D ξ + D ξ') ^ k := by
      rw [← mul_pow]; congr 1; ring
    have e3 : ((4:ℝ) * k * Δ) ^ k = (2 * k * Δ) ^ k * 2 ^ k := by
      rw [← mul_pow]; congr 1; ring
    rw [e2, hK, e3]
    have := mul_le_mul_of_nonneg_left two (show (0:ℝ) ≤ (2 * k * Δ) ^ k by positivity)
    refine (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)).trans_eq ?_
    ring
  refine (Ex_mono hq0 hq1 fun ξ => Ex_mono hq0 hq1 fun ξ' => step2 ξ ξ').trans ?_
  have i1 : ∀ ξ : γ → Bool, Ex q (fun ξ' : γ → Bool => K * (D ξ ^ k + D ξ' ^ k))
      = K * (D ξ ^ k + Ex q (fun ξ' => D ξ' ^ k)) := by
    intro ξ
    rw [Ex_const_mul, Ex_add, Ex_const]
  simp_rw [i1]
  rw [Ex_const_mul, Ex_add, Ex_const]
  have m := Ex_maxDeg_pow (B := B) hΔ hf hq0 hq1 hk
  refine (mul_le_mul_of_nonneg_left (add_le_add m m) K0).trans_eq ?_
  rw [hK, mul_pow (4 * (k:ℝ) * Δ)]
  ring

/-- The first estimate, from the matrix moments. -/
theorem Ex_alpha_sq_first {Δ : ℕ} (hΔ : 0 < Δ) (hf : LocalDegreeLE f Δ) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) :
    Ex q (fun ξ : γ → Bool => (alpha f ξ B : ℝ) ^ 2)
      ≤ 11000 * (Δ / q) * B.card * Real.log (2 * B.card) := by
  rcases Nat.eq_zero_or_pos B.card with hb | hb
  · have e : ∀ ξ : γ → Bool, (alpha f ξ B : ℝ) ^ 2 = 0 := by
      intro ξ
      have := alpha_le_card f ξ B
      rw [show alpha f ξ B = 0 by omega]; simp
    simp only [e, hb, Ex_const, Nat.cast_zero, mul_zero, zero_mul, le_refl]
  set b : ℝ := (B.card : ℝ) with hbdef
  have b1 : 1 ≤ b := by rw [hbdef]; exact_mod_cast hb
  set l : ℝ := Real.log (2 * b) with hl
  have l69 : 0.69 < l := by
    refine lt_of_lt_of_le (by norm_num) (Real.log_two_gt_d9.le.trans ?_)
    exact Real.log_le_log two_pos (by linarith)
  set t : ℝ := Δ / q with ht
  have t1 : 1 ≤ t := by
    rw [ht, le_div_iff₀ hq0, one_mul]
    exact hq1.trans (by exact_mod_cast hΔ)
  have tl : 0.69 ≤ t * l := by
    have := mul_le_mul t1 l69.le (by norm_num) (by linarith)
    linarith
  have al : ∀ ξ : γ → Bool, (alpha f ξ B : ℝ) ≤ b := fun ξ => by
    rw [hbdef]; exact_mod_cast alpha_le_card f ξ B
  rcases lt_or_ge b (t * l) with hsmall | hbig
  · refine (Ex_mono hq0.le hq1 (g := fun _ => b * (t * l)) fun ξ => ?_).trans ?_
    · have h0 : (0:ℝ) ≤ alpha f ξ B := Nat.cast_nonneg _
      rw [sq]
      exact mul_le_mul (al ξ) ((al ξ).trans hsmall.le) h0 (by linarith)
    · rw [Ex_const]
      have : 0 ≤ b * (t * l) := mul_nonneg (by linarith) (by linarith)
      nlinarith
  set k : ℕ := ⌈l⌉₊ with hk
  have k0 : 0 < k := Nat.ceil_pos.2 (by linarith)
  have kl : l ≤ k := Nat.le_ceil l
  have kl' : (k:ℝ) ≤ 2.5 * l := by
    have := Nat.ceil_lt_add_one (show 0 ≤ l by linarith)
    rw [← hk] at this
    linarith
  set Y : (γ → Bool) → ℝ := fun ξ => (q * ((alpha f ξ B - 1 : ℕ) : ℝ)) ^ 2 with hY
  have m := Ex_alpha_moment (B := B) hΔ hf hq0.le hq1 k0
  rw [← hbdef] at m
  have pm := pow_Ex_le (p := q) hq0.le hq1 (f := Y) (fun _ => sq_nonneg _) k
  have e1 : (fun ξ => Y ξ ^ k) = fun ξ => (q * ((alpha f ξ B - 1 : ℕ) : ℝ)) ^ (2 * k) := by
    funext ξ; rw [hY, ← pow_mul]
  rw [e1] at pm
  set R : ℝ := 600 * k * Δ * (k * Δ + q * b) with hR
  have R0 : 0 ≤ R := by positivity
  have big : 2 * b ^ 2 * (4 * k * Δ * (Real.exp 2 * (k * Δ + q * b))) ^ k ≤ R ^ k := by
    have h2b : 2 * b ≤ Real.exp k := by
      rw [← Real.exp_log (show 0 < 2 * b by linarith), ← hl]
      exact Real.exp_le_exp.2 kl
    have h3 : 2 * b ^ 2 ≤ Real.exp 3 ^ k := by
      have : 2 * b ^ 2 ≤ Real.exp k ^ 3 := by
        refine le_trans ?_ (pow_le_pow_left₀ (by linarith) h2b 3)
        nlinarith [mul_le_mul_of_nonneg_left b1 (sq_nonneg b)]
      refine this.trans_eq ?_
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    have e5 : Real.exp 3 * Real.exp 2 ≤ 150 := by
      rw [← Real.exp_add, show (3:ℝ) + 2 = ((5:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
      refine (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 5).trans (by norm_num)
    have : 0 ≤ 4 * (k:ℝ) * Δ * (k * Δ + q * b) := by positivity
    have := mul_le_mul_of_nonneg_right e5 this
    rw [hR]
    linarith
  have EY : Ex q Y ≤ R :=
    (pow_le_pow_iff_left₀ (Ex_nonneg hq0.le hq1 fun _ => sq_nonneg _) R0 k0.ne').1
      (pm.trans (m.trans big))
  have pt : ∀ ξ : γ → Bool, (alpha f ξ B : ℝ) ^ 2 ≤ 2 / q ^ 2 * Y ξ + 2 := by
    intro ξ
    have e : 2 / q ^ 2 * Y ξ = 2 * ((alpha f ξ B - 1 : ℕ) : ℝ) ^ 2 := by
      rw [hY]; field_simp
    rw [e]
    rcases Nat.eq_zero_or_pos (alpha f ξ B) with h | h
    · rw [h]; norm_num
    · rw [Nat.cast_sub h, Nat.cast_one]
      nlinarith [sq_nonneg ((alpha f ξ B : ℝ) - 2)]
  refine (Ex_mono hq0.le hq1 pt).trans ?_
  rw [Ex_add, Ex_const_mul, Ex_const]
  refine (add_le_add (mul_le_mul_of_nonneg_left EY (by positivity)) le_rfl).trans ?_
  have eR : 2 / q ^ 2 * R = 1200 * ((k:ℝ) ^ 2 * t ^ 2 + k * t * b) := by
    rw [hR, ht]; field_simp; ring
  rw [eR]
  have l0 : 0 ≤ l := by linarith
  have t0 : 0 ≤ t := by linarith
  have k0' : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have h1 : (k:ℝ) ^ 2 * t ^ 2 ≤ 6.25 * (t * l) * b := by
    have a1 := pow_le_pow_left₀ k0' kl' 2
    have a2 := mul_le_mul_of_nonneg_right a1 (sq_nonneg t)
    have a3 := mul_le_mul_of_nonneg_left hbig (show 0 ≤ 6.25 * (t * l) by positivity)
    nlinarith
  have h2 : (k:ℝ) * t * b ≤ 2.5 * (t * l) * b := by
    have := mul_le_mul_of_nonneg_right kl' (show 0 ≤ t * b by positivity)
    nlinarith
  have h3 : (2:ℝ) ≤ 3 * (t * l * b) := by
    have := mul_le_mul tl b1 zero_le_one (by positivity)
    nlinarith
  have : 0 ≤ t * l * b := by positivity
  nlinarith

/-- The second estimate, from the rectangle theorem. -/
theorem Ex_alpha_sq_second {Δ : ℕ} (hΔ : 0 < Δ) (hf : LocalDegreeLE f Δ) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) :
    Ex q (fun ξ : γ → Bool => (alpha f ξ B : ℝ) ^ 2)
      ≤ 5 * 10 ^ 28 * (Δ / q) ^ 3 * Real.log (2 * B.card) ^ 4 := by
  rcases Nat.eq_zero_or_pos B.card with hb | hb
  · have e : ∀ ξ : γ → Bool, (alpha f ξ B : ℝ) ^ 2 = 0 := by
      intro ξ
      have := alpha_le_card f ξ B
      rw [show alpha f ξ B = 0 by omega]; simp
    simp [e, hb, Ex_const]
  set b : ℝ := (B.card : ℝ) with hbdef
  have b1 : 1 ≤ b := by rw [hbdef]; exact_mod_cast hb
  set l : ℝ := Real.log (2 * b) with hl
  have l69 : 0.69 < l := by
    refine lt_of_lt_of_le (by norm_num) (Real.log_two_gt_d9.le.trans ?_)
    exact Real.log_le_log two_pos (by linarith)
  set t : ℝ := Δ / q with ht
  have t1 : 1 ≤ t := by
    rw [ht, le_div_iff₀ hq0, one_mul]
    exact hq1.trans (by exact_mod_cast hΔ)
  let f' : Sym2 B → γ := fun e => f (e.map Subtype.val)
  have hf' : LocalDegreeLE f' Δ := by
    intro v c
    refine le_trans (card_le_card_of_injOn Subtype.val (fun w hw => ?_)
      Subtype.val_injective.injOn) (hf v.1 c)
    have hw' := (mem_filter.1 hw).2
    refine mem_filter.2 ⟨mem_univ _, fun h => hw'.1 (Subtype.ext h), ?_⟩
    simpa only [f', Sym2.map_mk] using hw'.2
  have main := independence_bound f' hΔ hf' hq0 hq1
  rw [Fintype.card_coe, ← hbdef, ← ht, ← hl] at main
  set X : ℝ := 200000000000000 * t ^ ((3:ℝ) / 2) * l ^ 2 with hX
  have X0 : 0 ≤ X := by
    have := Real.rpow_nonneg (le_trans zero_le_one t1) ((3:ℝ) / 2)
    positivity
  set good : (γ → Bool) → Prop := fun ξ => ∀ I : Finset B, IsIndep f' ξ I → (I.card:ℝ) ≤ X
    with hgood
  have al : ∀ ξ : γ → Bool, (alpha f ξ B : ℝ) ≤ b := fun ξ => by
    rw [hbdef]; exact_mod_cast alpha_le_card f ξ B
  classical
  have pt : ∀ ξ : γ → Bool, (alpha f ξ B : ℝ) ^ 2
      ≤ X ^ 2 + b ^ 2 * (if ¬ good ξ then 1 else 0) := by
    intro ξ
    by_cases h : good ξ
    · rw [ite_eq_right (not_not.2 h), mul_zero, add_zero]
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
      obtain ⟨S, hS, hI, hc⟩ := exists_alpha f ξ B
      have hsub : (S.subtype (· ∈ B)).card = S.card := by
        rw [card_subtype, filter_true_of_mem fun x hx => hS hx]
      rw [← hc, ← hsub]
      refine h _ fun v hv w hw hne => ?_
      rw [mem_subtype] at hv hw
      exact hI _ hv _ hw fun e => hne (Subtype.ext e)
    · rw [ite_eq_left h, mul_one]
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) (al ξ) 2
      have := sq_nonneg X
      linarith
  have bad : Pr q (fun ξ => ¬ good ξ) ≤ ((2 * b) ^ 8)⁻¹ := by
    have c := Pr_compl q good
    linarith
  refine (Ex_mono hq0.le hq1 pt).trans ?_
  rw [Ex_add, Ex_const, Ex_const_mul]
  have e : Ex q (fun ξ : γ → Bool => if ¬ good ξ then (1:ℝ) else 0) = Pr q (fun ξ => ¬ good ξ) := by
    unfold Pr
    refine congrArg (Ex q) (funext fun ξ => ?_)
    by_cases h : good ξ <;> simp [h]
  rw [e]
  have h1 : b ^ 2 * Pr q (fun ξ => ¬ good ξ) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left bad (sq_nonneg _)).trans ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    refine (pow_le_pow_left₀ (by linarith) (show b ≤ 2 * b by linarith) 2).trans ?_
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have eX : X ^ 2 = 4 * 10 ^ 28 * t ^ 3 * l ^ 4 := by
    have : (t ^ ((3:ℝ) / 2)) ^ 2 = t ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_trans zero_le_one t1),
        show (3:ℝ) / 2 * ((2:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    rw [hX, mul_pow, mul_pow, this]; ring
  have h2 : 1 ≤ 10 ^ 28 * t ^ 3 * l ^ 4 := by
    have a1 : (1:ℝ) ≤ t ^ 3 := one_le_pow₀ t1
    have a2 : (0.2:ℝ) ≤ l ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) l69.le 4)
    have a3 := mul_le_mul a1 a2 (by norm_num) (by positivity)
    nlinarith
  rw [eX]
  linarith

end Moments

/-! ### Dyadic blocks -/

/-- The ratio of the geometric series used for the tail. -/
noncomputable def tailRatio : ℝ := (2:ℝ) ^ (-(1:ℝ) / 4)

/-- The value of the tail series. -/
noncomputable def tailSum : ℝ := ∑' j : ℕ, ((j:ℝ) + 1) ^ 4 * tailRatio ^ j

lemma tailRatio_pos : 0 < tailRatio := Real.rpow_pos_of_pos two_pos _

lemma tailRatio_lt : tailRatio < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)

lemma summable_tail : Summable fun j : ℕ => ((j:ℝ) + 1) ^ 4 * tailRatio ^ j := by
  have h : Summable fun n : ℕ => (n:ℝ) ^ 4 * tailRatio ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one 4
      (by rw [Real.norm_of_nonneg tailRatio_pos.le]; exact tailRatio_lt)
  have h' := ((summable_nat_add_iff 1).2 h).mul_right (tailRatio⁻¹)
  refine h'.congr fun j => ?_
  push_cast
  rw [pow_succ]
  field_simp [tailRatio_pos.ne']
  exact pow_succ' _ _

lemma tailSum_nonneg : 0 ≤ tailSum :=
  tsum_nonneg fun _ => mul_nonneg (by positivity) (pow_nonneg tailRatio_pos.le _)

/-- The absolute constant in the weight estimate. -/
noncomputable def weightConst : ℝ := 3 * (396000 + 15 * 10 ^ 28 * tailSum)

/-- `B(t) = t log² (2t)`. -/
noncomputable def rate (t : ℝ) : ℝ := t * Real.log (2 * t) ^ 2

lemma rate_ge {t : ℝ} (ht : 1 ≤ t) : 0.47 ≤ rate t := by
  have l69 : 0.69 < Real.log (2 * t) := by
    refine lt_of_lt_of_le (by norm_num) (Real.log_two_gt_d9.le.trans ?_)
    exact Real.log_le_log two_pos (by linarith)
  have a : (0.47:ℝ) ≤ Real.log (2 * t) ^ 2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) l69.le 2)
  unfold rate
  exact a.trans (le_mul_of_one_le_left (sq_nonneg _) ht)

lemma weightConst_ge : 1000000 ≤ weightConst := by
  unfold weightConst
  linarith [tailSum_nonneg]

lemma weightConst_pos : 0 < weightConst := lt_of_lt_of_le (by norm_num) weightConst_ge

/-- The sum over dyadic block sizes. -/
lemma dyadic_sum {t : ℝ} (ht : 1 ≤ t) (J : ℕ) (g : ℕ → ℝ)
    (g1 : ∀ j, g j ≤ 11000 * t * ((j:ℝ) + 1))
    (g2 : ∀ j, g j ≤ 5 * 10 ^ 28 * t ^ 3 * ((j:ℝ) + 1) ^ 4 / 2 ^ j) :
    ∑ j ∈ range J, g j ≤ (396000 + 15 * 10 ^ 28 * tailSum) * rate t := by
  have t0 : 0 < t := by linarith
  set L := Real.log (2 * t) with hL
  have L69 : 0.69 < L := by
    refine lt_of_lt_of_le (by norm_num) (Real.log_two_gt_d9.le.trans ?_)
    exact Real.log_le_log two_pos (by linarith)
  set m : ℝ := 6 * L with hm
  have head : ∑ j ∈ (range J).filter (fun j => (2:ℝ) ^ j ≤ t ^ 4), g j ≤ 396000 * rate t := by
    have le_m : ∀ j ∈ (range J).filter (fun j => (2:ℝ) ^ j ≤ t ^ 4), (j:ℝ) + 1 ≤ m := by
      intro j hj
      rw [mem_filter] at hj
      have h1 := Real.log_le_log (by positivity) hj.2
      rw [Real.log_pow, Real.log_pow] at h1
      have h2 : L = Real.log 2 + Real.log t := by
        rw [hL, Real.log_mul two_ne_zero t0.ne']
      have h3 := Real.log_two_gt_d9
      have h4 := Real.log_nonneg ht
      push_cast at h1
      have h5 : (j:ℝ) * 0.69 ≤ 4 * Real.log t :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) h1
      linarith
    have hc : (((range J).filter (fun j => (2:ℝ) ^ j ≤ t ^ 4)).card : ℝ) ≤ m := by
      have sub : (range J).filter (fun j => (2:ℝ) ^ j ≤ t ^ 4) ⊆ range ⌊m⌋₊ := by
        intro j hj
        rw [mem_range]
        have : ((j + 1 : ℕ) : ℝ) ≤ m := by push_cast; exact le_m j hj
        have := Nat.le_floor this
        omega
      have := card_le_card sub
      rw [card_range] at this
      exact le_trans (by exact_mod_cast this) (Nat.floor_le (by linarith))
    refine (sum_le_sum (g := fun _ => 11000 * t * m) fun j hj => (g1 j).trans
      (mul_le_mul_of_nonneg_left (le_m j hj) (by positivity))).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) (by linarith))).trans_eq ?_
    rw [hm, rate, ← hL]; ring
  have tail : ∑ j ∈ (range J).filter (fun j => ¬ (2:ℝ) ^ j ≤ t ^ 4), g j
      ≤ 5 * 10 ^ 28 * tailSum := by
    have each : ∀ j ∈ (range J).filter (fun j => ¬ (2:ℝ) ^ j ≤ t ^ 4),
        g j ≤ 5 * 10 ^ 28 * (((j:ℝ) + 1) ^ 4 * tailRatio ^ j) := by
      intro j hj
      rw [mem_filter, not_le] at hj
      refine (g2 j).trans ?_
      have key : t ^ 3 / 2 ^ j ≤ tailRatio ^ j := by
        rw [div_le_iff₀ (by positivity)]
        have e : tailRatio ^ j * 2 ^ j = ((2:ℝ) ^ j) ^ ((3:ℝ) / 4) := by
          rw [tailRatio, ← Real.rpow_natCast, ← Real.rpow_natCast (2:ℝ) j,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos, ← Real.rpow_mul zero_le_two]
          congr 1; ring
        have e2 : (t ^ 4) ^ ((3:ℝ) / 4) = t ^ 3 := by
          rw [← Real.rpow_natCast t 4, ← Real.rpow_mul t0.le,
            show ((4:ℕ):ℝ) * (3 / 4) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
        rw [e, ← e2]
        exact Real.rpow_le_rpow (by positivity) hj.2.le (by norm_num)
      have := mul_le_mul_of_nonneg_left key
        (show (0:ℝ) ≤ 5 * 10 ^ 28 * ((j:ℝ) + 1) ^ 4 by positivity)
      refine le_trans (le_of_eq ?_) (this.trans_eq ?_)
      · ring
      · ring
    refine (sum_le_sum each).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact summable_tail.sum_le_tsum _ fun j _ =>
      mul_nonneg (by positivity) (pow_nonneg tailRatio_pos.le _)
  rw [← sum_filter_add_sum_filter_not (range J) (fun j => (2:ℝ) ^ j ≤ t ^ 4)]
  refine (add_le_add head tail).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (rate_ge ht)
    (show (0:ℝ) ≤ 15 * 10 ^ 28 * tailSum by
      have := tailSum_nonneg
      positivity)
  have := tailSum_nonneg
  linarith

/-- **The fixed weights estimate.** For every deterministic weight vector `a`, the largest weight
of an independent set has second moment at most `C B(Δ/q) ‖a‖²`. -/
theorem weight_sq_le (f : Sym2 V → γ) {Δ : ℕ} (hΔ : 0 < Δ) (hf : LocalDegreeLE f Δ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (a : V → ℝ) :
    Ex q (fun ξ : γ → Bool => weight f ξ a ^ 2)
      ≤ weightConst * rate (Δ / q) * ∑ v, a v ^ 2 := by
  set n := Fintype.card V with hn
  set t : ℝ := Δ / q with ht
  have t1 : 1 ≤ t := by
    rw [ht, le_div_iff₀ hq0, one_mul]
    exact hq1.trans (by exact_mod_cast hΔ)
  -- order the vertices by decreasing weight
  obtain ⟨e, he⟩ : ∃ e : Fin n ≃ V, ∀ i j : Fin n, i ≤ j → |a (e j)| ≤ |a (e i)| := by
    set e0 : Fin n ≃ V := (Fintype.equivFin V).symm
    refine ⟨(Tuple.sort fun i => -|a (e0 i)|).trans e0, fun i j hij => ?_⟩
    have := Tuple.monotone_sort (fun i => -|a (e0 i)|) hij
    simpa using this
  set lv : V → ℕ := fun v => Nat.log 2 ((e.symm v).val + 1) with hlv
  set J := Nat.log 2 n + 1 with hJ
  set block : ℕ → Finset V := fun j => univ.filter fun v => lv v = j with hblock
  have lvJ : ∀ v, lv v ∈ range J := by
    intro v
    rw [mem_range, hJ, Nat.lt_succ_iff]
    exact Nat.log_mono_right (e.symm v).isLt
  have mem_block : ∀ j v, v ∈ block j ↔ lv v = j := fun j v => by simp [hblock]
  have range_of : ∀ j v, lv v = j →
      2 ^ j ≤ (e.symm v).val + 1 ∧ (e.symm v).val + 1 < 2 ^ (j + 1) := by
    intro j v h
    rw [← h]
    exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self one_lt_two _⟩
  have card_block : ∀ j, (block j).card ≤ 2 ^ j := by
    intro j
    have : (block j).card ≤ (Ico (2 ^ j) (2 ^ (j + 1))).card := by
      refine card_le_card_of_injOn (fun v => (e.symm v).val + 1) (fun v hv => ?_) ?_
      · rw [mem_coe, mem_block] at hv
        rw [mem_coe, mem_Ico]
        exact range_of j v hv
      · intro x _ y _ hxy
        have : e.symm x = e.symm y := Fin.ext (by simpa using hxy)
        simpa using congrArg e this
    rw [Nat.card_Ico, pow_succ] at this
    omega
  set w : ℕ → ℝ := fun j =>
    if h : (block j).Nonempty then (block j).sup' h (fun v => |a v|) else 0 with hw
  have le_w : ∀ j, ∀ v ∈ block j, |a v| ≤ w j := by
    intro j v hv
    rw [hw]
    simp only [dite_eq_left (show (block j).Nonempty from ⟨v, hv⟩)]
    exact le_sup' (fun v => |a v|) hv
  have w0 : ∀ j, 0 ≤ w j := by
    intro j
    by_cases h : (block j).Nonempty
    · obtain ⟨v, hv⟩ := h
      exact (abs_nonneg _).trans (le_w j v hv)
    · simp [hw, h]
  have bound : ∀ ξ : γ → Bool, weight f ξ a ≤ ∑ j ∈ range J, w j * alpha f ξ (block j) := by
    intro ξ
    obtain ⟨S, hS, h⟩ := exists_weight f ξ a
    rw [← h, ← sum_fiberwise_of_maps_to (g := lv) (t := range J) fun v _ => lvJ v]
    refine sum_le_sum fun j _ => ?_
    have sub : S.filter (fun v => lv v = j) ⊆ block j := fun v hv => by
      rw [mem_block]; exact (mem_filter.1 hv).2
    have ind : IsIndep f ξ (S.filter fun v => lv v = j) := fun x hx y hy hne =>
      hS x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 hne
    refine (sum_le_sum fun v hv => le_w j v (sub hv)).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_alpha sub ind) (w0 j)
  -- the first factor
  have norm0 : 0 ≤ ∑ v, a v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have fib : ∑ j ∈ range J, ∑ v ∈ block j, a v ^ 2 = ∑ v, a v ^ 2 :=
    sum_fiberwise_of_maps_to (g := lv) (t := range J) (fun v _ => lvJ v) fun v => a v ^ 2
  have first : ∑ j ∈ range J, (2:ℝ) ^ j * w j ^ 2 ≤ 3 * ∑ v, a v ^ 2 := by
    have zero : (2:ℝ) ^ 0 * w 0 ^ 2 ≤ ∑ v, a v ^ 2 := by
      rw [pow_zero, one_mul]
      by_cases h : (block 0).Nonempty
      · obtain ⟨v, hv, hm⟩ := exists_mem_eq_sup' h fun v => |a v|
        have : w 0 = |a v| := by rw [hw]; simp only [dite_eq_left h]; exact hm
        rw [this, sq_abs]
        exact single_le_sum (f := fun v => a v ^ 2) (fun _ _ => sq_nonneg _) (mem_univ v)
      · have : w 0 = 0 := by rw [hw]; simp [h]
        rw [this]; simpa using norm0
    have succ : ∀ j, (2:ℝ) ^ (j + 1) * w (j + 1) ^ 2 ≤ 2 * ∑ v ∈ block j, a v ^ 2 := by
      intro j
      by_cases h : (block (j + 1)).Nonempty
      swap
      · have : w (j + 1) = 0 := by rw [hw]; simp [h]
        rw [this]
        have : 0 ≤ ∑ v ∈ block j, a v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        simpa using this
      obtain ⟨v, hv, hm⟩ := exists_mem_eq_sup' h fun v => |a v|
      have wv : w (j + 1) = |a v| := by rw [hw]; simp only [dite_eq_left h]; exact hm
      rw [mem_block] at hv
      have vr := (range_of _ v hv).1
      have vn := (e.symm v).isLt
      have full : 2 ^ j ≤ (block j).card := by
        have lt : ∀ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), i - 1 < n := by
          intro i hi
          rw [mem_Ico] at hi
          omega
        have : (Ico (2 ^ j) (2 ^ (j + 1))).card ≤ (block j).card := by
          refine card_le_card_of_injOn
            (fun i => if h : i - 1 < n then e ⟨i - 1, h⟩ else v) (fun i hi => ?_) ?_
          · rw [mem_coe] at hi
            have hi' := lt i hi
            rw [mem_Ico] at hi
            have one : 1 ≤ 2 ^ j := Nat.one_le_two_pow
            rw [mem_coe, mem_block]
            simp only [dite_eq_left hi', hlv, Equiv.symm_apply_apply]
            rw [show i - 1 + 1 = i by omega]
            exact Nat.log_eq_of_pow_le_of_lt_pow hi.1 hi.2
          · intro x hx y hy hxy
            rw [mem_coe] at hx hy
            simp only [dite_eq_left (lt x hx), dite_eq_left (lt y hy)] at hxy
            have := Fin.mk.inj (e.injective hxy)
            rw [mem_Ico] at hx hy
            have one : 1 ≤ 2 ^ j := Nat.one_le_two_pow
            omega
        rw [Nat.card_Ico, pow_succ] at this
        omega
      have le_u : ∀ u ∈ block j, a v ^ 2 ≤ a u ^ 2 := by
        intro u hu
        rw [mem_block] at hu
        have ur := (range_of _ u hu).2
        have : e.symm u ≤ e.symm v := by
          rw [Fin.le_def]; omega
        have := he _ _ this
        rw [e.apply_symm_apply, e.apply_symm_apply] at this
        exact sq_le_sq.2 this
      have h2 := sum_le_sum le_u
      rw [sum_const, nsmul_eq_mul] at h2
      have h3 : (2:ℝ) ^ j ≤ (block j).card := by exact_mod_cast full
      rw [wv, sq_abs, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (a v))]
    rw [hJ, sum_range_succ' (fun j => (2:ℝ) ^ j * w j ^ 2)]
    have h1 : ∑ j ∈ range (Nat.log 2 n), (2:ℝ) ^ (j + 1) * w (j + 1) ^ 2 ≤ 2 * ∑ v, a v ^ 2 := by
      refine (sum_le_sum fun j _ => succ j).trans ?_
      rw [← mul_sum, ← fib]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _
    linarith
  -- the second factor
  set g : ℕ → ℝ := fun j => Ex q (fun ξ : γ → Bool => (alpha f ξ (block j) : ℝ) ^ 2) / 2 ^ j
    with hg
  have logle : ∀ j, (block j).card ≠ 0 →
      Real.log (2 * (block j).card) ≤ (j:ℝ) + 1 := by
    intro j h0
    have h1 : (1:ℝ) ≤ (block j).card := by exact_mod_cast Nat.pos_of_ne_zero h0
    have h2 : ((block j).card : ℝ) ≤ 2 ^ j := by exact_mod_cast card_block j
    refine (Real.log_le_log (by linarith) (show 2 * ((block j).card : ℝ) ≤ 2 ^ (j + 1) by
      rw [pow_succ]; linarith)).trans ?_
    rw [Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have log0 : ∀ j, 0 ≤ Real.log (2 * (block j).card) := by
    intro j
    rcases Nat.eq_zero_or_pos (block j).card with h | h
    · rw [h]; simp
    · have : (1:ℝ) ≤ (block j).card := by exact_mod_cast h
      exact Real.log_nonneg (by linarith)
  have g1 : ∀ j, g j ≤ 11000 * t * ((j:ℝ) + 1) := by
    intro j
    simp only [hg]
    rw [div_le_iff₀ (by positivity)]
    refine (Ex_alpha_sq_first (B := block j) hΔ hf hq0 hq1).trans ?_
    rw [← ht]
    rcases Nat.eq_zero_or_pos (block j).card with h | h
    · rw [h, Nat.cast_zero, mul_zero, zero_mul]; positivity
    have h2 : ((block j).card : ℝ) ≤ 2 ^ j := by exact_mod_cast card_block j
    have := mul_le_mul h2 (logle j h.ne') (log0 j) (by positivity)
    have := mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 11000 * t by positivity)
    linarith
  have g2 : ∀ j, g j ≤ 5 * 10 ^ 28 * t ^ 3 * ((j:ℝ) + 1) ^ 4 / 2 ^ j := by
    intro j
    simp only [hg]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (Ex_alpha_sq_second (B := block j) hΔ hf hq0 hq1).trans ?_
    rw [← ht]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log0 j) ?_ 4) (by positivity)
    rcases Nat.eq_zero_or_pos (block j).card with h | h
    · rw [h, Nat.cast_zero, mul_zero, Real.log_zero]; positivity
    · exact logle j h.ne'
  have second := dyadic_sum t1 J g g1 g2
  have cs : ∀ ξ : γ → Bool, weight f ξ a ^ 2
      ≤ (3 * ∑ v, a v ^ 2) * ∑ j ∈ range J, (alpha f ξ (block j) : ℝ) ^ 2 / 2 ^ j := by
    intro ξ
    have h1 := pow_le_pow_left₀ (weight_nonneg f ξ a) (bound ξ) 2
    have h2 : (∑ j ∈ range J, w j * alpha f ξ (block j)) ^ 2
        ≤ (∑ j ∈ range J, (2:ℝ) ^ j * w j ^ 2)
          * ∑ j ∈ range J, (alpha f ξ (block j) : ℝ) ^ 2 / 2 ^ j := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => by positivity)
        (fun j _ => by positivity) fun j _ => le_of_eq ?_
      have : (2:ℝ) ^ j ≠ 0 := by positivity
      field_simp
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right first
      (sum_nonneg fun _ _ => by positivity)))
  refine (Ex_mono hq0.le hq1 cs).trans ?_
  rw [Ex_const_mul, Ex_sum]
  have e1 : ∀ j, Ex q (fun ξ : γ → Bool => (alpha f ξ (block j) : ℝ) ^ 2 / 2 ^ j) = g j := by
    intro j
    simp only [hg, div_eq_mul_inv, Ex_mul_const]
  simp_rw [e1]
  refine (mul_le_mul_of_nonneg_left second (mul_nonneg (by norm_num) norm0)).trans_eq ?_
  rw [weightConst]; ring

end RandomCayleyIndependence
