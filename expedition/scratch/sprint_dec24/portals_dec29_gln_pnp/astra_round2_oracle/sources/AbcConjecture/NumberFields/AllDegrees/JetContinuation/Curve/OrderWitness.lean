import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.OrderStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.PlaneWitness
import AbcConjecture.NumberFields.AllDegrees.Slope.ExactPoints

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Curve
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

namespace OrderWitness

section Weights

variable {n : ℕ} {σ : Type} [DecidableEq σ]

def unitWeight (q : σ × Fin n) : σ × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

def gramForm [Fintype σ] (κ : ℝ) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * gram σ n κ x y * b y

def rowMoment (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, (r (ρ, i) : ℝ) * (((min (i : ℕ) k : ℕ) : ℝ) + 1)

theorem gramForm_add_right [Fintype σ] (κ : ℝ) (a b b' : σ × Fin n → ℝ≥0) :
    gramForm κ a (b + b') = gramForm κ a b + gramForm κ a b' := by
  simp only [gramForm, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem gramForm_smul_add_left [Fintype σ] (κ : ℝ) (θ : ℝ≥0) (b r e : σ × Fin n → ℝ≥0) :
    gramForm κ (θ • b + r) e = θ * gramForm κ b e + gramForm κ r e := by
  simp only [gramForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem gramForm_unitWeight [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) (q : σ × Fin n) :
    gramForm κ r (unitWeight q) = κ * rowMoment r q.1 q.2 := by
  simp only [gramForm, unitWeight, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · simp only [rowMoment, Heights.gram, ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro ρ _ hρ
    exact Finset.sum_eq_zero fun i _ => by simp [Heights.gram, hρ]
  · simp

omit [DecidableEq σ] in
theorem rowMoment_zero (r : σ × Fin n → ℝ≥0) (ρ : σ) :
    rowMoment r ρ 0 = (lev (fun i => r (ρ, i)) 0 : ℝ) := by
  simp [rowMoment, lev]

omit [DecidableEq σ] in
theorem rowMoment_succ (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) :
    rowMoment r ρ (k + 1) = rowMoment r ρ k + (lev (fun i => r (ρ, i)) (k + 1) : ℝ) := by
  simp only [rowMoment, lev, NNReal.coe_sum, apply_ite NNReal.toReal, NNReal.coe_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : k + 1 ≤ (i : ℕ)
  · rw [ite_eq_left h, min_eq_right h, min_eq_right (by omega : k ≤ (i : ℕ))]
    push_cast
    ring
  · rw [ite_eq_right h, min_eq_left (by omega : (i : ℕ) ≤ k + 1), min_eq_left (by omega : (i : ℕ) ≤ k)]
    ring

theorem orderWeight_zero (α γ : σ) (h : 0 < n) :
    orderWeight α γ (⟨0, h⟩ : Fin n) = unitWeight (α, ⟨0, h⟩) := by
  funext ⟨l, i⟩
  simp [orderWeight, unitWeight, Fin.ext_iff]

theorem orderWeight_succ {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (h : k + 1 < n) :
    orderWeight α γ (⟨k + 1, h⟩ : Fin n) = unitWeight (α, ⟨k + 1, h⟩) + unitWeight (γ, ⟨k, by omega⟩) := by
  funext ⟨l, i⟩
  by_cases hl : l = α
  · subst hl
    simp [orderWeight, unitWeight, Fin.ext_iff, hαγ]
  · by_cases hl' : l = γ
    · subst hl'
      simp [orderWeight, unitWeight, Fin.ext_iff, hl]
    · simp [orderWeight, unitWeight, hl, hl']

theorem gramForm_orderWeight_swap [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) {α γ : σ} (hαγ : α ≠ γ) (j : Fin n)
    (hj : lev (fun i => r (α, i)) j = lev (fun i => r (γ, i)) j) :
    gramForm κ r (orderWeight α γ j) = gramForm κ r (orderWeight γ α j) := by
  obtain ⟨k, hk⟩ := j
  cases k with
  | zero =>
    rw [orderWeight_zero, orderWeight_zero, gramForm_unitWeight, gramForm_unitWeight]
    simp only [rowMoment_zero]
    exact congrArg _ (congrArg NNReal.toReal hj)
  | succ k =>
    rw [orderWeight_succ hαγ, orderWeight_succ hαγ.symm, gramForm_add_right, gramForm_add_right,
      gramForm_unitWeight, gramForm_unitWeight, gramForm_unitWeight, gramForm_unitWeight]
    simp only [rowMoment_succ]
    have h := congrArg NNReal.toReal hj
    simp only at h
    rw [h]
    ring

theorem lev_orderWeight_top {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    lev (fun i => orderWeight α γ j (α, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
  unfold lev
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [orderWeight, hαγ, hi]) (by simp)]
  simp [orderWeight]

theorem lev_orderWeight_bot {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    lev (fun i => orderWeight α γ j (γ, i)) m = if m + 1 ≤ (j : ℕ) then 1 else 0 := by
  obtain ⟨k, hk⟩ := j
  unfold lev
  cases k with
  | zero => simp [orderWeight, hαγ.symm]
  | succ k =>
    rw [Finset.sum_eq_single ⟨k, by omega⟩ (fun i _ hi => by
      simp only [Ne, Fin.ext_iff] at hi
      simp [orderWeight, hαγ.symm]
      omega) (by simp)]
    simp [orderWeight, hαγ.symm]

theorem lev_mul_add (θ : ℝ≥0) (f g : Fin n → ℝ≥0) (m : ℕ) :
    lev (fun i => θ * f i + g i) m = θ * lev f m + lev g m := by
  simp only [lev, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem lev_eq_add (f : Fin n → ℝ≥0) (i : Fin n) : lev f i = f i + lev f ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then f j else 0) =
      (if i = j then f j else 0) + if (i : ℕ) + 1 ≤ j then f j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have hv : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [lev, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]


theorem layer_split {n : ℕ} {σ : Type} [DecidableEq σ] {X Y : σ} (hXY : X ≠ Y) {a : σ × Fin n → ℝ≥0}
    (hI : Interlace (fun i => a (X, i)) fun i => a (Y, i)) (j : Fin n) :
    ∃ (θ : ℝ≥0) (r : σ × Fin n → ℝ≥0), θ ≤ 1 ∧ a = θ • orderWeight X Y j + r ∧
      (∀ m, lev (fun i => r (Y, i)) m ≤ lev (fun i => r (X, i)) m) ∧
      lev (fun i => r (X, i)) j = lev (fun i => r (Y, i)) j := by
  set e := orderWeight X Y j with he
  set θ : ℝ≥0 := lev (fun i => a (X, i)) j - lev (fun i => a (Y, i)) j with hθ
  have hθr : (θ : ℝ) = lev (fun i => a (X, i)) j - lev (fun i => a (Y, i)) j :=
    NNReal.coe_sub (hI j).1
  have hle : ∀ x, θ * e x ≤ a x := by
    rintro ⟨l, i⟩
    simp only [he, orderWeight]
    split_ifs with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1
      have h3 := lev_eq_add (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have h6 := NNReal.coe_le_coe.2 h4
      push_cast at h5 h6 ⊢
      linarith
    · obtain ⟨rfl, hi⟩ := h2
      have h3 := lev_eq_add (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [hi] at h3 h4
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have h6 := NNReal.coe_le_coe.2 h4
      push_cast at h5 h6 ⊢
      linarith
    · simp
  set r : σ × Fin n → ℝ≥0 := fun x => a x - θ * e x with hr
  have hsplit : a = θ • e + r := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr]
    exact (add_tsub_cancel_of_le (hle x)).symm
  have hlev : ∀ ρ m, (lev (fun i => a (ρ, i)) m : ℝ) = θ * lev (fun i => e (ρ, i)) m + lev (fun i => r (ρ, i)) m := by
    intro ρ m
    have h := lev_mul_add θ (fun i => e (ρ, i)) (fun i => r (ρ, i)) m
    have h' : (fun i => a (ρ, i)) = fun i => θ * e (ρ, i) + r (ρ, i) := funext fun i => congrFun hsplit (ρ, i)
    rw [h', h]
    push_cast
    ring
  refine ⟨θ, r, tsub_le_iff_left.2 (hI j).2.1, hsplit, fun m => ?_, ?_⟩
  · rw [← NNReal.coe_le_coe]
    have h1 := hlev X m
    have h2 := hlev Y m
    rw [he, lev_orderWeight_top hXY] at h1
    rw [he, lev_orderWeight_bot hXY] at h2
    have h3 := NNReal.coe_le_coe.2 (hI m).1
    have h4 := NNReal.coe_le_coe.2 (hI j).1
    by_cases hm : m + 1 ≤ (j : ℕ)
    · rw [ite_eq_left hm] at h2
      rw [ite_eq_left (by omega : m ≤ (j : ℕ))] at h1
      push_cast at h1 h2
      linarith
    · rw [ite_eq_right hm] at h2
      by_cases hmj : m ≤ (j : ℕ)
      · have hmj' : m = j := by omega
        rw [ite_eq_left hmj] at h1
        subst hmj'
        push_cast at h1 h2
        linarith
      · rw [ite_eq_right hmj] at h1
        push_cast at h1 h2
        linarith
  · rw [← NNReal.coe_inj]
    have h1 := hlev X j
    have h2 := hlev Y j
    rw [he, lev_orderWeight_top hXY, ite_eq_left le_rfl] at h1
    rw [he, lev_orderWeight_bot hXY, ite_eq_right (by omega)] at h2
    push_cast at h1 h2
    linarith

end Weights


section Frames

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ζ : Comb W n} {ξ : CombOver W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] {Z : A → NameSampleSpace → ZMod (p ^ n)}

omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] in
theorem isFrame_unit_mul {M : Matrix σ A (Witt p)} (hM : IsFrame M) (v : σ → Witt p) (hv : ∀ α, IsUnit (v α)) :
    IsFrame (Matrix.of fun α l => v α * M α l) := by
  have hc : ∀ α, IsUnit ((v α).coeff 0) := fun α => by
    obtain ⟨y, hy⟩ := (hv α).exists_right_inv
    exact IsUnit.of_mul_eq_one (y.coeff 0) (by rw [← WittVector.mul_coeff_zero, hy, WittVector.one_coeff_zero])
  have h := hM.units_smul fun α => (hc α).unit
  unfold IsFrame
  convert h using 1
  funext α l
  simp [WittVector.mul_coeff_zero]

omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] in
theorem updateRow_eq {M : Matrix σ A (Witt p)} {X Y : σ} (hXY : X ≠ Y) (d : Witt p) :
    M.updateRow Y (d • M Y + M X) =
      (Matrix.of fun α l => Function.update (fun _ => (1 : Witt p)) Y d α * M α l).updateRow Y
        ((Matrix.of fun α l => Function.update (fun _ => (1 : Witt p)) Y d α * M α l) Y +
          ((p : Witt p) ^ 0 * 1) • (Matrix.of fun α l => Function.update (fun _ => (1 : Witt p)) Y d α * M α l) X) := by
  ext α l
  by_cases h : α = Y
  · subst h
    simp [Matrix.updateRow_apply, hXY]
  · simp [Matrix.updateRow_apply, h]

omit [NeZero p] [Fintype σ] in
theorem isUnit_update {Y : σ} {d : Witt p} (hd : IsUnit d) :
    ∀ α, IsUnit (Function.update (fun _ => (1 : Witt p)) Y d α) := by
  intro α
  by_cases h : α = Y
  · subst h
    simpa using hd
  · simp [h]

omit [NeZero p] [Fintype A] [DecidableEq A] in
theorem isFrame_updateRow {M : Matrix σ A (Witt p)} (hM : IsFrame M) {X Y : σ} (hXY : X ≠ Y) {d : Witt p}
    (hd : IsUnit d) : IsFrame (M.updateRow Y (d • M Y + M X)) := by
  rw [updateRow_eq hXY d]
  exact Layer.ExactPointLaws.isFrame_updateRow (isFrame_unit_mul hM _ (isUnit_update hd)) (Ne.symm hXY) _

theorem point_updateRow (hr : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) {M : Matrix σ A (Witt p)}
    (hM : IsFrame M) {X Y : σ} (hXY : X ≠ Y) {d : Witt p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, lev (fun i => b (Y, i)) m ≤ lev (fun i => b (X, i)) m) :
    ξ Z (M.updateRow Y (d • M Y + M X)) b = ξ Z M b := by
  rw [updateRow_eq hXY d, hr.shear Z _ b Y X 0 1 (Ne.symm hXY) hZ (isFrame_unit_mul hM _ (isUnit_update hd))
    (fun m => by simpa using hb m)]
  exact hr.unit Z M b _ hZ hM (isUnit_update hd)

theorem point_rowShear (hr : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) {M : Matrix σ A (Witt p)}
    (hM : IsFrame M) {X Y : σ} (hXY : X ≠ Y) {d : Witt p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, lev (fun i => b (Y, i)) m ≤ lev (fun i => b (X, i)) m) :
    ξ Z (rowShear X Y d M) b = ξ Z (M.updateRow Y (d • M Y + M X)) fun q => b (Equiv.swap X Y q.1, q.2) := by
  have hH : IsFrame (rowShear X Y d M) := Layer.FibreRep.isFrame_shearRows (PlaneWitness.injective_pair hXY) d hM
  rw [← point_updateRow hr hZ hH hXY hd.neg hb,
    hr.sub Z _ (Equiv.swap X Y).toEmbedding _ hZ (isFrame_updateRow hM hXY hd) fun q hq => absurd ⟨Equiv.swap X Y q.1, by simp⟩ hq]
  congr 1
  · ext α l
    by_cases h1 : α = Y
    · subst h1
      simp [Matrix.updateRow_apply, rowShear, shearRows, hXY]
    · by_cases h2 : α = X
      · subst h2
        simp [Matrix.updateRow_apply, rowShear, shearRows, hXY]
        rw [add_comm]
      · simp [Matrix.updateRow_apply, rowShear, shearRows, h1, Equiv.swap_apply_of_ne_of_ne h2 h1, Ne.symm h2]
  · funext q
    simp

theorem inner_rowShear_eq_gramForm (hr : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) {M : Matrix σ A (Witt p)}
    (hM : IsFrame M) {X Y : σ} (hXY : X ≠ Y) {d : Witt p} (hd : IsUnit d) {r : σ × Fin n → ℝ≥0}
    (hr₁ : ∀ m, lev (fun i => r (Y, i)) m ≤ lev (fun i => r (X, i)) m) (j : Fin n)
    (hr₂ : lev (fun i => r (X, i)) j = lev (fun i => r (Y, i)) j) :
    ip (ξ Z M r) (ξ Z (rowShear X Y d M) (orderWeight X Y j)) = gramForm κ r (orderWeight X Y j) := by
  have he : ∀ m, lev (fun i => orderWeight X Y j (Y, i)) m ≤ lev (fun i => orderWeight X Y j (X, i)) m := by
    intro m
    rw [lev_orderWeight_top hXY, lev_orderWeight_bot hXY]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  have hswap : (fun q : σ × Fin n => orderWeight X Y j (Equiv.swap X Y q.1, q.2)) = orderWeight Y X j := by
    funext ⟨l, i⟩
    by_cases h1 : l = X
    · subst h1
      simp [orderWeight, hXY, Ne.symm hXY]
    · by_cases h2 : l = Y
      · subst h2
        simp [orderWeight, hXY, Ne.symm hXY]
      · simp [orderWeight, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  rw [point_rowShear hr hZ hM hXY hd he, hswap, ← point_updateRow hr hZ hM hXY hd hr₁,
    hr.gram Z _ r _ hZ (isFrame_updateRow hM hXY hd)]
  exact (gramForm_orderWeight_swap κ r hXY j hr₂).symm

end Frames

end OrderWitness

open Classical in
theorem orderWitness : OrderWitness := by
  intro p _ _ W n ξ κ ζ hr A σ B _ _ _ _ _ Z w top bot k N s a β j θ c hZ hw hinj hI hP
  obtain ⟨B₀, hBF, hB⟩ := hP.fib
  have hsep : ∀ β₁ β₂, top β₁ ≠ bot β₂ := fun β₁ β₂ h => Sum.inl_ne_inr (@hinj (.inl β₁) (.inr β₂) h)
  have hXY : top β ≠ bot β := hsep β β
  have hframe : ∀ t, IsFrame (shearRows top bot t w) := fun t => Layer.FibreRep.isFrame_shearRows hinj t hw
  have hframe₁ : ∀ (t : Witt p) {M : Matrix σ A (Witt p)}, IsFrame M → IsFrame (rowShear (top β) (bot β) t M) :=
    fun t _ hM => Layer.FibreRep.isFrame_shearRows (PlaneWitness.injective_pair hXY) t hM
  set S : σ → Prop := fun α => α = top β ∨ α = bot β with hS
  set e := orderWeight (top β) (bot β) j with he
  have he0 : ∀ x : σ × Fin n, ¬ S x.1 → e x = 0 := fun x hx => by
    simp only [he, orderWeight]
    rw [ite_eq_right (fun h => hx (Or.inl h.1)), ite_eq_right (fun h => hx (Or.inr h.1))]
  have hplane : ∀ t, ξ Z (shearRows top bot t w) e = ξ Z (rowShear (top β) (bot β) t w) e := fun t =>
    PlaneWitness.point_eq_of_rows hr hZ S (hframe t) (hframe₁ t hw) (PlaneWitness.shearRows_eq_rowShear hinj β t w) he0
  have hsB : s.coeff 0 ∉ B₀ := fun h => Finset.disjoint_left.1 hBF h (Finset.mem_insert_self _ _)
  have hsmul : ∀ t, ξ Z (shearRows top bot t w) (θ • e) = θ • ξ Z (shearRows top bot t w) e := fun t =>
    hr.smul Z _ θ e hZ (hframe t)
  refine ⟨hP.fin.smul θ, ?_, ?_, ?_⟩
  · rw [HarderNarasimhan.CurveFiltration.fib_smul, hsmul]
    exact congrArg (θ • ·) ((hB _ hsB s rfl).1.trans (hplane s).symm)
  · refine Filter.eventually_cofinite.2 (B₀.finite_toSet.subset fun t ht => ?_)
    by_contra htB
    apply ht
    rw [HarderNarasimhan.CurveFiltration.fib_smul, hsmul]
    exact congrArg (θ • ·) ((hB t htB _ (WittVector.teichmuller_coeff_zero p t)).1.trans (hplane _).symm)
  have hdg : (θ • c).dg ≤ θ * (mass n κ (fun i => e (top β, i)) - mass n κ fun i => e (bot β, i)) := by
    have h : (θ • c).dg = θ * c.dg := by
      simp [HarderNarasimhan.CurveFiltration.dg, HarderNarasimhan.CurveFiltration.integratedDegree_smul, ENNReal.toReal_mul]
    rw [h]
    exact mul_le_mul_of_nonneg_left hP.dg θ.coe_nonneg
  have hpm : planeMass κ top bot (θ • e) =
      θ * (mass n κ (fun i => e (top β, i)) - mass n κ fun i => e (bot β, i)) := by
    unfold planeMass
    rw [Finset.sum_eq_single β]
    · simp only [Heights.mass, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Finset.mul_sum, mul_sub]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    · intro β' _ hne
      have h1 : ∀ i, e (top β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact hne (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
        · exact hsep β' β h)
      have h2 : ∀ i, e (bot β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact hsep β β' h.symm
        · exact hne (Sum.inr_injective (@hinj (.inr β') (.inr β) h)))
      simp [Heights.mass, h1, h2]
    · simp
  have hv : ∀ v, ip (ξ Z (shearRows top bot (N v : Witt p) w) a) (ξ Z (shearRows top bot (N v : Witt p) w) e) ≤
      c.con (ptK (N v : ZMod p)) (ξ Z (shearRows top bot (N v : Witt p) w) a) := by
    intro v
    set u : Witt p := (N v : Witt p) with hu
    set M := shearRows top bot u w with hM
    obtain ⟨θ₀, r, hθ₁, hsplit, hr₁, hr₂⟩ := OrderWitness.layer_split hXY (hI β) j
    have hpt : ptK (N v : ZMod p) = ((u.coeff 0 : JetTheory.Kb p) : OnePoint (JetTheory.Kb p)) := by
      simp only [ptK, hu, ← WittVector.constantCoeff_apply, map_intCast]
    have huB : u.coeff 0 ∉ B₀ := fun h =>
      Finset.disjoint_left.1 hBF h (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    have exists_place_above₆ := hB _ huB u rfl
    have hnrm : nrm (ξ Z M e) ^ 2 = OrderWitness.gramForm κ e e := by
      rw [← coneInner_self]
      exact hr.gram Z M e e hZ (hframe u)
    have hnrm' : nrm (ξ Z w e) ^ 2 = OrderWitness.gramForm κ e e := by
      rw [← coneInner_self]
      exact hr.gram Z w e e hZ hw
    have hnrmc : nrm c = nrm (ξ Z M e) := by
      rw [← HarderNarasimhan.CurveFiltration.nrm_fib c ((u.coeff 0 : JetTheory.Kb p) : OnePoint (JetTheory.Kb p)), exists_place_above₆.1, hM, hplane]
    have hcon : OrderWitness.gramForm κ e e ≤ c.con (ptK (N v : ZMod p)) (ξ Z M e) := by
      rw [← hnrm', hpt, hM, hplane]
      exact exists_place_above₆.2
    have hlip := HarderNarasimhan.CurveFiltration.con_lip c (ptK (N v : ZMod p)) (ξ Z M e) (θ₀ • ξ Z M e)
    have hdist : dist (ξ Z M e) (θ₀ • ξ Z M e) = (1 - θ₀) * nrm (ξ Z M e) := by
      have h1 : (0 : ℝ) ≤ 1 - θ₀ := by
        have := NNReal.coe_le_coe.2 hθ₁
        push_cast at this
        linarith
      have h2 : dist (ξ Z M e) (θ₀ • ξ Z M e) ^ 2 = ((1 - θ₀) * nrm (ξ Z M e)) ^ 2 := by
        rw [dist_sq_eq, nrm_smul, coneInner_smul_right, coneInner_self]
        ring
      exact (pow_left_inj₀ dist_nonneg (mul_nonneg h1 (nrm_nonneg _)) two_ne_zero).1 h2
    have hcst : ip (HarderNarasimhan.CurveFiltration.cst (HarderNarasimhan.Lev.frob (JetTheory.Kb p) p) (ξ Z M r)) c = OrderWitness.gramForm κ r e := by
      refine tendsto_nhds_unique (HarderNarasimhan.CurveFiltration.tendsto_inner_fiber_cofinite _ c) (tendsto_const_nhds.congr' ?_)
      refine Filter.eventually_cofinite.2 ((Set.Finite.insert OnePoint.infty ((insert (u.coeff 0) B₀).finite_toSet.image
        fun t : JetTheory.Kb p => (t : OnePoint (JetTheory.Kb p)))).subset ?_)
      intro x hx
      induction x using OnePoint.rec
      · exact Set.mem_insert _ _
      · rename_i t
        refine Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩
        by_contra htB
        apply hx
        have htB' : t ∉ B₀ := fun h => htB (Finset.mem_insert_of_mem h)
        have htu : t ≠ u.coeff 0 := fun h => htB (h ▸ Finset.mem_insert_self _ _)
        set t' := WittVector.teichmuller p t
        have hd : IsUnit (t' - u) := by
          refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
          rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
            WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
          exact sub_ne_zero.2 htu
        have h2 := PlaneWitness.point_eq_of_rows hr hZ S (hframe₁ (t' - u) (hframe u)) (hframe₁ t' hw)
          (PlaneWitness.mixed_eq_rowShear hinj β t' u w) he0
        beta_reduce
        rw [HarderNarasimhan.CurveFiltration.cst_fib, (hB t htB' t' (WittVector.teichmuller_coeff_zero p t)).1, ← h2]
        exact (OrderWitness.inner_rowShear_eq_gramForm hr hZ (hframe u) hXY hd hr₁ j hr₂).symm
    have hza : ξ Z M a = θ₀ • ξ Z M e ⊞₂ ξ Z M r := by
      conv_lhs => rw [hsplit]
      rw [hr.add Z _ _ r hZ (hframe u), hr.smul Z _ θ₀ e hZ (hframe u)]
    have hbox := HarderNarasimhan.CurveFiltration.con_box c (ptK (N v : ZMod p)) (θ₀ • ξ Z M e) (ξ Z M r)
    rw [hcst, ← hza] at hbox
    have hip : ip (ξ Z M a) (ξ Z M e) = θ₀ * OrderWitness.gramForm κ e e + OrderWitness.gramForm κ r e := by
      rw [hr.gram Z M a e hZ (hframe u)]
      conv_lhs => rw [hsplit]
      exact OrderWitness.gramForm_smul_add_left κ θ₀ e r e
    have hsq : (1 - (θ₀ : ℝ)) * nrm (ξ Z M e) * nrm (ξ Z M e) = (1 - θ₀) * OrderWitness.gramForm κ e e := by
      rw [mul_assoc, ← sq, hnrm]
    rw [hdist, hnrmc, hsq] at hlip
    rw [hip]
    linarith
  have hv' : ∀ v, ip (ξ Z (shearRows top bot (N v : Witt p) w) a) (ξ Z (shearRows top bot (N v : Witt p) w) (θ • e)) ≤
      (θ • c).con (ptK (N v : ZMod p)) (ξ Z (shearRows top bot (N v : Witt p) w) a) := by
    intro v
    rw [hsmul, coneInner_smul_right, HarderNarasimhan.CurveFiltration.con_smul]
    exact mul_le_mul_of_nonneg_left (hv v) θ.coe_nonneg
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hv' v
  linarith

end AbcNumberFields.DegreeFree.Continued.Curve
