module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.HopfTaylorExpansion
public import AbcConjecture.Preliminaries.WittJets.Truncation

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem p_pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

omit [Fact p.Prime] in
private theorem deg_single (ω : ι → ℝ) (v : Var dep) (k : ℕ) :
    deg p ω (Finsupp.single v k) = k * (ω v.1.1 * dv p v) := by
  rw [deg, Finsupp.weight_single, nsmul_eq_mul]

omit [Fact p.Prime] in
private theorem deg_zero (ω : ι → ℝ) : deg p ω (0 : Mon dep) = 0 := map_zero _

omit [Fact p.Prime] in
private theorem deg_eq_sum (ω : ι → ℝ) (a : Mon dep) :
    deg p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * dv p v) := by
  simp only [deg, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

omit [Fact p.Prime] in
private theorem deg_add_weights (ω₁ ω₂ : ι → ℝ) (a : Mon dep) :
    deg p (fun l => ω₁ l + ω₂ l) a = deg p ω₁ a + deg p ω₂ a := by
  simp only [deg_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

omit [Fact p.Prime] in
private theorem tw_zero [DecidableEq ι] (l : ι) : tw p (0 : Mon dep) l = 0 := map_zero _

omit [Fact p.Prime] in
private theorem tw_add [DecidableEq ι] (a b : Mon dep) (l : ι) : tw p (a + b) l = tw p a l + tw p b l :=
  map_add _ _ _

omit [Fact p.Prime] in
private theorem tw_single [DecidableEq ι] (v : Var dep) (k : ℕ) (l : ι) :
    tw p (Finsupp.single v k) l = if v.1.1 = l then k * p ^ v.1.2 else 0 := by
  rw [tw, Finsupp.weight_single, smul_eq_mul, mul_ite, mul_zero]

theorem varDegree_pos (v : Var dep) : 0 < dv p v := by
  exact div_pos (pow_pos p_pos _) (pow_pos p_pos _)
theorem varDegree_le_one (v : Var dep) : dv p v ≤ 1 := by
  rw [dv, div_le_one (pow_pos p_pos _)]
  exact pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) v.2
theorem deg_add (ω : ι → ℝ) (a b : Mon dep) : deg p ω (a + b) = deg p ω a + deg p ω b := map_add _ _ _
theorem deg_nonneg {ω : ι → ℝ} (h : ∀ l, 0 ≤ ω l) (a : Mon dep) : 0 ≤ deg p ω a := by
  rw [deg_eq_sum]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (h _) (varDegree_pos v).le)
theorem deg_mono {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) (a : Mon dep) : deg p ω a ≤ deg p ω' a := by
  rw [deg_eq_sum, deg_eq_sum]
  exact Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _) (varDegree_pos v).le) (Nat.cast_nonneg _)
theorem deg_eq_tw [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : Mon dep) :
    deg p ω a = ∑ l, ω l * ((tw p a l : ℝ) * p / (p : ℝ) ^ dep l) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [deg_zero, tw_zero]
  | add a b ha hb =>
    rw [deg_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [tw_add]; push_cast; ring
  | single v k =>
    rw [deg_single, Finset.sum_eq_single v.1.1]
    · rw [tw_single, ite_eq_left rfl, dv]; push_cast; ring
    · intro l _ hl
      rw [tw_single, ite_eq_right hl.symm]; simp
    · simp
theorem finite_deg_le [Finite ι] (γ : ℝ) : {a : Mon dep | deg p 1 a ≤ γ}.Finite := by
  classical
  let b : Mon dep := Finsupp.equivFunOnFinite.symm fun v => ⌈γ / dv p v⌉₊
  refine (Set.finite_Iic b).subset fun a ha v => ?_
  have hsplit : deg p 1 a = deg p 1 (a.erase v) + deg p 1 (Finsupp.single v (a v)) := by
    rw [← deg_add, Finsupp.erase_add_single]
  have hrest : 0 ≤ deg p 1 (a.erase v) := deg_nonneg (fun _ => zero_le_one) _
  have hv : (a v : ℝ) * dv p v ≤ γ := by
    have ha' : deg p 1 a ≤ γ := ha
    rw [hsplit, deg_single, Pi.one_apply, one_mul] at ha'
    linarith
  have hceil : (a v : ℝ) ≤ (⌈γ / dv p v⌉₊ : ℕ) := ((le_div_iff₀ (varDegree_pos v)).2 hv).trans (Nat.le_ceil _)
  exact_mod_cast hceil

section ring
variable {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} {Q R : O K dep}

theorem mem_dLe : Q ∈ weightedDegreeLE p dep K ω γ ↔ ∀ a ∈ Q.support, deg p ω a ≤ γ := Iff.rfl
theorem mem_dLt : Q ∈ weightedDegreeLT p dep K ω γ ↔ ∀ a ∈ Q.support, deg p ω a < γ := Iff.rfl
theorem mem_dGe : Q ∈ weightedDegreeGE p dep K ω γ ↔ ∀ a ∈ Q.support, γ ≤ deg p ω a := Iff.rfl
theorem mem_dGt : Q ∈ weightedDegreeGT p dep K ω γ ↔ ∀ a ∈ Q.support, γ < deg p ω a := Iff.rfl
theorem mem_dEq : Q ∈ dEq p dep K ω γ ↔ ∀ a ∈ Q.support, deg p ω a = γ := Iff.rfl

theorem support_mul_add {a : Mon dep} (ha : a ∈ (Q * R).support) :
    ∃ b ∈ Q.support, ∃ c ∈ R.support, a = b + c := by
  classical
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul Q R ha)
  exact ⟨b, hb, c, hc, rfl⟩
theorem dLe_mul (h : Q ∈ weightedDegreeLE p dep K ω γ) (h' : R ∈ weightedDegreeLE p dep K ω γ') : Q * R ∈ weightedDegreeLE p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := support_mul_add ha
  exact (deg_add ω b c).trans_le (add_le_add (mem_dLe.1 h b hb) (mem_dLe.1 h' c hc))
theorem dLe_mul_dLt (h : Q ∈ weightedDegreeLE p dep K ω γ) (h' : R ∈ weightedDegreeLT p dep K ω γ') : Q * R ∈ weightedDegreeLT p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := support_mul_add ha
  exact (deg_add ω b c).trans_lt (add_lt_add_of_le_of_lt (mem_dLe.1 h b hb) (mem_dLt.1 h' c hc))
theorem dGe_mul (h : Q ∈ weightedDegreeGE p dep K ω γ) (h' : R ∈ weightedDegreeGE p dep K ω γ') : Q * R ∈ weightedDegreeGE p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := support_mul_add ha
  exact (add_le_add (mem_dGe.1 h b hb) (mem_dGe.1 h' c hc)).trans_eq (deg_add ω b c).symm
theorem dGt_mul_dGe (h : Q ∈ weightedDegreeGT p dep K ω γ) (h' : R ∈ weightedDegreeGE p dep K ω γ') : Q * R ∈ weightedDegreeGT p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := support_mul_add ha
  exact (add_lt_add_of_lt_of_le (mem_dGt.1 h b hb) (mem_dGe.1 h' c hc)).trans_eq (deg_add ω b c).symm
theorem dEq_mul (h : Q ∈ dEq p dep K ω γ) (h' : R ∈ dEq p dep K ω γ') : Q * R ∈ dEq p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := support_mul_add ha
  exact (deg_add ω b c).trans (congrArg₂ (· + ·) (mem_dEq.1 h b hb) (mem_dEq.1 h' c hc))

omit [Fact p.Prime] in
private theorem deg_of_mem_support_one {a : Mon dep} (ha : a ∈ (1 : O K dep).support) : deg p ω a = 0 := by
  rw [← C_1] at ha
  rw [WittJetsTheory.WtAux.mem_support_C ha, deg_zero]

theorem dLe_pow (h : Q ∈ weightedDegreeLE p dep K ω γ) (k : ℕ) : Q ^ k ∈ weightedDegreeLE p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_dLe.2 fun a ha => (deg_of_mem_support_one ha).le
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact dLe_mul ih h
theorem dGe_pow (h : Q ∈ weightedDegreeGE p dep K ω γ) (k : ℕ) : Q ^ k ∈ weightedDegreeGE p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_dGe.2 fun a ha => (deg_of_mem_support_one ha).ge
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact dGe_mul ih h
theorem dEq_pow (h : Q ∈ dEq p dep K ω γ) (k : ℕ) : Q ^ k ∈ dEq p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_dEq.2 fun a ha => deg_of_mem_support_one ha
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact dEq_mul ih h

variable [Fintype ι] [DecidableEq ι]

private theorem deg_D {I a : Mon dep} (ha : a ∈ (D p K I Q).support) (ω : ι → ℝ) :
    ∃ b ∈ Q.support, deg p ω a = deg p ω b - deg p ω I := by
  obtain ⟨b, hb, e⟩ := tw_D ha
  refine ⟨b, hb, eq_sub_of_add_eq ?_⟩
  simp only [deg_eq_tw, e, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun l _ => by push_cast; ring

private theorem deg_tr (hω : ∀ l, 0 ≤ ω l) {y : Pt p ι K} {a : Mon dep} (ha : a ∈ (tr dep K y Q).support) :
    ∃ b ∈ Q.support, deg p ω a ≤ deg p ω b := by
  obtain ⟨b, hb, e, -⟩ := tw_tr ha
  refine ⟨b, hb, ?_⟩
  rw [deg_eq_tw, deg_eq_tw]
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hω l)
  have hl : (tw p a l : ℝ) ≤ tw p b l := Nat.cast_le.2 (e l)
  have hp : (0 : ℝ) < p := p_pos
  gcongr

private theorem deg_tr_eq {y : Pt p ι K} (hy : ∀ l, ω l ≠ 0 → y l = 0) {a : Mon dep}
    (ha : a ∈ (tr dep K y Q).support) : ∃ b ∈ Q.support, deg p ω a = deg p ω b := by
  obtain ⟨b, hb, -, e⟩ := tw_tr ha
  refine ⟨b, hb, ?_⟩
  rw [deg_eq_tw, deg_eq_tw]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : ω l = 0
  · rw [hl, zero_mul, zero_mul]
  · rw [e l (hy l hl)]

theorem D_dLe (I : Mon dep) (h : Q ∈ weightedDegreeLE p dep K ω γ) : D p K I Q ∈ weightedDegreeLE p dep K ω (γ - deg p ω I) := by
  refine mem_dLe.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := deg_D ha ω
  linarith [mem_dLe.1 h b hb]
theorem D_dEq (I : Mon dep) (h : Q ∈ dEq p dep K ω γ) : D p K I Q ∈ dEq p dep K ω (γ - deg p ω I) := by
  refine mem_dEq.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := deg_D ha ω
  rw [e, mem_dEq.1 h b hb]
theorem tr_dLt (hω : ∀ l, 0 ≤ ω l) (y : Pt p ι K) (h : Q ∈ weightedDegreeLT p dep K ω γ) : tr dep K y Q ∈ weightedDegreeLT p dep K ω γ := by
  refine mem_dLt.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := deg_tr hω ha
  exact e.trans_lt (mem_dLt.1 h b hb)

omit [Fintype ι] [DecidableEq ι] in
private theorem mem_indGt_tr {y : Pt p ι K} : Q ∈ indGt dep K y ω γ ↔ tr dep K y Q ∈ weightedDegreeGT p dep K ω γ := Iff.rfl

theorem mem_indGt {y : Pt p ι K} :
    Q ∈ indGt dep K y ω γ ↔ ∀ I : Mon dep, deg p ω I ≤ γ → ev K dep y (D p K I Q) = 0 := by
  rw [mem_indGt_tr, mem_dGt]
  refine forall_congr' fun I => ?_
  rw [mem_support_iff, coeff_tr, ← not_le, not_imp_not]
theorem indGt_zero : indGt dep K (0 : Pt p ι K) ω γ = weightedDegreeGT p dep K ω γ := by
  ext Q
  rw [mem_indGt_tr, tr_zero, AlgHom.id_apply]
theorem indGt_mul (hω : ∀ l, 0 ≤ ω l) {y : Pt p ι K} (h : Q ∈ indGt dep K y ω γ) (R : O K dep) :
    Q * R ∈ indGt dep K y ω γ := by
  rw [mem_indGt_tr, map_mul, ← add_zero γ]
  exact dGt_mul_dGe (mem_indGt_tr.1 h) (mem_dGe.2 fun a _ => deg_nonneg hω a)
theorem D_indGt {y : Pt p ι K} (I : Mon dep) (h : Q ∈ indGt dep K y ω γ) :
    D p K I Q ∈ indGt dep K y ω (γ - deg p ω I) := by
  rw [mem_indGt_tr, tr_D]
  refine mem_dGt.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := deg_D ha ω
  linarith [mem_dGt.1 (mem_indGt_tr.1 h) b hb]

private theorem indGt_le_of_truncate {y y' : Pt p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    indGt dep K y ω γ ≤ indGt dep K y' ω γ := by
  classical
  intro Q hQ
  let δ : Pt p ι K := fun l => if ω l = 0 then y' l - y l else 0
  have hδ : tr dep K y' = tr dep K (δ + y) := by
    refine tr_congr fun l => ?_
    by_cases hl : ω l = 0
    · simp [δ, hl]
    · simp [δ, hl, h l hl]
  rw [mem_indGt_tr, hδ, tr_add]
  refine mem_dGt.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := deg_tr_eq (ω := ω) (fun l hl => ite_eq_right hl) ha
  exact (mem_dGt.1 (mem_indGt_tr.1 hQ) b hb).trans_eq e.symm

theorem indGt_congr {y y' : Pt p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    indGt dep K y ω γ = indGt dep K y' ω γ := by
  exact le_antisymm (indGt_le_of_truncate h) (indGt_le_of_truncate fun l hl => (h l hl).symm)
theorem indGt_drop {y : Pt p ι K} {ω₁ ω₂ : ι → ℝ} (h₂ : ∀ l, 0 ≤ ω₂ l) (hω : ∀ l, ω l ≤ ω₁ l + ω₂ l)
    (h : Q ∈ indGt dep K y ω (γ + γ')) (h' : Q ∈ weightedDegreeLT p dep K ω₂ γ') : Q ∈ indGt dep K y ω₁ γ := by
  refine mem_indGt_tr.2 (mem_dGt.2 fun a ha => ?_)
  have h1 : γ + γ' < deg p ω a := mem_dGt.1 (mem_indGt_tr.1 h) a ha
  have h2 : deg p ω₂ a < γ' := mem_dLt.1 (tr_dLt h₂ y h') a ha
  have h3 : deg p ω a ≤ deg p ω₁ a + deg p ω₂ a := (deg_mono hω a).trans_eq (deg_add_weights ω₁ ω₂ a)
  linarith

variable (p) in
def wtN (n : ℕ) (T : Finset ι) (v : Var dep) : ℕ := if v.1.1 ∈ T then p ^ (v.1.2 + (n - dep v.1.1)) else 0

omit [Fintype ι] in
theorem weight_natWeight_mul_eq_deg {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : Mon dep) :
    (Finsupp.weight (wtN p n T) a : ℝ) * p = deg p (towerIndicator T) a * (p : ℝ) ^ n := by
  induction a using Finsupp.induction_linear with
  | zero => simp [deg_zero]
  | add a b ha hb => rw [map_add, deg_add, Nat.cast_add, add_mul, add_mul, ha, hb]
  | single v k =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hn v.1.1)
    have hp : (p : ℝ) ≠ 0 := p_pos.ne'
    rw [Finsupp.weight_single, deg_single, wtN, towerIndicator, dv, hd, Nat.add_sub_cancel_left]
    split_ifs
    · simp only [smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp

variable (p dep K) in
def degFil (n : ℕ) (T : Finset ι) : WittJetsTheory.Fil (O K dep) := WittJetsTheory.filLe K fun v => (wtN p n T v : ℤ)

variable (dep K) in
def indFil (n : ℕ) (T : Finset ι) (y : Pt p ι K) : WittJetsTheory.Fil (O K dep) where
  F x := ((WittJetsTheory.filLe K fun v : Var dep => -(wtN p n T v : ℤ)).F x).comap (tr dep K y : O K dep →+* O K dep).toAddMonoidHom
  one := by simpa using (WittJetsTheory.filLe K fun v : Var dep => -(wtN p n T v : ℤ)).one
  mul := fun ha hb => by
    simpa using (WittJetsTheory.filLe K fun v : Var dep => -(wtN p n T v : ℤ)).mul ha hb

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem coeff_uni (l : ι) {j : ℕ} (hj : j < dep l) :
    (uni p dep K l).coeff j = X (⟨(l, j), hj⟩ : Var dep) :=
  dite_eq_left hj

omit [Fact p.Prime] [Fintype ι] in
private theorem natWeight_cast (n : ℕ) (T : Finset ι) (l : ι) {j : ℕ} (hj : j < dep l) :
    (wtN p n T (⟨(l, j), hj⟩ : Var dep) : ℤ) = (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) * (p : ℤ) ^ j := by
  by_cases hl : l ∈ T
  · simp [wtN, hl, pow_add, mul_comm]
  · simp [wtN, hl]

theorem uni_isobaric_degFil {n : ℕ} (T : Finset ι) (l : ι) (m : ℕ) :
    WittJetsTheory.ComponentsInFiltration (degFil p dep K n T) (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) m (uni p dep K l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [coeff_uni l hj, ← natWeight_cast n T l hj]
    exact WittJetsTheory.X_mem_filLe (fun v => (wtN p n T v : ℤ)) _
  · have h0 : (uni p dep K l).coeff j = 0 := by simp [uni, hj]
    rw [h0]
    exact zero_mem _

omit [Fintype ι] [DecidableEq ι] in
private theorem tr_coeff_uni_sub (y : Pt p ι K) (l : ι) {j : ℕ} (hj : j < dep l) :
    tr dep K y ((uni p dep K l - Pt.map (C : K →+* O K dep) y l).coeff j) = X (⟨(l, j), hj⟩ : Var dep) := by
  have hC : WittVector.map (tr dep K y : O K dep →+* O K dep) (Pt.map (C : K →+* O K dep) y l) =
      Pt.map (C : K →+* O K dep) y l := by
    ext1 i
    simp only [Pt.map, WittVector.map_coeff]
    exact (tr dep K y).commutes _
  have hu : WittVector.truncate (dep l) (WittVector.map (tr dep K y : O K dep →+* O K dep) (uni p dep K l)) =
      WittVector.truncate (dep l) (Pt.map (C : K →+* O K dep) y l + uni p dep K l) :=
    truncate_map_uni (Pt.map (C : K →+* O K dep) y + uni p dep K) l
  have htr : WittVector.truncate (dep l) (WittVector.map (tr dep K y : O K dep →+* O K dep)
      (uni p dep K l - Pt.map (C : K →+* O K dep) y l)) = WittVector.truncate (dep l) (uni p dep K l) := by
    rw [map_sub, map_sub, hC, hu, map_add, add_sub_cancel_left]
  have hj' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) htr
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, coeff_uni l hj] at hj'
  exact hj'

theorem uni_sub_isobaric_indFil {n : ℕ} (T : Finset ι) (y : Pt p ι K) (l : ι) {m : ℕ} (hm : m < dep l) :
    WittJetsTheory.ComponentsInFiltration (indFil dep K n T y) (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) m
      (uni p dep K l - Pt.map (C : K →+* O K dep) y l) := by
  intro j hjm
  have hj : j < dep l := hjm.trans_lt hm
  have hw : (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) * (p : ℤ) ^ j =
      -(wtN p n T (⟨(l, j), hj⟩ : Var dep) : ℤ) := by
    rw [natWeight_cast]
    split_ifs <;> ring
  have hX := WittJetsTheory.X_mem_filLe (R := K) (fun v : Var dep => -(wtN p n T v : ℤ)) ⟨(l, j), hj⟩
  rw [hw]
  change tr dep K y _ ∈ (WittJetsTheory.filLe K fun v : Var dep => -(wtN p n T v : ℤ)).F _
  rw [tr_coeff_uni_sub y l hj]
  exact hX

omit [Fact p.Prime] in
private theorem weight_eq_sum_tw (g : ι → ℤ) (a : Mon dep) :
    Finsupp.weight (fun v : Var dep => g v.1.1 * (p : ℤ) ^ v.1.2) a = ∑ l, g l * (tw p a l : ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [tw_zero]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [tw_add]; push_cast; ring
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · rw [tw_single, ite_eq_left rfl, nsmul_eq_mul]; push_cast; ring
    · intro l _ hl
      rw [tw_single, ite_eq_right hl.symm]; simp
    · simp

theorem ev_mem_fil {S : Type} [CommRing S] [Algebra K S] (Φ : WittJetsTheory.Fil S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p ι S} {g : ι → ℤ}
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ Φ.F (g l * (p : ℤ) ^ j)) {x : ℤ}
    (hQ : ∀ a ∈ Q.support, ∑ l, g l * (tw p a l : ℤ) ≤ x) : ev K dep z Q ∈ Φ.F x := by
  refine Φ.aeval_le hm hK (fun v : Var dep => g v.1.1 * (p : ℤ) ^ v.1.2) _ x Q (fun v _ => hz _ _ v.2) fun a ha => ?_
  rw [weight_eq_sum_tw]
  exact hQ a ha
end ring

section field
variable {K : Type} [Field K] [Finite ι] {N : ℝ}

theorem finite_truncatedPoly (N : ℝ) : Module.Finite K (PolynomialsDegreeLT p dep K N) := by
  have hfin : {a : Mon dep | deg p 1 a < N}.Finite :=
    (finite_deg_le (p := p) N).subset fun a (ha : deg p 1 a < N) => ha.le
  have := hfin.to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport K {a : Mon dep | deg p 1 a < N})

instance (N : ℝ) : Module.Finite K (PolynomialsDegreeLT p dep K N) := finite_truncatedPoly N

variable (p dep K) in
def annihilatedPolynomials (N : ℝ) (b : Submodule K (TruncatedDistribution p dep K N)) : Submodule K (O K dep) :=
  b.dualCoannihilator.map (PolynomialsDegreeLT p dep K N).subtype

theorem perp_ann_eq_inf (M : Submodule K (O K dep)) : annihilatedPolynomials p dep K N (ann p dep K N M) = M ⊓ PolynomialsDegreeLT p dep K N := by
  rw [annihilatedPolynomials, ann, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.map_comap_subtype, inf_comm]
theorem perp_sup_eq_inf (a b : Submodule K (TruncatedDistribution p dep K N)) : annihilatedPolynomials p dep K N (a ⊔ b) = annihilatedPolynomials p dep K N a ⊓ annihilatedPolynomials p dep K N b := by
  rw [annihilatedPolynomials, Submodule.dualCoannihilator_sup_eq, Submodule.map_inf _ (PolynomialsDegreeLT p dep K N).injective_subtype]
  rfl

private theorem dualCoannihilator_inf {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (a b : Submodule K (Module.Dual K V)) :
    (a ⊓ b).dualCoannihilator = a.dualCoannihilator ⊔ b.dualCoannihilator := by
  rw [← Subspace.dualAnnihilator_inj, Submodule.dualAnnihilator_sup_eq]
  simp only [Subspace.dualCoannihilator_dualAnnihilator_eq]

theorem annihilatedPolynomials_inf (a b : Submodule K (TruncatedDistribution p dep K N)) : annihilatedPolynomials p dep K N (a ⊓ b) = annihilatedPolynomials p dep K N a ⊔ annihilatedPolynomials p dep K N b := by
  rw [annihilatedPolynomials, dualCoannihilator_inf, Submodule.map_sup]
  rfl
theorem le_iff_perp_le_perp {a b : Submodule K (TruncatedDistribution p dep K N)} : a ≤ b ↔ annihilatedPolynomials p dep K N b ≤ annihilatedPolynomials p dep K N a := by
  rw [annihilatedPolynomials, annihilatedPolynomials, Submodule.map_le_map_iff_of_injective (PolynomialsDegreeLT p dep K N).injective_subtype,
    ← Subspace.dualAnnihilator_le_dualAnnihilator_iff (W := a.dualCoannihilator), Subspace.dualCoannihilator_dualAnnihilator_eq,
    Subspace.dualCoannihilator_dualAnnihilator_eq]

private theorem finite_perp (b : Submodule K (TruncatedDistribution p dep K N)) : Module.Finite K (annihilatedPolynomials p dep K N b) :=
  Module.Finite.map _ _

private theorem finrank_add_finrank_perp (b : Submodule K (TruncatedDistribution p dep K N)) :
    Module.finrank K b + Module.finrank K (annihilatedPolynomials p dep K N b) = Module.finrank K (PolynomialsDegreeLT p dep K N) := by
  rw [annihilatedPolynomials, Submodule.finrank_map_subtype_eq, Subspace.finrank_add_finrank_dualCoannihilator_eq]

theorem finrank_le_rel {a b : Submodule K (TruncatedDistribution p dep K N)} {M : Submodule K (O K dep)} (hb : M ≤ annihilatedPolynomials p dep K N b)
    (ha : Disjoint M (annihilatedPolynomials p dep K N a)) :
    Module.finrank K M + Module.finrank K b ≤ Module.finrank K ↥(a ⊔ b) := by
  have := finite_perp b
  have := finite_perp (a ⊔ b)
  have : Module.Finite K M := Submodule.finiteDimensional_of_le hb
  have hle : M ⊔ annihilatedPolynomials p dep K N (a ⊔ b) ≤ annihilatedPolynomials p dep K N b := sup_le hb (le_iff_perp_le_perp.1 le_sup_right)
  have hdis : M ⊓ annihilatedPolynomials p dep K N (a ⊔ b) = ⊥ := (ha.mono_right (le_iff_perp_le_perp.1 le_sup_left)).eq_bot
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq M (annihilatedPolynomials p dep K N (a ⊔ b))
  rw [hdis, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_mono hle
  have h3 := finrank_add_finrank_perp b
  have h4 := finrank_add_finrank_perp (a ⊔ b)
  omega

private theorem exists_mem_weightedDegreeGT_iff_weightGe [DecidableEq ι] (γ : ℝ) : ∃ (w : Var dep → ℕ) (s : ℕ),
    ∀ Q : O K dep, Q ∈ weightedDegreeGT p dep K 1 γ ↔ WittJetsTheory.WeightGe w s Q := by
  have := Fintype.ofFinite ι
  let n := Finset.univ.sup dep
  have hn : ∀ l, dep l ≤ n := fun l => Finset.le_sup (Finset.mem_univ l)
  have hone : towerIndicator (Finset.univ : Finset ι) = 1 := funext fun l => ite_eq_left (Finset.mem_univ l)
  refine ⟨wtN p n Finset.univ, (⌊γ * (p : ℝ) ^ n / p⌋ + 1).toNat, fun Q => ?_⟩
  refine forall₂_congr fun a _ => ?_
  have hw := weight_natWeight_mul_eq_deg (p := p) hn Finset.univ a
  rw [hone] at hw
  rw [Int.toNat_le, Int.add_one_le_iff, Int.floor_lt, Int.cast_natCast, div_lt_iff₀ p_pos, hw,
    mul_lt_mul_iff_left₀ (pow_pos p_pos n)]
  rfl

theorem indGt_of_mul [DecidableEq ι] {y : Pt p ι K} {F Q : O K dep} {γ : ℝ} (hF : ev K dep y F ≠ 0)
    (h : F * Q ∈ indGt dep K y 1 γ) : Q ∈ indGt dep K y 1 γ := by
  obtain ⟨w, s, hw⟩ := exists_mem_weightedDegreeGT_iff_weightGe (p := p) (dep := dep) (K := K) γ
  rw [mem_indGt_tr, hw] at h ⊢
  rw [map_mul] at h
  refine h.of_mul ?_
  have hc : constantCoeff (tr dep K y F) = ev K dep y F := by
    rw [constantCoeff_eq, coeff_tr, D_zero, Module.End.one_apply]
  rwa [hc]
end field

end AbcFoundations.WittJets.WittPolynomials
