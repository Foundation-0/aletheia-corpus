module
public import AbcConjecture.NumberFields.Vojta.Taylor.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Taylor
open AbcFoundations.WittJets.WittPolynomials MvPolynomial

section filtrations
variable {σ S : Type} [CommRing S]

def coeffFil (Φ : WittJetsTheory.Fil S) (w : (σ →₀ ℕ) →+ ℤ) : WittJetsTheory.Fil (MvPolynomial σ S) where
  F x :=
    { carrier := {P | ∀ J, P.coeff J ∈ Φ.F (x + w J)}
      add_mem' := fun {a b} ha hb J => add_mem (ha J) (hb J)
      zero_mem' := fun J => zero_mem _
      neg_mem' := fun {a} ha J => by rw [coeff_neg]; exact neg_mem (ha J) }
  one J := by
    classical
    show (1 : MvPolynomial σ S).coeff J ∈ Φ.F (0 + w J)
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using Φ.one
    · exact zero_mem _
  mul {x y a b} ha hb J := by
    classical
    show (a * b).coeff J ∈ Φ.F (x + y + w J)
    rw [coeff_mul]
    refine sum_mem fun e he => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at he
    have hxy : x + y + w J = x + w e.1 + (y + w e.2) := by rw [← he, map_add]; ring
    rw [hxy]
    exact Φ.mul (ha e.1) (hb e.2)

theorem mem_coeffFil {Φ : WittJetsTheory.Fil S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} {P : MvPolynomial σ S} :
    P ∈ (coeffFil Φ w).F x ↔ ∀ J, P.coeff J ∈ Φ.F (x + w J) := Iff.rfl

theorem coeffFil_mono {Φ : WittJetsTheory.Fil S} (hΦ : Monotone Φ.F) (w : (σ →₀ ℕ) →+ ℤ) :
    Monotone (coeffFil Φ w).F := fun x y h P hP J =>
  hΦ (by linarith) ((mem_coeffFil.1 hP) J)

variable (S) in
def signFil : WittJetsTheory.Fil S where
  F x := if 0 ≤ x then ⊤ else ⊥
  one := by simp
  mul {x y a b} ha hb := by
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · simp [add_nonneg hx hy]
      · simp only [hy, ite_false, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]; exact zero_mem _
    · simp only [hx, ite_false, AddSubgroup.mem_bot] at ha
      rw [ha, zero_mul]; exact zero_mem _

theorem mem_signFil {x : ℤ} {a : S} : a ∈ (signFil S).F x ↔ 0 ≤ x ∨ a = 0 := by
  show a ∈ (if 0 ≤ x then ⊤ else ⊥ : AddSubgroup S) ↔ _
  split_ifs with h <;> simp [h]

theorem signFil_mono : Monotone (signFil S).F := fun x y h a ha => by
  rw [mem_signFil] at ha ⊢
  rcases ha with ha | ha
  · exact Or.inl (ha.trans h)
  · exact Or.inr ha

end filtrations

section products
variable {p : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R] {F : WittJetsTheory.Fil R} {m : ℕ}

theorem inFiltration_prod_pow (z : σ → WittVector p R) (γ : σ → ℤ) (hz : ∀ v, WittJetsTheory.ComponentsInFiltration F (γ v) m (z v))
    (d : σ →₀ ℕ) : WittJetsTheory.ComponentsInFiltration F (Finsupp.weight γ d) m (d.prod fun v e => z v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (WittJetsTheory.ComponentsInFiltration.one : WittJetsTheory.ComponentsInFiltration F 0 m (1 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _), map_add, Finsupp.weight_single,
      nsmul_eq_mul]
    exact ((hz v).pow k).mul ih

theorem inFiltration_pow_sub_pow {z z' : WittVector p R} {γ δ : ℤ} (hz : WittJetsTheory.ComponentsInFiltration F γ m z)
    (hz' : WittJetsTheory.ComponentsInFiltration F γ m z') (hd : WittJetsTheory.ComponentsInFiltration F (δ + γ) m (z - z')) (k : ℕ) :
    WittJetsTheory.ComponentsInFiltration F (δ + k * γ) m (z ^ k - z' ^ k) := by
  rcases k with _ | k
  · simp only [pow_zero, sub_self]; exact WittJetsTheory.ComponentsInFiltration.zero
  rw [← geom_sum₂_mul]
  refine ((WittJetsTheory.ComponentsInFiltration.sum (γ := k * γ) fun i hi => ?_).mul hd).of_eq (by push_cast; ring)
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((hz.pow i).mul (hz'.pow (k + 1 - 1 - i))).of_eq ?_
  rw [Nat.add_sub_cancel, Nat.cast_sub hi]; ring

theorem inFiltration_prod_pow_sub (z z' : σ → WittVector p R) (γ : σ → ℤ) (δ : ℤ)
    (hz : ∀ v, WittJetsTheory.ComponentsInFiltration F (γ v) m (z v)) (hz' : ∀ v, WittJetsTheory.ComponentsInFiltration F (γ v) m (z' v))
    (hd : ∀ v, WittJetsTheory.ComponentsInFiltration F (δ + γ v) m (z v - z' v)) (d : σ →₀ ℕ) :
    WittJetsTheory.ComponentsInFiltration F (δ + Finsupp.weight γ d) m ((d.prod fun v e => z v ^ e) - d.prod fun v e => z' v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simp only [Finsupp.prod_zero_index, sub_self]; exact WittJetsTheory.ComponentsInFiltration.zero
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _),
      Finsupp.prod_single_index (h := fun v e => z' v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul,
      show ∀ a a' c c' : WittVector p R, a * c - a' * c' = a * (c - c') + (a - a') * c' from
        fun _ _ _ _ => by ring]
    exact ((((hz v).pow k).mul ih).of_eq (by ring)).add
      (((inFiltration_pow_sub_pow (hz v) (hz' v) (hd v) k).mul (inFiltration_prod_pow z' γ hz' b)).of_eq (by ring))

end products

section weights
variable {κ : Type} {dep : κ → ℕ}

def levelWeight (p : ℕ) (dep : κ → ℕ) : Mon dep →+ ℤ := Finsupp.weight fun v : Var dep => (p : ℤ) ^ v.1.2

theorem levelWeight_eq_sum_tw (p : ℕ) [Fintype κ] [DecidableEq κ] (J : Mon dep) :
    levelWeight p dep J = ∑ l, (tw p J l : ℤ) := by
  induction J using Finsupp.induction_linear with
  | zero => simp [tw]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [tw, map_add, Nat.cast_add]
  | single v k =>
    rw [levelWeight, Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [tw, Finsupp.weight_single]
    · intro l _ hl
      simp [tw, Finsupp.weight_single, Ne.symm hl]
    · simp

theorem deg_eq_levelWeight {p : ℕ} [Fact p.Prime] [Fintype κ] [DecidableEq κ] {m : ℕ}
    (J : Mon fun _ : κ => m + 1) : deg p 1 J = (levelWeight p _ J : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [deg_eq_tw, levelWeight_eq_sum_tw]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.one_apply, one_mul]
  rw [pow_succ, mul_div_mul_right _ _ hp]

theorem weight_sumElim {ν : Type} [Fintype ν] [Fintype κ] (a b : ℤ) (d : ν ⊕ κ →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ : ν => a) fun _ : κ => b) d =
      a * ∑ l, (d (.inl l) : ℤ) + b * ∑ k, (d (.inr k) : ℤ) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, mul_comm]

end weights

section points
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem inFiltration_coeffFil_map_C {σ : Type} (Φ : WittJetsTheory.Fil S) (w : (σ →₀ ℕ) →+ ℤ) {γ : ℤ} {m : ℕ} {a : WittVector p S}
    (ha : WittJetsTheory.ComponentsInFiltration Φ γ m a) :
    WittJetsTheory.ComponentsInFiltration (coeffFil Φ w) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) := by
  classical
  intro j hj
  rw [WittVector.map_coeff, mem_coeffFil]
  intro J
  rw [coeff_C]
  split_ifs with hJ
  · subst hJ; simpa using ha j hj
  · exact zero_mem _

omit [Fact p.Prime] in
theorem inFiltration_signFil_zero {m : ℕ} (a : WittVector p S) : WittJetsTheory.ComponentsInFiltration (signFil S) 0 m a := fun j _ => by
  rw [mem_signFil]; left; simp

omit [Fact p.Prime] in
theorem X_mem_coeffFil {σ : Type} {Φ : WittJetsTheory.Fil S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} (v : σ)
    (h1 : x + w (Finsupp.single v 1) = 0) : (X v : MvPolynomial σ S) ∈ (coeffFil Φ w).F x := by
  classical
  rw [mem_coeffFil]
  intro J
  rw [coeff_X]
  split_ifs with hJ
  · subst hJ; rw [h1]; exact Φ.one
  · exact zero_mem _

omit [Fact p.Prime] in
theorem X_mem_levelFil {κ : Type} {dep : κ → ℕ} (Φ : WittJetsTheory.Fil S) (k : ℤ) (v : Var dep) :
    (X v : O S dep) ∈ (coeffFil Φ (k • levelWeight p dep)).F (-k * (p : ℤ) ^ v.1.2) :=
  X_mem_coeffFil v (by simp [levelWeight, Finsupp.weight_single])

omit [Fact p.Prime] in
theorem inFiltration_coeffFil_universal {κ : Type} {dep : κ → ℕ} (Φ : WittJetsTheory.Fil S) (k : ℤ) (m : ℕ) (l : κ) :
    WittJetsTheory.ComponentsInFiltration (coeffFil Φ (k • levelWeight p dep)) (-k) m (uni p dep S l) := by
  intro j _
  show (if h : j < dep l then (X (⟨(l, j), h⟩ : Var dep) : MvPolynomial (Var dep) S) else 0) ∈
    (coeffFil Φ (k • levelWeight p dep)).F (-k * (p : ℤ) ^ j)
  split_ifs with h
  · exact X_mem_levelFil Φ k ⟨(l, j), h⟩
  · exact zero_mem _

end points

section counting
variable {ν κ : Type} [Fintype ν] [Fintype κ]

theorem two_le_of_support {d : ν ⊕ κ →₀ ℕ} (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l)) :
    2 ≤ ∑ l, (d (.inl l) : ℤ) + 2 * ∑ k, (d (.inr k) : ℤ) ∧
      1 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
  have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  rcases h with ⟨k, hk⟩ | h
  · have h1 : (1 : ℤ) ≤ d (.inr k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h2 : (d (.inr k) : ℤ) ≤ ∑ k, (d (.inr k) : ℤ) :=
      Finset.single_le_sum (f := fun k => (d (.inr k) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ k)
    constructor <;> linarith
  · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    constructor <;> linarith

theorem two_le_of_support_of_unknown {d : ν ⊕ κ →₀ ℕ} (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l))
    (hl : ∃ l, d (.inl l) ≠ 0) : 2 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
  have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  obtain ⟨l, hl⟩ := hl
  have h1 : (1 : ℤ) ≤ d (.inl l) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl
  have h2 : (d (.inl l) : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) :=
    Finset.single_le_sum (f := fun l => (d (.inl l) : ℤ)) (fun _ _ => Int.natCast_nonneg _) (Finset.mem_univ l)
  rcases h with ⟨k, hk⟩ | h
  · have h3 : (1 : ℤ) ≤ d (.inr k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h4 : (d (.inr k) : ℤ) ≤ ∑ k, (d (.inr k) : ℤ) :=
      Finset.single_le_sum (f := fun k => (d (.inr k) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ k)
    linarith
  · have h3 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    linarith

end counting

section iteration
variable {p : ℕ} [Fact p.Prime] {S ν κ : Type} [CommRing S]

def fixedPointStep (m : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S))
    (η : Pt p ν (O S fun _ : κ => m + 1)) (i : ν) : WittVector p (O S fun _ : κ => m + 1) :=
  eval₂ (WittVector.map C) (Sum.elim η (uni p _ S)) (N i)

theorem fixedPointStep_inFiltration [Fintype ν] [Fintype κ] {Φ : WittJetsTheory.Fil S} (hΦ : Monotone Φ.F) {m c : ℕ}
    {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)} (hN : ∀ i a, WittJetsTheory.ComponentsInFiltration Φ c m ((N i).coeff a))
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η : Pt p ν (O S fun _ : κ => m + 1)}
    (hΨ : ∀ i, WittJetsTheory.ComponentsInFiltration (coeffFil Φ ((2 * c : ℤ) • levelWeight p fun _ : κ => m + 1)) (-c) m (η i))
    (hΓ : ∀ i, WittJetsTheory.ComponentsInFiltration (coeffFil (signFil S) (levelWeight p fun _ : κ => m + 1)) (-1) m (η i)) (i : ν) :
    WittJetsTheory.ComponentsInFiltration (coeffFil Φ ((2 * c : ℤ) • levelWeight p fun _ : κ => m + 1)) (-c) m (fixedPointStep m N η i) ∧
      WittJetsTheory.ComponentsInFiltration (coeffFil (signFil S) (levelWeight p fun _ : κ => m + 1)) (-1) m (fixedPointStep m N η i) := by
  rw [fixedPointStep, eval₂_eq]
  constructor
  · have hz : ∀ v, WittJetsTheory.ComponentsInFiltration (coeffFil Φ ((2 * c : ℤ) • levelWeight p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => -(c : ℤ)) (fun _ : κ => -(2 * c : ℤ)) v) m (Sum.elim η (uni p _ S) v) := by
      rintro (l | l)
      · exact hΨ l
      · exact inFiltration_coeffFil_universal Φ (2 * c) m l
    refine WittJetsTheory.ComponentsInFiltration.sum fun d hd => ?_
    refine ((inFiltration_coeffFil_map_C Φ _ (hN i d)).mul (inFiltration_prod_pow _ _ hz d)).mono (coeffFil_mono hΦ _) ?_
    rw [weight_sumElim]
    have h2 := (two_le_of_support (hsupp i d hd)).1
    nlinarith [mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg c)]
  · have hz : ∀ v, WittJetsTheory.ComponentsInFiltration (coeffFil (signFil S) (levelWeight p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim η (uni p _ S) v) := by
      rintro (l | l)
      · exact hΓ l
      · simpa using inFiltration_coeffFil_universal (signFil S) 1 m l
    refine WittJetsTheory.ComponentsInFiltration.sum fun d hd => ?_
    refine ((inFiltration_coeffFil_map_C (signFil S) _ (inFiltration_signFil_zero (m := m) ((N i).coeff d))).mul
      (inFiltration_prod_pow _ _ hz d)).mono (coeffFil_mono signFil_mono _) ?_
    rw [weight_sumElim]
    have h1 := (two_le_of_support (hsupp i d hd)).2
    linarith

theorem fixedPointStep_sub [Fintype ν] [Fintype κ] {m : ℕ} {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)}
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η η' : Pt p ν (O S fun _ : κ => m + 1)} {r : ℕ}
    (hη : ∀ i, WittJetsTheory.ComponentsInFiltration (coeffFil (signFil S) (levelWeight p fun _ : κ => m + 1)) (-1) m (η i))
    (hη' : ∀ i, WittJetsTheory.ComponentsInFiltration (coeffFil (signFil S) (levelWeight p fun _ : κ => m + 1)) (-1) m (η' i))
    (hd : ∀ i, WittJetsTheory.ComponentsInFiltration (coeffFil (signFil S) (levelWeight p fun _ : κ => m + 1)) (-(r : ℤ) - 1) m
      (η i - η' i)) (i : ν) :
    WittJetsTheory.ComponentsInFiltration (coeffFil (signFil S) (levelWeight p fun _ : κ => m + 1)) (-(r : ℤ) - 2) m
      (fixedPointStep m N η i - fixedPointStep m N η' i) := by
  rw [fixedPointStep, fixedPointStep, eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine WittJetsTheory.ComponentsInFiltration.sum fun d hd' => ?_
  rw [← mul_sub]
  by_cases hA : ∀ l, d (.inl l) = 0
  · have he : (∏ v ∈ d.support, Sum.elim η (uni p _ S) v ^ d v) =
        ∏ v ∈ d.support, Sum.elim η' (uni p _ S) v ^ d v := by
      refine Finset.prod_congr rfl fun v hv => ?_
      rcases v with l | l
      · exact absurd (hA l) (Finsupp.mem_support_iff.mp hv)
      · rfl
    rw [he, sub_self, mul_zero]
    exact WittJetsTheory.ComponentsInFiltration.zero
  · push Not at hA
    have hz : ∀ ζ : Pt p ν (O S fun _ : κ => m + 1),
        (∀ i, WittJetsTheory.ComponentsInFiltration (coeffFil (signFil S) (levelWeight p fun _ : κ => m + 1)) (-1) m (ζ i)) →
        ∀ v, WittJetsTheory.ComponentsInFiltration (coeffFil (signFil S) (levelWeight p fun _ : κ => m + 1))
          (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim ζ (uni p _ S) v) := by
      intro ζ hζ v
      rcases v with l | l
      · exact hζ l
      · simpa using inFiltration_coeffFil_universal (signFil S) 1 m l
    have hdv : ∀ v, WittJetsTheory.ComponentsInFiltration (coeffFil (signFil S) (levelWeight p fun _ : κ => m + 1))
        (-(r : ℤ) + Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
        (Sum.elim η (uni p _ S) v - Sum.elim η' (uni p _ S) v) := by
      rintro (l | l)
      · exact (hd l).of_eq (by simp only [Sum.elim_inl]; ring)
      · simp only [Sum.elim_inr, sub_self]
        exact WittJetsTheory.ComponentsInFiltration.zero
    refine ((inFiltration_coeffFil_map_C (signFil S) _ (inFiltration_signFil_zero (m := m) ((N i).coeff d))).mul
      (inFiltration_prod_pow_sub _ _ _ _ (hz η hη) (hz η' hη') hdv d)).mono (coeffFil_mono signFil_mono _) ?_
    rw [weight_sumElim]
    have h2 := two_le_of_support_of_unknown (hsupp i d hd') hA
    linarith

end iteration

theorem fixedPoint : FixedPoint := by
  intro p _ S ν κ _ _ _ _ Φ m c t N hΦ hN hsupp
  have e : ∀ n, (fixedPointStep m N)^[n + 1] 0 = fixedPointStep m N ((fixedPointStep m N)^[n] 0) :=
    fun n => Function.iterate_succ_apply' _ _ _
  have good : ∀ r i,
      WittJetsTheory.ComponentsInFiltration (coeffFil Φ ((2 * c : ℤ) • levelWeight p fun _ : κ => m + 1)) (-c) m
        ((fixedPointStep m N)^[r] 0 i) ∧
      WittJetsTheory.ComponentsInFiltration (coeffFil (signFil S) (levelWeight p fun _ : κ => m + 1)) (-1) m
        ((fixedPointStep m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; exact ⟨WittJetsTheory.ComponentsInFiltration.zero, WittJetsTheory.ComponentsInFiltration.zero⟩
    | succ r ih =>
      intro i
      rw [e r]
      exact fixedPointStep_inFiltration hΦ hN hsupp (fun i => (ih i).1) (fun i => (ih i).2) i
  have diff : ∀ r : ℕ, ∀ i, WittJetsTheory.ComponentsInFiltration (coeffFil (signFil S) (levelWeight p fun _ : κ => m + 1)) (-(r : ℤ) - 1) m
      ((fixedPointStep m N)^[r + 1] 0 i - (fixedPointStep m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; simpa using (good 1 i).2
    | succ r ih =>
      intro i
      have h := fixedPointStep_sub hsupp (fun i => (good (r + 1) i).2) (fun i => (good r i).2) ih i
      rw [← e (r + 1), ← e r] at h
      exact h.of_eq (by push_cast; ring)
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hpm : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  refine ⟨(fixedPointStep m N)^[t * p ^ m] 0, fun i j hj => ⟨?_, ?_, ?_⟩⟩
  · have h := mem_coeffFil.1 ((good (t * p ^ m) i).2 j hj)
    rw [weightedDegreeGE, mem_restrictSupport_iff]
    intro J hJ
    rcases mem_signFil.1 (h J) with h0 | h0
    · show (p : ℝ) ^ j / (p : ℝ) ^ m ≤ deg p 1 J
      rw [deg_eq_levelWeight, div_le_div_iff_of_pos_right hpm]
      have h1 : (p : ℤ) ^ j ≤ levelWeight p (fun _ : κ => m + 1) J := by linarith
      exact_mod_cast h1
    · exact absurd h0 (mem_support_iff.mp hJ)
  · intro J
    refine hΦ ?_ (mem_coeffFil.1 ((good (t * p ^ m) i).1 j hj) J)
    rw [AddMonoidHom.smul_apply, smul_eq_mul, levelWeight_eq_sum_tw]
    have h0 : (0 : ℤ) ≤ c * p ^ j := by positivity
    linarith
  · have e' : eval₂ (WittVector.map C) (Sum.elim ((fixedPointStep m N)^[t * p ^ m] 0)
        (uni p (fun _ : κ => m + 1) S)) (N i) = (fixedPointStep m N)^[t * p ^ m + 1] 0 i := by
      rw [e]; rfl
    rw [e', ← neg_sub]
    have h := mem_coeffFil.1 ((diff (t * p ^ m) i).neg j hj)
    rw [weightedDegreeGE, mem_restrictSupport_iff]
    intro J hJ
    rcases mem_signFil.1 (h J) with h0 | h0
    · show (t : ℝ) ≤ deg p 1 J
      rw [deg_eq_levelWeight, le_div_iff₀ hpm]
      have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ hp1
      have h2 : ((t * p ^ m : ℕ) : ℤ) + 1 ≤ (((t * p ^ m : ℕ) : ℤ) + 1) * (p : ℤ) ^ j :=
        le_mul_of_one_le_right (by positivity) h1
      have h3 : ((t * p ^ m : ℕ) : ℤ) ≤ levelWeight p (fun _ : κ => m + 1) J := by nlinarith
      push_cast at h3
      exact_mod_cast h3
    · exact absurd h0 (mem_support_iff.mp hJ)

end AbcNumberFields.V.Taylor
