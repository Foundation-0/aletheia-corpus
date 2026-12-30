module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.TorusAuxiliaryPolynomial

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial WittJetsTheory AbcFoundations.WittJets.WittPolynomials AbcNumberFields.SharpDiscriminant.Aux AbcNumberFields.SharpDiscriminant.Forms
open Fintype (card)

private theorem weightLE_mono₂ {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P : MvPolynomial σ R}
    (h : WeightedDegreeLe w a P) (hab : a ≤ b) : WeightedDegreeLe w b P := fun d hd => (h d hd).trans hab

private theorem weightLE_mul {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P Q : MvPolynomial σ R}
    (hP : WeightedDegreeLe w a P) (hQ : WeightedDegreeLe w b Q) : WeightedDegreeLe w (a + b) (P * Q) := by
  classical
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul P Q hd)
  rw [map_add]
  exact Nat.add_le_add (hP x hx) (hQ y hy)

private theorem weightLe_X_self {σ R : Type} [CommSemiring R] (w : σ → ℕ) (v : σ) :
    WeightedDegreeLe w (w v) (X v : MvPolynomial σ R) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single v 1) (1 : R)).support := hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd')]
  simp [Finsupp.weight_apply]

private theorem weightLe_C_zero {σ R : Type} [CommSemiring R] (w : σ → ℕ) (r : R) :
    WeightedDegreeLe w 0 (C r : MvPolynomial σ R) := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd)]
  simp

private theorem weightLE_pow {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a : ℕ} {P : MvPolynomial σ R}
    (h : WeightedDegreeLe w a P) (k : ℕ) : WeightedDegreeLe w (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using weightLe_C_zero (R := R) w 1
  | succ k ih => exact weightLE_mono₂ (by rw [pow_succ]; exact weightLE_mul ih h) (by rw [Nat.succ_mul])

private theorem weightLE_prod {σ R α : Type} [CommSemiring R] {w : σ → ℕ} {s : Finset α} {f : α → ℕ}
    {g : α → MvPolynomial σ R} (h : ∀ i ∈ s, WeightedDegreeLe w (f i) (g i)) :
    WeightedDegreeLe w (∑ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightLe_C_zero (R := R) w 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact weightLE_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private abbrev chartDep (ι : Type) (m : ℕ) : Option ι ⊕ ι → ℕ := fun _ => m + 1

private def levelZeroUnit {ι : Type} (m : ℕ) (o : Option ι) : Var (chartDep ι m) :=
  ⟨(Sum.inl o, 0), Nat.succ_pos m⟩

private def logCoord {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) : LogVar n m → Var (chartDep ι m)
  | Sum.inl v => ⟨(Sum.inl (v.1.map e.symm), (v.2 : ℕ)), v.2.isLt⟩
  | Sum.inr i => ⟨(Sum.inr (e.symm i), 0), Nat.succ_pos m⟩

private def levelWt (p : ℕ) {κ : Type} {dep : κ → ℕ} (v : Var dep) : ℕ := p ^ v.1.2

private theorem levelWt_logCoord (p : ℕ) {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) (v : LogVar n m) :
    levelWt p (logCoord e v) = logWeight p v := by
  rcases v with v | i
  · rfl
  · simp [levelWt, logCoord, logWeight]

private theorem deg_chart {p : ℕ} [Fact p.Prime] {ι : Type} {m : ℕ} (a : Mon (chartDep ι m)) :
    deg p (1 : Option ι ⊕ ι → ℝ) a = (Finsupp.weight (levelWt p) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [deg, dv, levelWt, chartDep, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul,
    smul_eq_mul, Pi.one_apply, one_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

private theorem ev_X {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : Pt p κ A) (v : Var dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := by
  rw [AbcFoundations.WittJets.WittPolynomials.ev, aeval_X]

private theorem ev_C {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : Pt p κ A) (r : K) : ev K dep z (C r) = algebraMap K A r := by
  rw [AbcFoundations.WittJets.WittPolynomials.ev, aeval_C]

private theorem ev_rename {p : ℕ} {K : Type} [Field K] {κ A τ : Type} [CommRing A]
    [Algebra K A] {dep : κ → ℕ} (z : Pt p κ A) (g : τ → Var dep) (r : MvPolynomial τ K) :
    ev K dep z (rename g r) = aeval (fun i => (z (g i).1.1).coeff (g i).1.2) r := by
  rw [AbcFoundations.WittJets.WittPolynomials.ev, aeval_rename]
  rfl

private theorem coeff_logCoord {p : ℕ} [Fact p.Prime] {A ι : Type} [CommRing A] {n m : ℕ}
    (e : ι ≃ Fin n) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (v : LogVar n m) :
    ((Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (logCoord e v).1.1).coeff (logCoord e v).1.2 =
      logVal p u (fun i => u' (e.symm i)) (fun i => t (e.symm i)) v := by
  rcases v with ⟨o, j⟩ | i
  · cases o <;> rfl
  · simp [logCoord, logVal, WittVector.teichmuller_coeff_zero]

private theorem coeff_zero_pow {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (x : WittVector p A)
    (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private def unitExp (P : ℕ) (c : ℤ) (k : ℕ) : ℕ := c.toNat * (P + k) + (-c).toNat * (P - k)

private theorem unitExp_le {P k : ℕ} (c : ℤ) (hk : k ≤ P) : unitExp P c k ≤ 2 * P * c.natAbs := by
  rw [unitExp, ← Int.toNat_add_toNat_neg_eq_natAbs]
  calc c.toNat * (P + k) + (-c).toNat * (P - k) ≤ c.toNat * (2 * P) + (-c).toNat * (2 * P) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    _ = 2 * P * (c.toNat + (-c).toNat) := by ring

private theorem unit_pow_mul_pow {A : Type} [CommRing A] (a x b : A) (c : ℤ) {P k : ℕ} (hk : k ≤ P)
    (h : x * a ^ (-c).toNat = a ^ c.toNat * b) :
    a ^ (P * c.natAbs) * x ^ k = a ^ unitExp P c k * b ^ k := by
  rw [← Int.toNat_add_toNat_neg_eq_natAbs, unitExp]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  rcases le_total 0 c with hc | hc
  · have h0 : (-c).toNat = 0 := by omega
    rw [h0, pow_zero, mul_one] at h
    rw [h0, h]
    ring
  · have h0 : c.toNat = 0 := by omega
    rw [h0, pow_zero, one_mul] at h
    rw [h0, ← h]
    ring

private def levelZeroForm (K : Type) [Field K] {ι : Type} {n : ℕ} (m P : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K) : O K (chartDep ι m) :=
  ∑ a ∈ r.support, C (r.coeff a) * ∏ i, X (levelZeroUnit m none) ^ unitExp P (c i) (a i) *
    X (levelZeroUnit m (some (e.symm i))) ^ a i

private theorem ev_levelZeroForm {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
    [CommRing A] [Algebra K A] {n : ℕ} (m : ℕ) (e : ι ≃ Fin n) (c : Fin n → ℤ)
    (r : MvPolynomial (Fin n) K)
    (hr : r ∈ levelZeroCoeffs p K n m) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A)
    (x : Fin n → A)
    (h : ∀ i, x i * u.coeff 0 ^ (-c i).toNat = u.coeff 0 ^ (c i).toNat * (u' (e.symm i)).coeff 0) :
    ev K (chartDep ι m)
        (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (levelZeroForm K m (p ^ m) e c r) = u.coeff 0 ^ (p ^ m * ∑ i, (c i).natAbs) * aeval x r := by
  have hsupp : ∀ a ∈ r.support, ∀ i, a i ≤ p ^ m := fun a ha => hr (Finset.mem_coe.mpr ha)
  conv_rhs => rw [r.as_sum]
  rw [map_sum, Finset.mul_sum, levelZeroForm, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [map_mul, map_prod, map_pow, ev_X, ev_C, aeval_monomial]
  simp only [levelZeroUnit, Sum.elim_inl, Option.elim_none, Option.elim_some]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finset.mul_sum,
    ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (unit_pow_mul_pow _ _ _ _ (hsupp a ha i) (h i)).symm

private theorem weightLE_levelZeroForm {p : ℕ} {K : Type} [Field K] {ι : Type} {n : ℕ} (m : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K)
    (hr : r ∈ levelZeroCoeffs p K n m) :
    WeightedDegreeLe (levelWt p) (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m)
      (levelZeroForm K m (p ^ m) e c r) := by
  have hsupp : ∀ a ∈ r.support, ∀ i, a i ≤ p ^ m := fun a ha => hr (Finset.mem_coe.mpr ha)
  have hsum : ∑ i : Fin n, (2 * p ^ m * (c i).natAbs + p ^ m) =
      2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  refine WeightedDegreeLe.sum fun a ha => ?_
  refine weightLE_mono₂ (weightLE_mul (weightLe_C_zero _ _) (weightLE_prod (f := fun i => 2 * p ^ m * (c i).natAbs + p ^ m)
    fun i _ => ?_)) (by rw [zero_add, hsum])
  refine weightLE_mono₂ (weightLE_mul (weightLE_pow (weightLe_X_self _ _) _) (weightLE_pow (weightLe_X_self _ _) _)) ?_
  simp only [levelWt, levelZeroUnit, pow_zero, mul_one]
  exact Nat.add_le_add (unitExp_le _ (hsupp a ha i)) (hsupp a ha i)

private def torusChartPoly (K : Type) [Field K] {ι : Type} {n : ℕ} (m P N₀ : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (Rf : MvPolynomial (LogVar n m) (MvPolynomial (Fin n) K)) :
    O K (chartDep ι m) :=
  X (levelZeroUnit m none) ^ N₀ * ∑ b ∈ Rf.support, levelZeroForm K m P e c (Rf.coeff b) *
    ∏ v ∈ b.support, X (logCoord e v) ^ b v

private theorem ev_torusChartPoly {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
    [CommRing A] [Algebra K A] {n m : ℕ} (N₀ : ℕ) (e : ι ≃ Fin n) (c : Fin n → ℤ)
    (Rf : MvPolynomial (LogVar n m) (MvPolynomial (Fin n) K))
    (hRf : ∀ b, Rf.coeff b ∈ levelZeroCoeffs p K n m)
    (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (x : Fin n → A)
    (h : ∀ i, x i * u.coeff 0 ^ (-c i).toNat = u.coeff 0 ^ (c i).toNat * (u' (e.symm i)).coeff 0) :
    ev K (chartDep ι m)
        (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (torusChartPoly K m (p ^ m) N₀ e c Rf) = u.coeff 0 ^ (N₀ + p ^ m * ∑ i, (c i).natAbs) *
        eval₂ (aeval x).toRingHom
          (logVal p u (fun i => u' (e.symm i)) fun i => t (e.symm i)) Rf := by
  rw [torusChartPoly, map_mul, map_pow, ev_X, map_sum, eval₂_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, ev_levelZeroForm m e c _ (hRf b) u u' t x h, map_prod]
  simp only [map_pow, ev_X, coeff_logCoord, levelZeroUnit, Sum.elim_inl, Option.elim_none,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  ring

private theorem weightLE_torusChartPoly {p : ℕ} {K : Type} [Field K] {ι : Type} {n m : ℕ} (N₀ κ : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (Rf : MvPolynomial (LogVar n m) (MvPolynomial (Fin n) K))
    (hRf : ∀ b, Rf.coeff b ∈ levelZeroCoeffs p K n m) (hW : WeightedDegreeLe (logWeight p) κ Rf) :
    WeightedDegreeLe (levelWt p) (N₀ + (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m + κ))
      (torusChartPoly K m (p ^ m) N₀ e c Rf) := by
  refine weightLE_mul (weightLE_mono₂ (weightLE_pow (weightLe_X_self _ _) N₀) (by simp [levelWt, levelZeroUnit])) ?_
  refine WeightedDegreeLe.sum fun b hb => weightLE_mul (weightLE_levelZeroForm m e c _ (hRf b)) ?_
  refine weightLE_mono₂ (weightLE_prod fun v _ => weightLE_pow (weightLe_X_self _ _) (b v)) ?_
  refine le_of_eq_of_le ?_ (hW b hb)
  simp only [levelWt_logCoord, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]

private theorem prod_pow_eq_prod_pow_towerDegree {p : ℕ} {A : Type} [CommRing A] {n m : ℕ} (y : Fin n → A)
    (b : Fin n × Fin m →₀ ℕ) :
    ∏ v ∈ b.support, (y v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v = ∏ i, y i ^ Finsupp.weight (wD p i) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1 (fun i _ hi => by simp [wD, Ne.symm hi]) (by simp)]
  simp only [wD, ↓reduceIte]
  rw [← pow_mul, mul_comm]

private theorem ev_normedLift {p : ℕ} {K : Type} [Field K] {ι A : Type} [Fintype ι]
    [CommRing A] [Algebra K A] {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : JetPolynomial₂ (MvPolynomial (Fin n) K) n m)
    (hD : ∀ b ∈ q.support, ∀ i, Finsupp.weight (wD p i) b ≤ D * p ^ m) (x : Pt p ι A)
    (x' : Fin n → A) (hx : ∀ i, (x (e.symm i)).coeff 0 * x' i = 1) :
    ev K (fun _ : ι => m + 1) x (normedLift p K e m D q) = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      eval₂ (aeval fun i => (x (e.symm i)).coeff 0).toRingHom
        (fun v => (x (e.symm v.1)).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q := by
  rw [normedLift, map_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have key : (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ∏ v ∈ b.support, (x' v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v =
      ∏ i, (x (e.symm i)).coeff 0 ^ (D * p ^ m - Finsupp.weight (wD p i) b) := by
    rw [prod_pow_eq_prod_pow_towerDegree, ← e.symm.prod_comp (fun l => (x l).coeff 0), ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hD b hb i)
    rw [hd, Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← mul_pow, hx, one_pow, one_mul]
  simp only [map_mul, map_prod, map_pow, ev_X, ev_rename]
  simp only [levelZeroVar, levelSuccVar, mul_pow, Finset.prod_mul_distrib, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [← key]
  ring

private theorem torusForm_of_chartForm {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}
    [Fintype ι] (e : ι ≃ Fin (card ι)) (m D k : ℕ)
    (q : JetPolynomial₂ (MvPolynomial (Fin (card ι)) K) (card ι) m)
    (hD : ∀ b ∈ q.support, ∀ i, Finsupp.weight (wD p i) b ≤ D * p ^ m) (c : ι → ℤ) (ε N κ N' N₀ : ℕ)
    (hC : ChartForm p K (levelZeroCoeffs p K (card ι) m) κ q (fun i => c (e.symm i)) ε N')
    (hN : N * p ^ m = N₀ + p ^ m * ∑ l, (c l).natAbs + N')
    (hk : κ + N₀ + 2 * (p ^ m * ∑ l, (c l).natAbs) + card ι * p ^ m ≤ k * p ^ m) :
    TorusForm p m K (normedLift p K e m D q) D k c ε N := by
  obtain ⟨Rf, hRfV, hRfW, hRf⟩ := hC
  have hsum : ∑ i, (c (e.symm i)).natAbs = ∑ l, (c l).natAbs :=
    e.symm.sum_comp fun l => (c l).natAbs
  refine ⟨torusChartPoly K m (p ^ m) N₀ e (fun i => c (e.symm i)) Rf, ?_, ?_⟩
  · have hW := weightLE_torusChartPoly N₀ κ e (fun i => c (e.symm i)) Rf hRfV hRfW
    rw [hsum] at hW
    intro a ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := by
      have := (Fact.out : p.Prime).pos
      positivity
    change deg p 1 a ≤ _
    rw [deg_chart, div_le_iff₀ hp]
    exact_mod_cast (hW a (Finset.mem_coe.mp ha)).trans (by omega)
  · intro A _ _ x u' u t hx hu ht hxu
    have hx' : ∀ i, (x (e.symm i)).coeff 0 * ↑(hx (e.symm i)).unit⁻¹ = 1 :=
      fun i => (hx (e.symm i)).mul_val_inv
    have hlev : ∀ l, (x l).coeff 0 * u.coeff 0 ^ (-c l).toNat =
        u.coeff 0 ^ (c l).toNat * (u' l).coeff 0 := by
      intro l
      have h0 := hxu l 0 (Nat.succ_pos m)
      rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeff_zero_pow,
        coeff_zero_pow] at h0
    have hform := hRf A (aeval fun i => (x (e.symm i)).coeff 0) (fun i => x (e.symm i))
      (fun i => u' (e.symm i)) u (fun i => ↑(hx (e.symm i)).unit⁻¹) (fun i => t (e.symm i)) hx' hu
      (fun i => ht (e.symm i)) (fun i j hj => hxu (e.symm i) j (Nat.lt_succ_of_le hj))
    rw [ev_normedLift e m D q hD x _ hx',
      ev_torusChartPoly N₀ e (fun i => c (e.symm i)) Rf hRfV u u' t _ (fun i => hlev (e.symm i)),
      ← hform, hsum, hN]
    ring

theorem normedLiftForms_holds : NormedLiftForms := by
  intro p _ K _ _ hC ι _ _ e l _g m D W q _ hlD hnW hV hqD hqW comp_eq_chart e' ε N hK
  obtain ⟨hZ, hF, hCr⟩ := hC
  have hsum : ∑ i, (e' (e.symm i)).natAbs = ∑ l, (e' l).natAbs :=
    e.symm.sum_comp fun l => (e' l).natAbs
  have hnP : card ι * p ^ m ≤ W * p ^ m := Nat.mul_le_mul_right _ hnW
  rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨⟨l₀, hl₀⟩, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine torusForm_of_chartForm e m D _ q hqD 0 0 0 (2 * (W * p ^ m)) 0 0
      (hZ _ _ _ _ _ q hV hqW) (by simp) ?_
    simp only [Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero, mul_zero, add_zero]
    have e1 : (5 * W + D) * p ^ m = 5 * (W * p ^ m) + D * p ^ m := by ring
    omega
  · have hcF : ¬ (p : ℤ) ∣ e' (e.symm (e l₀)) := by simpa using hl₀
    have hFe := hF _ _ _ _ _ q hV hqW (fun i => e' (e.symm i)) (e l₀) _ hcF (comp_eq_chart _ _)
    rw [hsum] at hFe
    generalize hM : min ((l + 10 * card ι + 10 + ∑ l, (e' l).natAbs) * p ^ m) (W * p ^ m) = M at hFe
    have h1 : M ≤ (D + ∑ l, (e' l).natAbs) * p ^ m := by
      rw [← hM]
      exact (min_le_left _ _).trans (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨N₀, hN₀⟩ := Nat.exists_eq_add_of_le (show M + p ^ m * ∑ l, (e' l).natAbs ≤
        (D + 2 * ∑ l, (e' l).natAbs) * p ^ m by
      generalize ∑ l, (e' l).natAbs = S at h1 ⊢
      have e2 : (D + 2 * S) * p ^ m = (D + S) * p ^ m + p ^ m * S := by ring
      omega)
    refine torusForm_of_chartForm e m D _ q hqD e' 0 _ _ _ N₀ hFe ?_ ?_
    · rw [hN₀]
      ring
    · generalize ∑ l, (e' l).natAbs = S at h1 hN₀ ⊢
      have e1 : (5 * W + D + 3 * S) * p ^ m =
          5 * (W * p ^ m) + (D + S) * p ^ m + 2 * (p ^ m * S) := by
        ring
      have e2 : (D + 2 * S) * p ^ m = (D + S) * p ^ m + p ^ m * S := by ring
      omega
  · refine torusForm_of_chartForm e m D _ q hqD e' 1 _ _ _ 0 (hCr _ _ _ _ _ q hV hqW _) (by ring) ?_
    generalize ∑ l, (e' l).natAbs = S
    have e1 : (5 * W + D + 3 * S) * p ^ m = 5 * (W * p ^ m) + D * p ^ m + 3 * (p ^ m * S) := by ring
    omega

end AbcNumberFields.V.Four
