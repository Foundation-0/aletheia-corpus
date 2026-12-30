module
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.Statements

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Aux.Exchange
open MvPolynomial WittJetsTheory AbcNumberFields.SharpDiscriminant.Aux

theorem fil_mem_of_eq {S : Type} [CommRing S] (Ψ : Fil S) {a : S} {x y : ℤ} (h : a ∈ Ψ.F x) (hxy : x = y) :
    a ∈ Ψ.F y := hxy ▸ h

theorem fil_pow_mem {S : Type} [CommRing S] (Ψ : Fil S) {a : S} {w : ℤ} (h : a ∈ Ψ.F w) (n : ℕ) :
    a ^ n ∈ Ψ.F (n * w) := by
  induction n with
  | zero => simpa using Ψ.one
  | succ n ih =>
    rw [pow_succ]
    exact fil_mem_of_eq Ψ (Ψ.mul ih h) (by push_cast; ring)

theorem fil_prod_mem {S ι : Type} [CommRing S] (Ψ : Fil S) (t : Finset ι) (a : ι → S) (w : ι → ℤ)
    (h : ∀ i ∈ t, a i ∈ Ψ.F (w i)) : ∏ i ∈ t, a i ∈ Ψ.F (∑ i ∈ t, w i) := by
  induction t using Finset.cons_induction with
  | empty => simpa using Ψ.one
  | cons i t hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact Ψ.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem deg_pow_mem {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : Deg K R s H) {a : R}
    {g : ℕ} (h : a ∈ Φ.F g) (n : ℕ) : a ^ n ∈ Φ.F (n * g) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]
    exact Φ.mul ih h

theorem exists_unit_pow {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : Deg K R s H)
    {M M' : R} {g : ℕ} (hMM : M * M' = 1) (hM : M ∈ Φ.F g) (hM' : M' ∈ Φ.F g) (N d B : ℕ)
    (h₁ : N ≤ d + B) (h₂ : d ≤ N + B) : ∃ U ∈ Φ.F (g * B), M' ^ N = U * M' ^ d := by
  rcases le_total d N with h | h
  · refine ⟨M' ^ (N - d), Φ.mono ?_ (deg_pow_mem Φ hM' (N - d)), ?_⟩
    · rw [mul_comm]; exact Nat.mul_le_mul_left g (by omega)
    · rw [← pow_add, Nat.sub_add_cancel h]
  · refine ⟨M ^ (d - N), Φ.mono ?_ (deg_pow_mem Φ hM (d - N)), ?_⟩
    · rw [mul_comm]; exact Nat.mul_le_mul_left g (by omega)
    · have e : M' ^ d = M' ^ (d - N) * M' ^ N := by rw [← pow_add, Nat.sub_add_cancel h]
      rw [e, ← mul_assoc, ← mul_pow, hMM, one_pow, one_mul]

theorem C_pow_weight {R σ τ : Type} [CommRing R] (w : σ → ℕ) (a : R) (b : σ →₀ ℕ) :
    (C (a ^ Finsupp.weight w b) : MvPolynomial τ R) = b.prod fun v e => C (a ^ w v) ^ e := by
  have h : ∀ v, (C (a ^ w v) : MvPolynomial τ R) ^ b v = C (a ^ (b v * w v)) := fun v => by
    rw [← map_pow, ← pow_mul, Nat.mul_comm]
  rw [Finsupp.prod, Finset.prod_congr rfl fun v _ => h v, ← map_prod, Finset.prod_pow_eq_pow_sum,
    Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]

theorem weight_cast {σ : Type} (w : σ → ℕ) (b : σ →₀ ℕ) :
    (Finsupp.weight w b : ℤ) = ∑ v ∈ b.support, (b v : ℤ) * w v := by
  simp [Finsupp.weight_apply, Finsupp.sum]

variable (p : ℕ)

theorem sum_radius_mul_coordWeight {s m : ℕ} (r : Fin s → ℤ) (v : Fin s × Fin m) :
    ∑ i, r i * (wD p i v : ℤ) = r v.1 * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [wD, mul_ite]

theorem cost_sum_eq_weight_sub_sum_exchangeRadius_mul {s m : ℕ} (α g : ℕ) (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    ∑ v ∈ b.support, (b v : ℤ) * ((α * ((v.2 : ℕ) + 1) - exchangeRadius g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) =
      α * (Finsupp.weight (wW p) b : ℤ) - ∑ i, (exchangeRadius g i₀ i : ℤ) * (Finsupp.weight (wD p i) b : ℤ) := by
  simp only [weight_cast, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [show ∑ i, (exchangeRadius g i₀ i : ℤ) * ((b v : ℤ) * (wD p i v : ℤ)) =
      (b v : ℤ) * ∑ i, (exchangeRadius g i₀ i : ℤ) * (wD p i v : ℤ) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring,
    sum_radius_mul_coordWeight p (fun i => (exchangeRadius g i₀ i : ℤ)) v]
  simp only [wW]
  push_cast
  ring

variable (K : Type) [Field K]

theorem hasSlopeDegreeLECost_exchange (hCF : SlopeDegreeCostFiltrationLaws p K) {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : Deg K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m → JetPolynomial₂ R s m) (Q : JetPolynomial₂ R s m) (hMM : M * M' = 1)
    (hM : M ∈ Φ.F g) (hM' : M' ∈ Φ.F g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, HasSlopeDegreeLECost p K Φ g α i₀ ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (hsh : ∀ b ∈ Q.support, Shell p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.F D) (α : ℕ) (hα : α ≥ 8 * g) :
    HasSlopeDegreeLECost p K Φ g α i₀ ((D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
      ∑ i, (exchangeRadius g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m)) (exchange i₀ η M' (l * p ^ m) Q) := by
  obtain ⟨Ψ, hmono, hiff, hCst, hXv⟩ := hCF s H m g α R Φ i₀
  refine (hiff _ _).mp ?_
  have hvar : ∀ v : Fin s × Fin m,
      C (M' ^ wD p i₀ v) * (if v.1 = i₀ then η v.2 else X v) ∈
        Ψ.F ((α * ((v.2 : ℕ) + 1) - exchangeRadius g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
    intro v
    by_cases hv : v.1 = i₀
    · have e1 : wD p i₀ v = p ^ ((v.2 : ℕ) + 1) := by simp [wD, hv]
      have e2 : exchangeRadius g i₀ v.1 = 4 * g := by simp [exchangeRadius, hv]
      have e3 : (if v.1 = i₀ then η v.2 else X v) = η v.2 := by simp [hv]
      rw [e1, e2, e3]
      have h := (hiff _ _).mpr (hη α hα v.2)
      exact_mod_cast h
    · have e1 : wD p i₀ v = 0 := by simp [wD, hv]
      have e3 : (if v.1 = i₀ then η v.2 else X v) = X v := by simp [hv]
      rw [e1, e3, pow_zero, map_one, one_mul]
      exact hXv v
  unfold exchange
  rw [Q.as_sum, map_sum, Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  obtain ⟨hdev, hwt, -⟩ := hsh b hb
  obtain ⟨U, hU, hUeq⟩ := exists_unit_pow Φ hMM hM hM' (l * p ^ m) (Finsupp.weight (wD p i₀) b) (c * p ^ m)
    (by zify; linarith [(abs_le.mp (hdev i₀)).1]) (by zify; linarith [(abs_le.mp (hdev i₀)).2])
  have hw := C_pow_weight (τ := Fin s × Fin m) (wD p i₀) M' b
  have heq : C (M' ^ (l * p ^ m)) *
      aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) (monomial b (Q.coeff b)) =
      C (Q.coeff b) * C U *
        b.prod (fun v e => (C (M' ^ wD p i₀ v) * (if v.1 = i₀ then η v.2 else X v)) ^ e) := by
    simp only [aeval_monomial, algebraMap_eq, mul_pow, Finsupp.prod_mul, ← hw, hUeq, map_mul]
    ring
  have hle : (D : ℤ) + ((g * (c * p ^ m) : ℕ) : ℤ) + ∑ v ∈ b.support, (b v : ℤ) *
      ((α * ((v.2 : ℕ) + 1) - exchangeRadius g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) ≤
      (D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
        ∑ i, (exchangeRadius g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) := by
    rw [cost_sum_eq_weight_sub_sum_exchangeRadius_mul p α g i₀ b]
    have h1 : (α : ℤ) * (Finsupp.weight (wW p) b : ℤ) ≤ α * w₀ :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hwt) (by positivity)
    have h2 : ∑ i, (exchangeRadius g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) ≤
        ∑ i, (exchangeRadius g i₀ i : ℤ) * (Finsupp.weight (wD p i) b : ℤ) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hdev i)).1]) (by positivity)
    push_cast
    linarith
  rw [heq]
  exact hmono hle (Ψ.mul (Ψ.mul (hCst D _ (hD b)) (hCst _ U hU))
    (fil_prod_mem Ψ b.support
      (fun v => (C (M' ^ wD p i₀ v) * (if v.1 = i₀ then η v.2 else X v)) ^ b v)
      (fun v => (b v : ℤ) * ((α * ((v.2 : ℕ) + 1) - exchangeRadius g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
      fun v _ => fil_pow_mem Ψ (hvar v) (b v)))

end AbcNumberFields.SharpDiscriminant.Aux.Exchange

open MvPolynomial WittJetsTheory AbcNumberFields.SharpDiscriminant.Aux in
theorem AbcNumberFields.SharpDiscriminant.Aux.exchangeBoundOf : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    AbcNumberFields.SharpDiscriminant.Aux.ExchangeBoundOf p K := by
  intro p _ K _ _ hCF s H m g l c w₀ D R _ _ Φ i₀ M M' η Q hMM hM hM' hη hsh hD
  have key := AbcNumberFields.SharpDiscriminant.Aux.Exchange.hasSlopeDegreeLECost_exchange p K hCF Φ i₀ η Q hMM hM hM' hη hsh hD
  refine ⟨fun b hb => ?_, fun y hy b hb => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨Z, hZ⟩ : ∃ Z : ℤ, Z = (D : ℤ) + g * (c * (p : ℤ) ^ m) -
        ∑ i, (exchangeRadius g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
        ∑ i, (exchangeRadius g i₀ i : ℤ) * (Finsupp.weight (wD p i) b : ℤ) := ⟨_, rfl⟩
    have hα : 8 * g + Z.toNat + 1 ≥ 8 * g := by omega
    refine (MvPolynomial.mem_support_iff.mp hb) ((key _ hα b).1 ?_)
    have hZle : Z ≤ (Z.toNat : ℤ) := Int.self_le_toNat Z
    have hw : (w₀ : ℤ) + 1 ≤ (Finsupp.weight (wW p) b : ℤ) := by omega
    have hprod : ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * ((w₀ : ℤ) + 1) ≤
        ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * (Finsupp.weight (wW p) b : ℤ) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    simp only [slopeDegreeSlackCost]
    push_cast at hprod ⊢
    linarith [Nat.cast_nonneg (α := ℤ) g]
  · refine Φ.mono (Int.toNat_le.mpr ?_) (key (8 * g) le_rfl b).2
    obtain ⟨hdev, -, hw2⟩ := hb
    have hs : (1 : ℤ) ≤ s := by have := Fin.pos i₀; omega
    have hP : (0 : ℤ) ≤ (p : ℤ) ^ m := by positivity
    have hg : (0 : ℤ) ≤ g := by positivity
    have hy0 : (0 : ℤ) ≤ y := by positivity
    have hcy : (c : ℤ) ≤ y := by exact_mod_cast hy
    have hsum : ∑ i, (exchangeRadius g i₀ i : ℤ) * (Finsupp.weight (wD p i) b : ℤ) ≤
        ∑ i, (exchangeRadius g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
      have hc : ∑ _i : Fin s, (8 * g * ((y + c) * (p : ℤ) ^ m) : ℤ) = s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
        simp
      rw [← hc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hr0 : (0 : ℤ) ≤ exchangeRadius g i₀ i := by positivity
      have hr : (exchangeRadius g i₀ i : ℤ) ≤ 8 * g := by
        unfold exchangeRadius; split_ifs <;> push_cast <;> linarith
      have hd := (abs_le.mp (hdev i)).2
      have h1 := mul_le_mul_of_nonneg_left (show (Finsupp.weight (wD p i) b : ℤ) - ((l : ℤ) - c) * (p : ℤ) ^ m ≤
        (y + c) * (p : ℤ) ^ m by linarith) hr0
      have h2 := mul_le_mul_of_nonneg_right hr (show (0 : ℤ) ≤ (y + c) * (p : ℤ) ^ m by positivity)
      linarith
    have hW : (w₀ : ℤ) ≤ Finsupp.weight (wW p) b + y * (p : ℤ) ^ m := by exact_mod_cast hw2
    have e1 := mul_le_mul_of_nonneg_left (show (w₀ : ℤ) - Finsupp.weight (wW p) b ≤ y * (p : ℤ) ^ m by linarith)
      (show (0 : ℤ) ≤ 8 * g by positivity)
    have e2 : (g : ℤ) * (c * (p : ℤ) ^ m) ≤ g * (y * (p : ℤ) ^ m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcy hP) hg
    have e3 : (s : ℤ) * (8 * g * ((y + c) * (p : ℤ) ^ m)) ≤ s * (8 * g * ((y + y) * (p : ℤ) ^ m)) := by
      gcongr
    have e4 : (g : ℤ) * (y * (p : ℤ) ^ m) * 9 ≤ g * (y * (p : ℤ) ^ m) * 9 * s := by
      have : (0 : ℤ) ≤ g * (y * (p : ℤ) ^ m) * 9 := by positivity
      nlinarith
    simp only [slopeDegreeSlackCost]
    push_cast at hsum ⊢
    linarith
