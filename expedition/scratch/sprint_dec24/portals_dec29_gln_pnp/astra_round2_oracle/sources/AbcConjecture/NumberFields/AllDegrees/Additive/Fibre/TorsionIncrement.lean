import AbcConjecture.NumberFields.RootDiscriminantBound.TwistedFibreInequality

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality

namespace TorsionGainOf

theorem coprimeAt_pow {R : Type} [CommRing R] {ℓ : ℕ} (hℓ : ℓ.Prime) {a b : R} (h : CoprimeAt ℓ a b) (n : ℕ) :
    CoprimeAt ℓ (a ^ n) (b ^ n) := by
  obtain ⟨x, y, m, hm, hxy⟩ := h
  have mem : (m : R) ^ (2 * n) ∈ Ideal.span ({a ^ n, b ^ n} : Set R) := by
    rw [← hxy]
    refine Ideal.add_pow_mem_of_pow_mem_of_le _ (m := n) (n := n) ?_ ?_ (by omega)
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 mem
  exact ⟨c, d, m ^ (2 * n), fun h => hm (hℓ.dvd_of_dvd_pow h), by rw [hcd, Nat.cast_pow]⟩

theorem sub_mem_span {R : Type} [CommRing R] {s Q : R} (h : IsCoprime s Q) (M M' : ℤ) :
    ((M - M' : ℤ) : R) ∈ Ideal.span ({s - M * Q, s - M' * Q} : Set R) := by
  obtain ⟨x, y, hxy⟩ := h
  refine Ideal.mem_span_pair.2 ⟨(M - M') * x - (y + x * M), y + x * M, ?_⟩
  push_cast
  linear_combination ((M : R) - M') * hxy

theorem exists_bound {κ ι : Type} [Fintype κ] [Fintype ι] (f : κ → ι → ℝ) : ∃ c, 0 ≤ c ∧ ∀ p i, f p i ≤ c :=
  ⟨∑ p, ∑ i, |f p i|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun p i =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |f p i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun p => ∑ i, |f p i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)))⟩

theorem tauOver_ne_top {A : Host} (hVol : VolumeLaw A.dg) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.O) (S : A.M.Sub ι) (hS : A.B.Word S) (ℓ : Nat.Primes) : A.B.tauOver ℓ t S ≠ ∞ := by
  obtain ⟨c, hc, hle⟩ := exists_bound fun p i => lh (t p i)
  exact (hVol t S c ∅ hS hc hle).1 ℓ

theorem op_le_towerLattice (A : Host) (ℓ : Nat.Primes) (a : A.O) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.pl ℓ).T.o ≤ towerLattice A ℓ a Z r :=
  le_sup_right

theorem sum_le_rel (hApproximatingTowers : TowerIndex) (hCop : CoprimeIndex) (hVal : ValuesInTower) {A : Host} {k R H : ℕ}
    {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.Curve k R H N z) (ℓ : Nat.Primes) (s : A.O) (Q e : ℕ)
    (a : Fin k → A.O) (U : A.M.Sub Unit) (ha : ∀ v, a v ≠ 0 ∧ DvdAt ℓ (a v) (s - N v * Q))
    (hco : Pairwise fun v w => CoprimeAt ℓ (a v) (a w)) :
    ∑ v, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ (a v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FiniteLengthSystem.lg U - FiniteLengthSystem.lg ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.pl ℓ).T.rel (A.B.bar ℓ U) (A.B.op ℓ (HarderNarasimhan.evRow (s, (Q : A.O)) e) (A.B.bar ℓ (C.E.Gam e))) := by
  refine (Finset.sum_le_sum fun v _ => hApproximatingTowers A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R) U (ha v).1
    fun i i' h => (z v).anti (by have : (i : ℝ) ≤ i' := Nat.cast_le.2 h; linarith)).trans ?_
  exact hCop A ℓ k (fun v => a v ^ (2 * R)) (fun v => towerLattice A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R))
    _ U (fun v w hvw => coprimeAt_pow ℓ.2 (hco hvw) (2 * R))
    fun v => ⟨op_le_towerLattice _ _ _ _ _, hVal A C ℓ s (a v) Q e v (ha v).2⟩

end TorsionGainOf

open TorsionGainOf in
theorem torsionGainOf : TorsionGainOf := by
  intro hApproximatingTowers hCop hVal hShare hComon hShape A k R H N z C s Q hSharp hne hQ hsQ
  obtain ⟨-, hVol⟩ := hSharp
  set u : Fin k → A.O := fun v => s - (N v : A.O) * (Q : A.O)
  have hu0 : ∀ v, u v ≠ 0 := fun v => sub_ne_zero.2 (hne v)
  have hX : 0 ≤ Real.log (2 * H) := by
    rcases Nat.eq_zero_or_pos H with h | h
    · simp [h]
    · exact Real.log_nonneg (by have : (1 : ℝ) ≤ H := Nat.one_le_cast.2 h; linarith)
  have pair : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      (D : A.O) ∈ Ideal.span {u v, u w} := by
    intro v w hvw
    have hD : N v - N w ≠ 0 := sub_ne_zero.2 (C.inj.ne hvw)
    refine ⟨N v - N w, hD, ?_, sub_mem_span hsQ _ _⟩
    have hD' : ((N v - N w : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
    refine Real.log_le_log (abs_pos.2 hD') ?_
    have h₁ := C.le v
    have h₂ := C.le w
    have : |N v - N w| ≤ 2 * (H : ℤ) := (abs_sub _ _).trans (by linarith)
    rw [← Int.cast_abs]
    exact_mod_cast this
  obtain ⟨𝔓, a, hdiv, ha, hco, hx⟩ := hShare A.F k u (Real.log (2 * H)) hu0 hX pair
  refine ⟨𝔓, fun v => ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F),
    hdiv, hx, ?_⟩
  obtain ⟨-, hint, -, hsteps, -⟩ := hShape A C s Q hne hQ
  set y := fibAt C s Q with hy
  have hz : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) R := fun v => by
    have := C.E.int v
    rwa [C.lab v, C.range v] at this
  have hlog : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  obtain ⟨-, hint, -, hsteps, -⟩ := hShape A C s Q hne hQ
  have hz : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) R := fun v => by
    have := C.E.int v
    rwa [C.lab v, C.range v] at this
  have hlog : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  have key : ∀ j ∈ Finset.range (2 * (k * R)), ∀ ℓ ∈ 𝔓,
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FiniteLengthSystem.lg ((fibAt C s Q).step ((k * R : ℕ) - (j : ℝ))) - FiniteLengthSystem.lg ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.B.tauOver ℓ (HarderNarasimhan.evRow (s, (Q : A.O)) (j + 1)) (C.E.Gam (j + 1))).toReal := by
    intro j _ ℓ _
    have hfin := tauOver_ne_top hVol (HarderNarasimhan.evRow (s, (Q : A.O)) (j + 1)) (C.E.Gam (j + 1))
      (C.E.word_hFam (fun v => (C.E.fin v).2) (j + 1) (j + 1)).2 ℓ
    have hle := sum_le_rel hApproximatingTowers hCop hVal C ℓ s Q (j + 1) (a ℓ) ((fibAt C s Q).step ((k * R : ℕ) - (j : ℝ)))
      (ha ℓ) (hco ℓ)
    rw [← (hsteps j).2] at hle
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim))
        (Finset.sum_nonneg fun _ _ => le_max_right _ _)]
    rw [← (hsteps j).2]
    exact hle
  have comon : ∀ v, ((k * R : ℝ) + (fibAt C s Q).mean) * (R - (z v).mean) - nrm (fibAt C s Q).ctr * nrm (z v).ctr ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ i ∈ Finset.range (2 * R),
        max (FiniteLengthSystem.lg ((fibAt C s Q).step ((k * R : ℕ) - (j : ℝ))) - FiniteLengthSystem.lg ((z v).step ((R : ℝ) - i))) 0 := fun v => by
    have := hComon A (fibAt C s Q) (z v) (k * R) R hint (hz v)
    push_cast at this ⊢
    exact this
  have hx0 : ∀ v, 0 ≤ ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F : ℝ) :=
    fun v => Finset.sum_nonneg fun ℓ _ => mul_nonneg (hlog ℓ) (by positivity)
  have last : ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓, Real.log ℓ *
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FiniteLengthSystem.lg ((fibAt C s Q).step ((k * R : ℕ) - (j : ℝ))) - FiniteLengthSystem.lg ((z v).step ((R : ℝ) - i))) 0) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.tauOver ℓ (HarderNarasimhan.evRow (s, (Q : A.O)) (j + 1)) (C.E.Gam (j + 1))).toReal :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left (key j hj ℓ hℓ) (hlog ℓ)
  beta_reduce
  refine le_trans (Finset.sum_le_sum (ι := Fin k) (N := ℝ) fun v _ => mul_le_mul_of_nonneg_left (comon v) (hx0 v))
    (le_of_eq_of_le ?_ last)
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [Host.dim]
  ring

end AbcNumberFields.DegreeFree.Layer.Bounded
