import PCurvature.Frobenius.Defs
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.Algebra.CharZero.Infinite

noncomputable section
namespace PCurvatureTheory.Frob.Lengths
open NumberField Filter IsUltrametricDist
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (i : K →+* ℂ_[p])

theorem norm_integer (a : 𝓞 K) : ‖i a‖ ≤ 1 :=
  (Valuation.integer.integers (NormedField.valuation (K := ℂ_[p]))).mem_of_integral
    (a.isIntegral_coe.map_of_comp_eq (Int.castRingHom _) i (RingHom.ext_int _ _))

theorem norm_prime : 0 < ‖(p : ℂ_[p])‖ ∧ ‖(p : ℂ_[p])‖ < 1 :=
  ⟨by simpa using NeZero.ne p, by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one⟩

def prime : Ideal (𝓞 K) where
  carrier := {a | ‖i a‖ < 1}
  zero_mem' := by simp
  add_mem' ha hb := by simpa using (norm_add_le_max _ _).trans_lt (max_lt ha hb)
  smul_mem' a b h := by simpa using (mul_le_of_le_one_left (norm_nonneg _) (norm_integer i a)).trans_lt h

theorem mem_prime {a : 𝓞 K} : a ∈ prime i ↔ ‖i a‖ < 1 := .rfl

theorem natCast_mem_prime : ↑p ∈ prime i := by simpa [mem_prime] using norm_prime.2

theorem prime_ne_bot : prime i ≠ ⊥ := fun h => NeZero.ne p (by simpa [h] using natCast_mem_prime i)

instance : (prime i).IsMaximal := by
  refine Ideal.IsPrime.isMaximal ⟨by simp [Ideal.eq_top_iff_one, mem_prime], fun h => ?_⟩ (prime_ne_bot i)
  simp only [mem_prime, map_mul, norm_mul] at *
  contrapose! h
  exact one_le_mul_of_one_le_of_one_le h.1 h.2

instance (m : ℕ) : Finite (𝓞 K ⧸ prime i ^ m) := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero m (prime_ne_bot i))

theorem exists_den (m : ℕ) {x : K} (h : ‖i x‖ ≤ 1) : ∃ s a : 𝓞 K, Ideal.Quotient.mk (prime i ^ m) s = 1 ∧ x * s = a := by
  obtain ⟨s, a, hs, e⟩ : ∃ s a : 𝓞 K, s ∉ prime i ∧ x * s = a := by
    obtain ⟨a, ⟨s, hs⟩, e | e⟩ := IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq ⟨prime i, inferInstance, prime_ne_bot i⟩ x
    · exact ⟨s, a, hs, e⟩
    · refine ⟨a, s, fun ha => hs ((mem_prime i).2 ?_), e⟩
      rw [show (s : K) = x * a from e.symm, map_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt ha
  obtain ⟨t, b, hb, e'⟩ := Ideal.IsMaximal.exists_inv_pow (prime i) hs m
  exact ⟨t * s, t * a, by rw [eq_sub_of_add_eq e']; simpa [Ideal.Quotient.eq_zero_iff_mem], by simp only [map_mul]; linear_combination (t : K) * e⟩

def ints : Subring ℂ_[p] := (i.comp (algebraMap (𝓞 K) K)).range.topologicalClosure

def toInts : 𝓞 K →+* ints i := (i.comp (algebraMap (𝓞 K) K)).codRestrict _ fun a => subset_closure ⟨a, rfl⟩

@[simp] theorem coe_toInts (a : 𝓞 K) : (toInts i a : ℂ_[p]) = i a := rfl

theorem norm_integers_le_one₃ (x : ints i) : ‖x.1‖ ≤ 1 :=
  closure_minimal (Set.range_subset_iff.2 (norm_integer i)) (isClosed_le continuous_norm continuous_const) x.2

theorem exists_near (x : ints i) {ε : ℝ} (h : 0 < ε) : ∃ a : 𝓞 K, ‖x - i a‖ < ε := by
  obtain ⟨_, ⟨a, rfl⟩, l⟩ := Metric.mem_closure_iff.1 x.2 ε h
  exact ⟨a, by rwa [← dist_eq_norm]⟩

theorem mem_completedIntegers {x : K} (h : ‖i x‖ ≤ 1) : i x ∈ ints i := by
  obtain ⟨s, a, hs, e⟩ := exists_den i 1 h
  have l : ‖1 - i s‖ < 1 := by simpa [mem_prime] using Ideal.Quotient.eq.1 hs.symm
  have s0 : i s ≠ 0 := fun h => by simp [h] at l
  have := ((hasSum_geometric_of_norm_lt_one l).mul_left (i a)).tendsto_sum_nat
  rw [show i a * (1 - (1 - i s))⁻¹ = i x by rw [← e, sub_sub_cancel, map_mul, mul_inv_cancel_right₀ s0]] at this
  exact mem_closure_of_tendsto this (.of_forall fun n => ⟨∑ k ∈ .range n, a * (1 - s) ^ k, by simp⟩)

def ofPadic : ℤ_[p] →+* ints i := (algebraMap ℤ_[p] ℂ_[p]).codRestrict _ fun x =>
  PadicInt.denseRange_intCast.induction_on (p := fun x => algebraMap ℤ_[p] ℂ_[p] x ∈ ints i) x
    (isClosed_closure.preimage ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val)) (by simp)

theorem mem_pow {m : ℕ} {a : 𝓞 K} (h : ‖i a‖ ≤ ‖(p : ℂ_[p])‖ ^ m) : Ideal.Quotient.mk (prime i ^ m) a = 0 := by
  obtain ⟨s, b, hs, e⟩ := exists_den i m (x := a / p ^ m) (by simpa using div_le_one_of_le₀ h (by positivity))
  have p0 : (p : K) ≠ 0 := NeZero.ne _
  have : a * s = p ^ m * b := by ext; field_simp at e; simpa using e
  rw [← mul_one (Ideal.Quotient.mk _ a), ← hs, ← map_mul, this, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (natCast_mem_prime i) m)

theorem exists_red (m : ℕ) : ∃ ρ : ints i →+* 𝓞 K ⧸ prime i ^ m,
    ∀ (x : ints i) (a : 𝓞 K), ‖x - i a‖ ≤ ‖(p : ℂ_[p])‖ ^ m → ρ x = Ideal.Quotient.mk _ a := by
  choose r hr using fun x => (exists_near i x (pow_pos (norm_prime (p := p)).1 m)).imp fun _ => le_of_lt
  have add {x y z : ℂ_[p]} {ε} (hx : ‖x‖ ≤ ε) (hy : ‖y‖ ≤ ε) (e : z = x + y) : ‖z‖ ≤ ε := e ▸ (norm_add_le_max _ _).trans (max_le hx hy)
  have mul (x : ints i) {y : ℂ_[p]} {ε} (hy : ‖y‖ ≤ ε) : ‖x * y‖ ≤ ε := by grw [norm_mul, norm_integers_le_one₃, one_mul, hy]
  have spec (x : ints i) (a : 𝓞 K) (h : ‖x - i a‖ ≤ ‖(p : ℂ_[p])‖ ^ m) : Ideal.Quotient.mk (prime i ^ m) (r x) = Ideal.Quotient.mk _ a := by
    rw [← sub_eq_zero, ← map_sub]
    exact mem_pow i (add ((norm_sub_rev _ _).trans_le (hr x)) h (by simp))
  exact ⟨⟨⟨⟨fun x => Ideal.Quotient.mk _ (r x), spec 1 1 (by simp)⟩,
    fun x y => spec (x * y) (r x * r y) (add (mul x (hr y)) (mul (toInts i (r y)) (hr x)) (by simp; ring))⟩, spec 0 0 (by simp),
    fun x y => spec (x + y) (r x + r y) (add (hr x) (hr y) (by simp; ring))⟩, spec⟩

def red (m : ℕ) : ints i →+* 𝓞 K ⧸ prime i ^ m := (exists_red i m).choose

theorem red_eq {m : ℕ} {x : ints i} {a : 𝓞 K} (h : ‖x - i a‖ ≤ ‖(p : ℂ_[p])‖ ^ m) : red i m x = Ideal.Quotient.mk _ a := (exists_red i m).choose_spec x a h

@[simp] theorem red_toInts (m : ℕ) (a : 𝓞 K) : red i m (toInts i a) = Ideal.Quotient.mk _ a := red_eq i (by simp)

theorem red_congr {m : ℕ} {x y : ints i} (h : ‖x.1 - y‖ ≤ ‖(p : ℂ_[p])‖ ^ m) : red i m x = red i m y := by
  simpa [sub_eq_zero] using red_eq i (m := m) (x := x - y) (a := 0) (by simpa)

theorem card_quotient_le {d : ints i} (h : d ≠ 0) : ∃ C, ∀ m, Nat.card (_ ⧸ Ideal.span {red i m d}) ≤ C := by
  have d0 : 0 < ‖d.1‖ := by simpa
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one d0 (norm_prime (p := p)).2
  refine ⟨Nat.card (𝓞 K ⧸ Ideal.span {(p : 𝓞 K) ^ k}), fun m => ?_⟩
  obtain ⟨a, ha⟩ := exists_near i d (lt_min d0 (pow_pos (norm_prime (p := p)).1 m))
  rw [lt_min_iff] at ha
  have l : ‖d.1‖ ≤ ‖i a‖ := by simpa [ha.1.not_ge] using norm_add_le_max (d - i a) (i a)
  have a0 : i a ≠ 0 := norm_pos_iff.1 (d0.trans_le l)
  have : toInts i a ∣ toInts i (p ^ k) := ⟨⟨_, mem_completedIntegers i (x := p ^ k / a) (by simpa using div_le_one_of_le₀ (hk.le.trans l) (norm_nonneg _))⟩,
    Subtype.ext (by simp [mul_div_cancel₀ _ a0])⟩
  replace := map_dvd (red i m) this
  rw [red_toInts, red_toInts, ← red_eq i ha.2.le] at this
  have _ := Ideal.finiteQuotientOfFreeOfNeBot (Ideal.span {(p : 𝓞 K) ^ k}) (by simp [NeZero.ne p])
  exact Nat.card_le_card_of_surjective _ (Ideal.quotientMap_surjective (f := Ideal.Quotient.mk _)
    (H := (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_comap.2 (Ideal.mem_span_singleton.2 this))) Ideal.Quotient.mk_surjective)

theorem exists_card : ∃ ν > (0 : ℝ), ∀ m : ℕ, Real.log (Nat.card (𝓞 K ⧸ prime i ^ m)) = m * ν := by
  have h0 := mt Ideal.absNorm_eq_zero_iff.1 (prime_ne_bot i)
  have h1 := mt (Ideal.absNorm_eq_one_iff (I := prime i)).1 Ideal.IsPrime.ne_top'
  refine ⟨.log (prime i).absNorm, Real.log_pos (mod_cast (by omega)), fun m => ?_⟩
  rw [← Real.log_pow, ← Nat.cast_pow, ← map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply]

end PCurvatureTheory.Frob.Lengths
