import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.Filter.AtTopBot.Basic
namespace PCurvatureTheory.Katz
open Filter IsLocalRing
variable {K : Type*} [Field K] {x : K} {v : ValuationSubring K}

noncomputable abbrev char (v : ValuationSubring K) : ℕ := ringChar (ResidueField v)

noncomputable def large (K : Type*) [Field K] : Filter (ValuationSubring K) := comap char atTop

theorem residue_eq_zero (a : v) : residue v a = 0 ↔ v.valuation a < 1 := by
  rw [residue_eq_zero_iff, v.valuation_lt_one_iff]

theorem natCast_lt_one {n : ℕ} : v.valuation n < 1 ↔ char v ∣ n := by
  rw [← ringChar.spec, ← map_natCast (residue v), residue_eq_zero]; simp

theorem natCast_eq_one {n : ℕ} (h : ¬ char v ∣ n) : v.valuation n = 1 :=
  le_antisymm ((v.valuation_le_one_iff _).2 (natCast_mem v n)) (not_lt.1 (mt natCast_lt_one.1 h))

theorem eventually_natCast {n : ℕ} (h : 0 < n) : ∀ᶠ v in large K, v.valuation n = 1 :=
  (tendsto_comap.eventually (eventually_gt_atTop n)).mono fun _ hv => natCast_eq_one (Nat.not_dvd_of_pos_of_lt h hv)

theorem mem_of_isIntegral (h : IsIntegral ℤ x) (v : ValuationSubring K) : x ∈ v := by
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := v) (K := K)).1 h.tower_top
  exact y.2

theorem eventually_mem (h : IsAlgebraic ℤ x) : ∀ᶠ v in large K, x ∈ v := by
  obtain ⟨n, hn, h⟩ := h.exists_integral_multiple
  filter_upwards [eventually_natCast (K := K) (Int.natAbs_pos.2 hn)] with v hv
  have h1 : v.valuation n = 1 := by
    rcases Int.natAbs_eq n with e | e <;> rw [e] <;> simp only [Int.cast_neg, Int.cast_natCast, Valuation.map_neg, hv]
  have := mem_of_isIntegral h v
  rwa [← v.valuation_le_one_iff, zsmul_eq_mul, map_mul, h1, one_mul, v.valuation_le_one_iff] at this

theorem eventually_eq_one (h : IsAlgebraic ℤ x) (h0 : x ≠ 0) : ∀ᶠ v in large K, v.valuation x = 1 := by
  filter_upwards [eventually_mem h, eventually_mem h.inv] with v h1 h2
  rw [← v.valuation_le_one_iff] at h1 h2
  exact le_antisymm h1 ((v.valuation.one_le_val_iff h0).2 h2)

theorem eq_zero_of_frequently (h : IsAlgebraic ℤ x) (hv : ∃ᶠ v in large K, v.valuation x < 1) : x = 0 := by
  by_contra h0
  obtain ⟨v, h1, h2⟩ := (hv.and_eventually (eventually_eq_one h h0)).exists
  exact h1.ne h2

theorem eventually_prime : ∀ᶠ v in large K, (char v).Prime :=
  (tendsto_comap.eventually (eventually_gt_atTop 0)).mono fun v hv => CharP.char_prime_of_ne_zero (ResidueField v) hv.ne'

variable [CharZero K]

theorem exists_char {p : ℕ} (hp : p.Prime) : ∃ v : ValuationSubring K, char v = p := by
  have : Ideal.span {(p : (⊥ : Subring K))} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top, isUnit_iff_exists_inv]
    rintro ⟨⟨b, hb⟩, h⟩
    obtain ⟨n, rfl⟩ := Subring.mem_bot.1 hb
    have h : (p : K) * n = 1 := by simpa using congrArg Subtype.val h
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.1 ⟨n, by exact_mod_cast h.symm⟩)
  obtain ⟨v, -, h⟩ := Ideal.image_subset_nonunits_valuationSubring _ this
  have h : v.valuation p < 1 := v.mem_nonunits_iff.1 (h ⟨p, Ideal.mem_span_singleton_self _, by simp⟩)
  exact ⟨v, (hp.eq_one_or_self_of_dvd _ (natCast_lt_one.1 h)).resolve_left CharP.ringChar_ne_one⟩

instance : (large K).NeBot := comap_neBot fun _ ht => by
  obtain ⟨n, hn⟩ := mem_atTop_sets.1 ht
  obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes n
  obtain ⟨v, rfl⟩ := exists_char (K := K) hp
  exact ⟨v, hn _ h⟩

end PCurvatureTheory.Katz
