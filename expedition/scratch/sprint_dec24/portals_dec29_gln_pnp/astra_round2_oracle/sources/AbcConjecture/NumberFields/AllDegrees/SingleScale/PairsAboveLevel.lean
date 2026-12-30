import AbcConjecture.NumberFields.AllDegrees.SingleScale.Implications
import AbcConjecture.NumberFields.AllDegrees.SingleScale.UnitArithmetic

open NumberField Module
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer

private theorem sum_padicValInt_mul_log_two_le (s : Finset Nat.Primes) {D : ℤ} (hD : D ≠ 0) :
    ((∑ P ∈ s, padicValInt P D : ℕ) : ℝ) * Real.log 2 ≤ Real.log |(D : ℝ)| := by
  have hdvd : (∏ P ∈ s, ((P : ℕ) : ℤ) ^ padicValInt P D) ∣ D := by
    refine Finset.prod_dvd_of_coprime (fun P _ Q _ hPQ => ?_) fun P _ => ?_
    · refine IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.2 ?_)
      rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_primes P.2 Q.2).2 fun h => hPQ (Subtype.ext h)
    · have := Fact.mk P.2
      exact padicValInt_dvd D
  have hle : (2 : ℤ) ^ (∑ P ∈ s, padicValInt P D) ≤ |D| := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun P _ => ?_).trans
      (Int.le_of_dvd (abs_pos.2 hD) ((dvd_abs _ _).2 hdvd))
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast P.2.two_le) _
  have hle' : (2 : ℝ) ^ (∑ P ∈ s, padicValInt P D) ≤ |(D : ℝ)| := by exact_mod_cast hle
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) hle'

theorem windowExistsOf : WindowExistsOf := by
  intro pairCount A n S₀ ξ laws hκ cont
  obtain ⟨-, hcount, -⟩ := pairCount A.F
  choose s hs using hcount
  have mem : ∀ P ∈ S₀.W.sigma s, P.1 ∈ S₀.W := fun P hP => (Finset.mem_sigma.1 hP).1
  refine ⟨
    { c₀ := 2000
      laws := laws
      W := S₀.W.sigma s
      pmin := S₀.pmin
      lP := S₀.lP
      hP := fun P hP => S₀.hP P.1 (mem P hP)
      lam := S₀.lam
      κ := S₀.κ'
      κ_nonneg := hκ
      ζ := S₀.ζ'
      ξ := ξ
      cont := fun P hP => cont P.1 (mem P hP)
      Rm := S₀.Rm
      Dm := S₀.Dm
      η := S₀.η
      one_le := S₀.one_le
      η_pos := S₀.η_pos },
    { mem := mem
      card := ?_
      eq := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      zeta := rfl }⟩
  have hD := discr_ne_zero A.F
  have hsum : S₀.W.card * finrank ℚ A.F ≤
      (S₀.W.sigma s).card + 2 * ∑ P ∈ S₀.W, padicValInt P (discr A.F) :=
    calc S₀.W.card * finrank ℚ A.F = ∑ _P ∈ S₀.W, finrank ℚ A.F := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ P ∈ S₀.W, ((s P).card + 2 * padicValInt P (discr A.F)) :=
          Finset.sum_le_sum fun P _ => hs P
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_sigma]
  have hsum' : (S₀.W.card : ℝ) * finrank ℚ A.F ≤
      (S₀.W.sigma s).card + 2 * ((∑ P ∈ S₀.W, padicValInt P (discr A.F) : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have hv := sum_padicValInt_mul_log_two_le S₀.W hD
  have hL : 0 ≤ Real.log |(discr A.F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs hD)
  have hl2 := Real.log_two_gt_d9
  have hd : (0 : ℝ) < finrank ℚ A.F := Nat.cast_pos.2 finrank_pos
  have hv0 : (0 : ℝ) ≤ ((∑ P ∈ S₀.W, padicValInt P (discr A.F) : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [Window.card, Host.dim, logRootDisc]
  rw [mul_div_assoc', sub_le_iff_le_add, ← add_div, le_div_iff₀ hd]
  nlinarith

end AbcNumberFields.DegreeFree.Layer
