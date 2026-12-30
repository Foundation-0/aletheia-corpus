module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Chevalley.SmallSolutionStatements
public import AbcConjecture.NumberFields.Vojta.StrongLangVojta.PolynomialValueHeight
public import AbcConjecture.NumberFields.Vojta.StrongLangVojta.LogCoordinateHeightSum
public import AbcConjecture.NumberFields.Vojta.StrongLangVojta.RootHeight

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal.Chevalley
open MvPolynomial AbcVojtaHyperbolicity AbcNumberFields.V.EffectiveHeightInequalities Height

namespace RootOfValuesHeight

variable {γ : Type}

def liftExponent (D : ℕ) (s : γ →₀ ℕ) : Option γ →₀ ℕ :=
  Finsupp.single none (D - s.degree) + Finsupp.mapDomain some s

theorem liftExponent_injective (D : ℕ) : Function.Injective (liftExponent (γ := γ) D) := by
  intro s t hst
  ext i
  have h := congrArg (fun u : Option γ →₀ ℕ => u (some i)) hst
  have hs := Finsupp.mapDomain_apply_of_injective (Option.some_injective γ) s i
  have ht := Finsupp.mapDomain_apply_of_injective (Option.some_injective γ) t i
  simp only [liftExponent, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ite_false, zero_add] at h
  rw [hs, ht] at h
  exact h

theorem homogenizeOption_eq_sum (D : ℕ) (b : MvPolynomial γ ℤ) :
    AbcNumberFields.V.Bounded.homogenizeOption D b = ∑ s ∈ b.support, monomial (liftExponent D s) (b.coeff s) := by
  unfold AbcNumberFields.V.Bounded.homogenizeOption
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rename_monomial, monomial_mul_monomial, mul_one]
  rfl

theorem sum_abs_coeff_sum_monomial_le {σ τ : Type} (S : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → (τ →₀ ℕ))
    (hg : Function.Injective g) (a : (σ →₀ ℕ) → ℤ) :
    ∑ t ∈ (∑ s ∈ S, monomial (g s) (a s)).support, |((∑ s ∈ S, monomial (g s) (a s)).coeff t : ℝ)| ≤
      ∑ s ∈ S, |(a s : ℝ)| := by
  classical
  set q := ∑ s ∈ S, monomial (g s) (a s)
  have hcoeff : ∀ s ∈ S, q.coeff (g s) = a s := by
    intro s hs
    simp only [q, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single s (fun s' _ hs' => ite_eq_right_iff.mpr fun h => absurd (hg h) hs') (fun h => absurd hs h)]
    simp
  have hsub : q.support ⊆ S.image g := by
    intro t ht
    rw [MvPolynomial.mem_support_iff] at ht
    simp only [q, coeff_sum, coeff_monomial] at ht
    obtain ⟨s, hs, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    rw [Finset.mem_image]
    exact ⟨s, hs, by by_contra h; exact hne (ite_eq_right_iff.mpr fun h' => absurd h' h)⟩
  calc ∑ t ∈ q.support, |(q.coeff t : ℝ)| ≤ ∑ t ∈ S.image g, |(q.coeff t : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    _ = ∑ s ∈ S, |(q.coeff (g s) : ℝ)| := Finset.sum_image fun s _ s' _ h => hg h
    _ = ∑ s ∈ S, |(a s : ℝ)| := Finset.sum_congr rfl fun s hs => by rw [hcoeff s hs]

theorem sum_abs_coeff_homogenizeOption_le {B : ℕ} {b : MvPolynomial γ ℤ} (hb : Bounded B b) :
    ∑ s ∈ (AbcNumberFields.V.Bounded.homogenizeOption B b).support,
      |((AbcNumberFields.V.Bounded.homogenizeOption B b).coeff s : ℝ)| ≤ 2 ^ B := by
  rw [homogenizeOption_eq_sum]
  refine (sum_abs_coeff_sum_monomial_le _ _ (liftExponent_injective B) _).trans ?_
  calc ∑ s ∈ b.support, |(b.coeff s : ℝ)| = ((∑ s ∈ b.support, (b.coeff s).natAbs : ℕ) : ℝ) := by
        push_cast
        simp [Nat.cast_natAbs, Int.cast_abs]
    _ ≤ 2 ^ B := by exact_mod_cast hb.2

end RootOfValuesHeight

open RootOfValuesHeight in
theorem rootOfValuesHeight : RootOfValuesHeight := by
  classical
  intro γ F _ _ _ B P c α hP hp hα
  set p := P.map (aeval c).toRingHom with hpdef
  set d : ℕ := Module.finrank ℚ F
  have hd : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  set h : Fin (p.natDegree + 1) → MvPolynomial (Option γ) ℤ :=
    fun e => AbcNumberFields.V.Bounded.homogenizeOption B (P.coeff e)
  have hhom : ∀ e, (map (Int.castRingHom F) (h e)).IsHomogeneous B := fun e =>
    (AbcNumberFields.V.Bounded.isHomogeneous_homogenizeOption fun s hs => (le_totalDegree hs).trans (hP e).1).map _
  set x : Option γ → F := fun o => o.elim 1 c
  have key := logHeight_eval_le hhom x
  have hval : (fun e => eval x (map (Int.castRingHom F) (h e))) =
      fun e : Fin (p.natDegree + 1) => p.coeff e := by
    funext e
    rw [eval_map, AbcNumberFields.V.Bounded.eval₂_homogenizeOption]
    change _ = (P.map (aeval c).toRingHom).coeff e
    rw [Polynomial.coeff_map]
    simp [aeval_def]
  rw [hval] at key
  have hB := AbcNumberFields.V.Bounded.max_mulHeightBound_map_le (F := F) h (A := 2 ^ B)
    (one_le_pow₀ one_le_two) fun e => sum_abs_coeff_homogenizeOption_le (hP e)
  have hlog : Real.log (max (mulHeightBound fun e => map (Int.castRingHom F) (h e)) 1) ≤
      B * d * Real.log 2 := by
    calc _ ≤ Real.log (((2 : ℝ) ^ B) ^ d) := Real.log_le_log (by positivity) (by exact_mod_cast hB)
      _ = B * d * Real.log 2 := by rw [Real.log_pow, Real.log_pow]; ring
  have hx : logHeight x ≤ ∑ j, logHeight₁ (c j) := by
    calc logHeight x = logHeight (x ∘ (Fintype.equivFin (Option γ)).symm) :=
          (logHeight_comp_equiv _ x).symm
      _ ≤ ∑ i, logHeight₁ ((x ∘ (Fintype.equivFin (Option γ)).symm) i) :=
          AbcNumberFields.V.Bounded.logHeight_le_sum_logHeight₁ _
      _ = ∑ o, logHeight₁ (x o) := Equiv.sum_comp _ fun o => logHeight₁ (x o)
      _ = ∑ j, logHeight₁ (c j) := by simp [Fintype.sum_option, x]
  have hroot := AbcNumberFields.V.Bounded.rootHeightLe F p α hp hα
  set S := ∑ j, logHeight₁ (c j)
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have hl2' : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hBx : (B : ℝ) * logHeight x ≤ B * S := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg B)
  have hdl : ((B : ℝ) + 1) * d * Real.log 2 ≤ (B + 1) * d :=
    mul_le_of_le_one_right (by positivity) hl2.le
  have hlα : logHeight₁ α ≤ ((B : ℝ) + 1) * (d + S) := by nlinarith
  have hsum : ∑ j, ht (c j) = S / d := by simp only [ht, S, Finset.sum_div]; rfl
  rw [hsum, ht]
  have heq : ((B : ℝ) + 1) * (1 + S / d) = (B + 1) * (d + S) / d := by field_simp
  rw [heq]
  exact div_le_div_of_nonneg_right hlα hd.le

end AbcNumberFields.Extra.Towers.Normal.Chevalley
