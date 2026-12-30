import AbcConjecture.NumberFields.RelativeDiscriminant.Symbols

noncomputable section
namespace AbcNumberFields.Relative
open MvPolynomial AbcNumberFields.TorusTowers AbcNumberFields.SharpDiscriminant.StateDescentLemmas

namespace SymbolsOf

theorem aeval_int {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} (y : Fin d → A) (q : MvPolynomial (Fin d) ℤ) :
    aeval y q = aeval y (q.map (Int.castRingHom ℚ)) := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

theorem aeval_eq_smul {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} {c : ℚ} {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = c • f) (y : Fin d → A) :
    aeval y q = c • aeval y f := by
  rw [aeval_int, h, map_smul]

theorem aeval_eq_mul {k : Type} [Field k] [CharZero k] {d n m : ℕ} {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = ((n : ℚ) ^ m) • f) (y : Fin d → k) :
    aeval y q = (n : k) ^ m * aeval y f := by
  rw [aeval_eq_smul h, Algebra.smul_def, map_pow, map_natCast]

theorem map_pderiv {d : ℕ} {c : ℚ} {f : MvPolynomial (Fin d) ℚ} {q : MvPolynomial (Fin d) ℤ}
    (h : q.map (Int.castRingHom ℚ) = c • f) (l : Fin d) :
    (pderiv l q).map (Int.castRingHom ℚ) = c • pderiv l f := by
  rw [← pderiv_map, h, Derivation.map_smul]

theorem coeff_zero_aeval {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 0 (aeval γ f) = aeval (fun l => PowerSeries.coeff 0 (γ l)) f := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  funext l
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem two_mul_factorial_le (d : ℕ) : 2 * (d + 1).factorial ≤ symbolSize d := by
  unfold symbolSize
  calc 2 * (d + 1).factorial ≤ (d + 2) * (d + 1).factorial := by gcongr; omega
    _ = (d + 2).factorial := (Nat.factorial_succ (d + 1)).symm
    _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    _ ≤ (d + 3).factorial ^ 6 := Nat.le_self_pow (by norm_num) _

end SymbolsOf

open SymbolsOf in
theorem symbolsOf : SymbolsOf := by
  intro hS hG d
  set 𝒮 := rootSymbols (X : Fin d → MvPolynomial (Fin d) ℚ) with h𝒮
  have hsz : 𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, Small 2 (symbolSize d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f := hS.2 d
  have hF : ∀ i : Fin 𝒮.length, ∃ F : MvPolynomial (Fin d) ℤ, Small 2 (symbolSize d) F ∧
      F.map (Int.castRingHom ℚ) = ((d.factorial : ℚ) ^ (d + 1).factorial ^ 2) • 𝒮.get i :=
    fun i => by simpa using (hsz.2 _ (List.get_mem _ _)).2
  choose ξ hξs hξ using hF
  refine ⟨𝒮.length, ξ, hsz.1.trans (two_mul_factorial_le d), fun i => hξs i, ?_⟩
  intro k F _ _ _ _ _ x₀ s v hd h0 h1 hv harcs
  set a := charCoeff k d x₀
  set c : k := (d.factorial : k) ^ (d + 1).factorial ^ 2
  have hc : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d))
  refine hG k F {i // aeval a (ξ i) ≠ 0} d s ((d + 1).factorial ^ 2) x₀ v (fun i => aeval a (ξ i.1))
    (Matrix.of fun b i => ∑ l, aeval a (pderiv l (ξ i.1)) * v b l) hd h0 h1 hv ?_ ?_
  · intro cc
    obtain ⟨γ, hγ0, hγ⟩ := harcs cc
    refine ⟨γ, hγ0, ?_⟩
    intro g hg hg0
    have hγX : γ = (aeval γ : MvPolynomial (Fin d) ℚ →ₐ[ℚ] PowerSeries k) ∘ X := by
      funext l; simp
    have hmem : g ∈ 𝒮.map (aeval γ) := by rw [h𝒮, ← hS.1, ← hγX]; exact hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have hpt : a = fun l => PowerSeries.coeff 0 (γ l) := funext fun l => (hγ0 l).1.symm
    have hzero : aeval a (ξ i) = 0 := by
      rw [aeval_eq_mul (hξ i), hpt, ← coeff_zero_aeval, hg0, mul_zero]
    have h := hγ i hzero
    rw [show aeval γ (ξ i) = ((d.factorial : ℚ) ^ (d + 1).factorial ^ 2) • aeval γ (𝒮.get i) by
      convert aeval_eq_smul (hξ i) γ <;> exact Subsingleton.elim _ _] at h
    exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)))
  · intro f hf hf0
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have hx : aeval a (ξ i) = c * aeval a (𝒮.get i) := aeval_eq_mul (hξ i) a
    refine ⟨⟨i, by rw [hx]; exact mul_ne_zero hc hf0⟩, hx, fun b => ?_⟩
    have hd' : ∀ l, aeval a (pderiv l (ξ i)) = c * aeval a (pderiv l (𝒮.get i)) := fun l =>
      aeval_eq_mul (map_pderiv (hξ i) l) a
    simp only [Matrix.of_apply, hx, hd', logSlope, mul_assoc, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc

end AbcNumberFields.Relative
