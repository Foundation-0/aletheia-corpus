import Mathlib
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Siegel.AuxiliaryStatements
set_option autoImplicit false

namespace SiegelZilberPink

open Complex Matrix

variable {g : ℕ}

private lemma ex_intCast (n : ℤ) : ex (n : ℂ) = 1 := by
  unfold ex
  rw [Complex.exp_eq_one_iff]
  exact ⟨n, by ring⟩

private lemma exists_eq_one_add_of_ex_eq {M : ℕ} (hM : 0 < M) {k : ℤ}
    (h : ex (1 / (2 * M ^ 2)) = ex (k / (2 * M ^ 2))) : ∃ n : ℤ, k = 1 + 2 * M ^ 2 * n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨-n, ?_⟩
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hk : (k : ℂ) = 1 + 2 * M ^ 2 * (-n : ℤ) := by
    field_simp at hn
    push_cast
    linear_combination -hn
  exact_mod_cast hk

private lemma rootOfUnity_mem_algebraicNumbers {M : ℕ} (hM : 0 < M) : zt M ∈ F.Qb := by
  show zt M ∈ algebraicClosure ℚ ℂ
  rw [mem_algebraicClosure_iff']
  have hn : 0 < 2 * M ^ 2 := by positivity
  refine IsIntegral.of_pow hn ?_
  have h1 : zt M ^ (2 * M ^ 2) = 1 := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    unfold zt ex
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨1, by push_cast; field_simp⟩
  rw [h1]
  exact isIntegral_one

private lemma countable_algebraicNumbers : Countable F.Qb := by
  have : (F.Qb : Set ℂ) = {x : ℂ | IsAlgebraic ℚ x} := by
    ext x
    exact mem_algebraicClosure_iff
  exact Set.Countable.to_subtype (this ▸ Algebraic.countable ℚ ℂ)

private lemma mem_algebraicNumbers_of_isAlgebraic {x : ℂ} (hx : IsAlgebraic F.Qb x) : x ∈ F.Qb := by
  have hx' : x ∈ algebraicClosure (algebraicClosure ℚ ℂ) ℂ := mem_algebraicClosure_iff.2 hx
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at hx'
  obtain ⟨y, rfl⟩ := hx'
  exact y.2

end SiegelZilberPink

theorem SiegelZilberPink.WeaklySpecialDomains.T0_of : SiegelZilberPink.CMPointsCountable → SiegelZilberPink.ThetaCharacteristicShift → SiegelZilberPink.C9 → SiegelZilberPink.F.ComplexAutOfAlgIndependent → SiegelZilberPink.T0 := by
  intro hL16 hTH0 hC9 hAUT g M hM hGAL
  have key : ∀ σ : ℂ ≃+* ℂ, σ (SiegelZilberPink.zt M) = SiegelZilberPink.zt M → ∀ p ∈ SiegelZilberPink.siegel g, ∃ p' u, SiegelZilberPink.Mark σ p p' u ∧
      ∃ κ : ℂ, κ ≠ 0 ∧ ∀ c, σ (SiegelZilberPink.thetaNull₂ M p c) = κ * SiegelZilberPink.thetaNull₂ M p' c := by
    intro σ hσ p hp
    obtain ⟨p', u, hmk, k, hu, hk⟩ := hGAL σ p hp
    refine ⟨p', u, hmk, ?_⟩
    obtain ⟨n, rfl⟩ := SiegelZilberPink.exists_eq_one_add_of_ex_eq hM (hσ.symm.trans hk)
    obtain ⟨κ, hκ, hv⟩ := hmk.val
    refine ⟨κ, hκ, fun c => ?_⟩
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
    let y : SiegelZilberPink.SymplecticIndex g → ℤ := fun i => ((c i : ℕ) : ℤ)
    let m : SiegelZilberPink.SymplecticIndex g → ℤ := Sum.elim (fun j => 2 * (M : ℤ) * n * y (.inl j)) fun _ => 0
    have h1 := hv M (2 * M ^ 2) (by positivity) dvd_rfl y
    have hy : (fun i => ((y i : ℤ) : ℚ) / M) = fun i => ((c i : ℕ) : ℚ) / M := by
      funext i; simp [y]
    have hw : (fun i => ((Matrix.mulVec (u (2 * M ^ 2)) y i : ℤ) : ℚ) / M) =
        fun i => ((c i : ℕ) : ℚ) / M + m i := by
      funext i
      rw [hu]
      rcases i with j | j
      · simp only [Matrix.fromBlocks_mulVec, Sum.elim_inl, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.zero_mulVec, add_zero, Pi.smul_apply, smul_eq_mul, m, y, Function.comp_apply]
        push_cast
        field_simp
      · simp [m, y, Matrix.fromBlocks_mulVec]
    have h2 := (hTH0 g).1 p' (fun i => ((c i : ℕ) : ℚ) / M) m
    have h3 : ((∑ j : Fin g, (((((c (.inl j) : ℕ) : ℚ) / M : ℚ) : ℂ) * (m (.inr j) : ℂ) -
        ((((c (.inr j) : ℕ) : ℚ) / M : ℚ) : ℂ) * (m (.inl j) : ℂ) +
        (m (.inl j) : ℂ) * (m (.inr j) : ℂ))) / 2) =
        ((-∑ j : Fin g, n * y (.inr j) * y (.inl j) : ℤ) : ℂ) := by
      have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      simp only [m, y, Sum.elim_inl, Sum.elim_inr]
      push_cast
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
      ring
    rw [h3, SiegelZilberPink.ex_intCast, one_mul] at h2
    rw [hy, hw] at h1
    unfold SiegelZilberPink.thetaNull₂
    rw [h1, h2]
  refine ⟨fun σ hσ p hp => ?_, fun p hp c₀ c => ?_⟩
  · obtain ⟨p', u, hmk, κ, hκ, hv⟩ := key σ hσ p hp
    refine ⟨p', u, hmk, hp, hmk.tgt, κ⁻¹, inv_ne_zero hκ, ?_⟩
    funext c
    simp [hv c, hκ]
  · have hE := SiegelZilberPink.countable_algebraicNumbers
    refine SiegelZilberPink.mem_algebraicNumbers_of_isAlgebraic ((hAUT SiegelZilberPink.F.Qb hE).2.1 _ ?_)
    refine ((hL16 g).1.image fun q => SiegelZilberPink.ratio M c₀ q c).mono ?_
    rintro y ⟨σ, hσ, rfl⟩
    obtain ⟨p', u, hmk, κ, hκ, hv⟩ := key σ (hσ _ (SiegelZilberPink.rootOfUnity_mem_algebraicNumbers hM)) p hp.1
    refine ⟨p', hC9 g σ p p' u hmk hp, ?_⟩
    simp only [SiegelZilberPink.ratio, map_div₀, hv]
    rw [mul_div_mul_left _ _ hκ]
