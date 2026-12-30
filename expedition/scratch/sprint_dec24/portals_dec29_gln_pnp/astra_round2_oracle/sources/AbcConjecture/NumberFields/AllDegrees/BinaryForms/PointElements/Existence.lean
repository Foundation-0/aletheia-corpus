import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.Statement
import AbcConjecture.NumberFields.FieldSide.HouseCalculus
import AbcConjecture.NumberFields.FieldSide.PrimeClassSplitting

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.Data
open NumberField Module MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree
open AbcFoundations.WittJets.PrimeClasses (ex)

private theorem eval_rename_pair {R : Type} [CommRing R] {r : ℕ} (z : FormLetter r → R)
    (P : MvPolynomial (Fin 2) R) :
    eval z (rename ![(.inl 0 : FormLetter r), .inl 1] P) = eval ![z (.inl 0), z (.inl 1)] P := by
  have hz : z ∘ ![(.inl 0 : FormLetter r), .inl 1] = ![z (.inl 0), z (.inl 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [eval_rename, hz]

private theorem one_le_place_lead {F : Type} [Field F] [NumberField F] {n : ℕ} (x : 𝓞 F) (u : Fin n → 𝓞 F)
    (K : ℕ) (e : Fin n → ℕ) (w : InfinitePlace F) (hx : 1 ≤ w (x : F)) (hu : ∀ i, 1 ≤ w (u i : F)) :
    1 ≤ w ((x ^ K * ∏ i, u i ^ e i : 𝓞 F) : F) := by
  push_cast
  rw [map_mul, map_pow, map_prod]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx)
    (Finset.one_le_prod₀ fun i _ => by rw [map_pow]; exact one_le_pow₀ (hu i))

private theorem le_logNorm_of_places (hL : LogNormLaws) {F : Type} [Field F] [NumberField F] (x : 𝓞 F)
    (hx : x ≠ 0) (c : ℝ) (hc : ∀ w : InfinitePlace F, c ≤ Real.log (w (x : F))) : c ≤ logNorm x := by
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : ∀ w : InfinitePlace F, 0 < w (x : F) := fun w => w.pos_iff.mpr hxF
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have hlog : Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) := by
    rw [hnorm, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
    simp [Real.log_pow]
  have hsum : finrank ℚ F * c ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hc w) (Nat.cast_nonneg _)
  have key := (hL F x x hx hx).2.2.2.2
  rw [hlog] at key
  nlinarith

theorem rawDataExists : ∀ (_ : CoverFacts) (_ : LogNormLaws) (_ : PointStep) (_ : NearUnitBalanced)
    (_ : PartsBalanced) (_ : NearUnitSplit) (_ : SmallBezout), ExistsPointElementBounds := by
  intro _ hL hP hN hU hS hB F _ _ q r K G H a b hr hG hH hcoef hb hab hh
  obtain ⟨j, x, y, hj, -, -, hlead, hY, hw, hlx, hly, hnorm, hlY, hrad, hcoefs⟩ :=
    hP F q G H a b hG hH hcoef hb hab hh
  set Y := eval ![x, y] (shearForm j G) with hYdef
  obtain ⟨β, ζ, s₀, hζβ, hs₀, hls₀, hlβ, hlyo⟩ := hN F r (by omega) Y hY
  obtain ⟨u, n₀, y', hn₀, hu0, hfac, hln₀, hly', hlu, hlψ, hgain, hwu⟩ := hU F r hr Y hY
  set ψ := ∏ i, u i ^ (ex r i - 1)
  have hx0 : x ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hxF : (x : F) ≠ 0 := w.pos_iff.mp (lt_of_lt_of_le one_pos (hw w).1)
    exact fun h => hxF (by rw [h]; exact_mod_cast rfl)
  have hψ0 : ψ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu0 i)
  have hφ0 : x ^ K * ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) hψ0
  have hwφ : ∀ w : InfinitePlace F, 1 ≤ w ((x ^ K * ψ : 𝓞 F) : F) := fun w =>
    one_le_place_lead x u K _ w (hw w).1 fun i => hwu w i
  obtain ⟨ζ', ρ', hsplit, hlζ', hlρ'⟩ := hS F β ζ s₀ (x ^ K * ψ) hζβ hφ0 hwφ
  obtain ⟨s', t', M, hbez, hM0, hlM, hlt', hls'⟩ := hB F x y hx0 (fun w => (hw w).1) hnorm
  have hlogx : AbcVojtaHyperbolicity.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ logNorm x :=
    le_logNorm_of_places hL x hx0 _ fun w => (hw w).2
  have hlφ : logNorm (x ^ K * ψ) = K * logNorm x + logNorm ψ := by
    rw [(hL F (x ^ K) ψ (pow_ne_zero _ hx0) hψ0).2.2.1, (hL F x x hx0 hx0).2.2.2.1 K]
  have hlhφ : lh (x ^ K * ψ) ≤ K * lh x + lh ψ := by
    linarith [(AbcNumberFields.F.houseCalculus F (x ^ K) ψ).1, AbcNumberFields.F.logHouse_pow_le AbcNumberFields.F.houseCalculus x K]
  refine ⟨j, Sum.elim ![x, y, β, Y * ζ ^ r, ζ', ρ', y', x ^ K * ψ, s', t'] u, s₀, n₀, M, ?_⟩
  refine
    { rel := ?_
      shift := hj
      lead := hlead
      value_ne := hY
      ne := ⟨hs₀, hn₀, hM0, hx0, hφ0⟩
      coeff := hcoefs
      const := ⟨hls₀, hln₀, hlM⟩
      value := hlY
      point := ⟨hlx, hly, hlogx⟩
      unit := ⟨hlβ, hlyo⟩
      gain := ?_
      lead_size := ?_
      sizes := ⟨hlζ', (by linarith : lh ρ' ≤ lh β + 3 * coverLog F), hly', hls', hlt', hlu⟩ }
  · intro i
    fin_cases i <;>
      simp only [formRelation, eval_rename_pair, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, map_add,
        map_pow, map_prod, eval_C, eval_X, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue] <;>
      try simp only [← hYdef]
    · rw [← hζβ]; ring
    · exact sub_eq_zero.mpr hfac
    · exact sub_eq_zero.mpr hsplit
    · exact sub_self _
    · exact sub_eq_zero.mpr hbez
  · show K * logNorm x + ((1 - 2 / (r : ℝ)) * logNorm Y - formRadical q G a b - coverLog F) ≤
      logNorm (x ^ K * ψ)
    rw [hlφ]
    linarith
  · show lh (x ^ K * ψ) ≤ K * lh x + logNorm Y + r ^ 4 * coverLog F
    linarith

end AbcNumberFields.DegreeFree.Form.Data
