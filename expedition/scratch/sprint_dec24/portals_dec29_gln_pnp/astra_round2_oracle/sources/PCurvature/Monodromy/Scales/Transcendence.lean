import PCurvature.Hull.Use.Field
import Mathlib.RingTheory.Valuation.LocalSubring

noncomputable section
namespace PCurvatureTheory.Monodromy.Scales
open Hull Filter Real Polynomial Height
variable {F : Type} [Field F] [NumberField F] (ι : F →+* ℂ) {z : ℂ}

section
variable {𝒰 : Ultrafilter ℕ} [top : Fact ((𝒰 : Filter ℕ) ≤ atTop)]

theorem mem_tame {x : CN 𝒰} (h : IsIntegral (FN ι 𝒰) x) : x ∈ CN.tame 𝒰 := by
  obtain ⟨P, monic, h⟩ := h
  let j : FN ι 𝒰 →+* CN.tame 𝒰 := (FN ι 𝒰).subtype.codRestrict _ FN.mem_tame
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral (CN.tame 𝒰) x from ⟨P.map j, monic.map j, by rwa [eval₂_map]⟩)
  exact y.2

theorem exists_value (z : ℂ) (s : Finset ℕ) {a : ℕ → ℕ → F} (ha : ∀ i, Hull.Small 𝒰 (a i)) : ∃ e : moderate 𝒰,
    (∀ N, e.1 N = ∑ i ∈ s, ι (a i N) * z ^ i) ∧ CN.mk e = ∑ i ∈ s, FN.mk ι ⟨a i, ha i⟩ • algebraMap ℂ (CN 𝒰) z ^ i :=
  ⟨∑ i ∈ s, toModerate ι ⟨a i, ha i⟩ * algebraMap ℂ _ z ^ i, fun N => by push_cast [Finset.sum_apply]; rfl,
    by simp only [map_sum, map_mul, map_pow]; rfl⟩

theorem transcendental_of_value (s : Finset ℕ) {a : ℕ → ℕ → F} (ha : ∀ i, Hull.Small 𝒰 (a i))
    (h : ∀ᶠ N : ℕ in 𝒰, ‖∑ i ∈ s, ι (a i N) * z ^ i‖ ∈ Set.Ioc (exp (-2 * N)) (exp (-1 * N))) :
    Transcendental (FN ι 𝒰) (algebraMap ℂ (CN 𝒰) z) := fun alg => by
  obtain ⟨e, he, mk⟩ := exists_value ι z s ha
  simp only [← he] at h
  have ne : CN.mk e ≠ 0 := fun zero => (h.and (CN.mk_eq_zero.1 zero (-2))).exists.elim fun N h => h.1.1.not_ge h.2
  have int : IsIntegral (FN ι 𝒰) (CN.mk e) := mk ▸ .sum _ fun i _ => (alg.isIntegral.pow i).smul _
  obtain ⟨f, hf⟩ := CN.mk_surjective (CN.mk e)⁻¹
  have tame := CN.mk_mem_tame.1 (hf ▸ mem_tame ι int.inv) (1 / 2) one_half_pos
  have := (CN.mk_eq.1 (show CN.mk 1 = CN.mk (e * f) by simp [hf, ne]) _).add (Below.mul (h.mono fun _ h => h.2) tame) (D := -1 / 4) (by norm_num)
  obtain ⟨N, h, hN⟩ := (Eventually.and this (top.1 (eventually_gt_atTop 0))).exists
  have : (0 : ℝ) < N := mod_cast hN
  simp at h
  linarith

end

theorem exists_transcendental (hz : Transcendental ℚ z) :
    ∃ (𝒰 : Ultrafilter ℕ) (_ : Fact ((𝒰 : Filter ℕ) ≤ atTop)), Transcendental (FN ι 𝒰) (algebraMap ℂ (CN 𝒰) z) := by
  obtain ⟨𝒰, top⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have := Fact.mk top
  by_cases alg : IsAlgebraic (FN ι 𝒰) (algebraMap ℂ (CN 𝒰) z)
  swap; exact ⟨𝒰, this, alg⟩
  obtain ⟨P, monic, root⟩ := alg.isIntegral
  let a i := FN.out (P.coeff i)
  obtain ⟨e, he, mk⟩ := exists_value ι z P.support fun i => FN.small_out (P.coeff i)
  have tiny := CN.mk_eq_zero.1 (mk.trans (by simp only [FN.mk_out]; rwa [eval₂_eq_sum] at root))
  have ne : ∀ᶠ N in 𝒰, e.1 N ≠ 0 := by
    filter_upwards [Germ.coe_eq.1 (FN.germ ι 𝒰).map_one] with N one zero
    let := ι.toAlgebra
    refine hz.extendScalars F ⟨∑ i ∈ P.support, monomial i (a i N), fun h => ?_, by simpa [he] using! zero⟩
    simpa [coeff_monomial, a, monic.leadingCoeff, one] using congrArg (coeff · P.natDegree) h
  let φ N := ⌊-log ‖e.1 N‖⌋₊
  let S (M : ℕ) := {N : ℕ | (∀ i ∈ P.support, logHeight₁ (a i N) ≤ N) ∧ ‖e.1 N‖ ∈ Set.Ioc (exp (-2 * M)) (exp (-1 * M))}
  have fast (T : ℕ) : ∀ᶠ N in 𝒰, T * N ≤ φ N := by
    filter_upwards [tiny (-T), ne] with N h ne
    have := (log_le_iff_le_exp (norm_pos_iff.2 ne)).2 h
    exact Nat.le_floor (by push_cast; linarith)
  have lim : Tendsto φ 𝒰 atTop := tendsto_atTop_mono' _ (by simpa using! fast 1) (tendsto_id'.2 top)
  have mem : ∀ᶠ N in 𝒰, N ∈ S (φ N) := by
    filter_upwards [P.support.eventually_all.2 fun i _ => (FN.small_out (P.coeff i)).mulHeight_le top one_pos, ne, lim.eventually_ge_atTop 1]
      with N h ne pos
    have h1 : (φ N : ℝ) ≤ _ := Nat.floor_le (zero_le_one.trans (Nat.floor_pos.1 pos))
    have h2 : _ < (φ N : ℝ) + 1 := Nat.lt_floor_add_one _
    have : (1 : ℝ) ≤ φ N := mod_cast pos
    exact ⟨fun i hi => (log_le_iff_le_exp (mulHeight₁_pos _)).2 (by simpa using h i hi), (lt_log_iff_exp_lt (norm_pos_iff.2 ne)).1 (by linarith),
      le_exp_of_log_le (by linarith)⟩
  have : Fact ((𝒰.map φ : Filter ℕ) ≤ atTop) := ⟨lim⟩
  refine ⟨_, this, transcendental_of_value ι P.support (a := fun i M => if i ∈ P.support then a i (sInf (S M)) else 0) (fun i => ?_)
    (eventually_map.2 (mem.mono fun N h => ?_))⟩
  · split_ifs with hi
    swap; exact Small.zero
    refine tendsto_map'_iff.2 (Asymptotics.isLittleO_iff_nat_mul_le.2 fun T => ?_).tendsto_div_nhds_zero
    filter_upwards [fast T, mem] with N fast h
    rw [norm_of_nonneg (by positivity), Real.norm_natCast]
    calc _ ≤ (T : ℝ) * N := by gcongr; exact ((Nat.sInf_mem ⟨N, h⟩).1 i hi).trans (mod_cast Nat.sInf_le h)
      _ ≤ _ := mod_cast fast
  · rw [Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi], ← he]
    exact (Nat.sInf_mem ⟨N, h⟩).2

variable {𝓕 : Filter ℕ} {T : ℕ} (hT : 0 < T)
include hT

theorem small_mul {a : ℕ → F} : Hull.Small (𝓕.map (T * ·)) a ↔ Hull.Small 𝓕 fun N => a (T * N) := by
  rw [Hull.Small, tendsto_map'_iff, ← tendsto_const_smul_iff₀ (c := (T : ℝ)) (by positivity), smul_zero]
  exact tendsto_congr fun N => by simp [← mul_div_assoc, mul_div_mul_left, hT.ne']

theorem orthogonal_mul {Λ : Type} [Fintype Λ] {c : Λ → ℕ → ℂ} (h : Orthogonal 𝓕 ι c) : Orthogonal (𝓕.map (T * ·)) ι fun l N => c l (N / T) where
  moderate := h.moderate.elim fun C h => ⟨C / T, by simpa [← mul_assoc, hT.ne'] using h⟩
  le_sum a ha ε hε := by simpa [← mul_assoc, hT.ne'] using h.le_sum _ (fun l => (small_mul hT).1 (ha l)) (ε * T) (by positivity)

end PCurvatureTheory.Monodromy.Scales
