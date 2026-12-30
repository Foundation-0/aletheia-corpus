import PCurvature.ConjugateConnections.Defs
import PCurvature.Frobenius.NearlyHorizontalMaps.JetBounds
import PCurvature.Frobenius.NearlyHorizontalMaps.AbsoluteValue
import PCurvature.Frobenius.NearlyHorizontalMaps.PrimitiveRationalMap
namespace PCurvatureTheory.Frob
open Polynomial Filter
open scoped NNReal
variable {F ι Γ : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]

namespace Near
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (S : Sys A ι) (f : A →+* B)
omit [Fintype ι] [DecidableEq ι]

theorem sys_map (g : B →+* C) : (S.map f).map g = S.map (g.comp f) := by simp [Sys.map, Function.comp_def, Polynomial.map_map]

theorem sys_expand (p hp) : (S.expand p hp).map f = (S.map f).expand p hp := by simp [Sys.map, Sys.expand, ← Matrix.ext_iff, map_expand]

end Near

open Near in
theorem exists_rough {V : (F ≃ₐ[ℚ] F) → Sys F ι} (hV : Conjugates V) (𝓜 : Model V) :
    ∃ D, ∀ᶠ p in atTop, ∀ (O : Type) [CommRing O], Adic O p → ∀ (f : away F 𝓜.M →+* O) φ, IsFrob p f φ → ∀ σ,
      Rough p ((𝓜.T (φ * σ)).map f).toSys ((𝓜.T σ).map (f.comp (conj φ))).toSys D := by
  obtain ⟨w, hw⟩ := (eventually_all.2 fun σ => (eventually_stable_bound (hV.isG σ) (hV.irred σ)).and (eventually_le (hV.isG σ))).exists
  obtain ⟨h, pos, lucas⟩ := hV.lucas (3 * w + 1) (by omega)
  obtain ⟨E, hE⟩ := exists_nat_gt (2 / h)
  have E0 : 0 < E := mod_cast (div_pos two_pos pos).trans hE
  refine ⟨2 * E, ?_⟩
  filter_upwards [lucas, eventually_ge_atTop ((w + 1) ^ ((3 * w + 4) * (2 * E)))] with p lucas large O _ hO f φ hφ σ
  have hp := hO.prime.ne_zero
  obtain ⟨K, _, _, _, v, hv, vp, usual⟩ := exists_valuation hO
  obtain ⟨j, hj⟩ := exists_extension 𝓜.M_pos ((algebraMap O K).comp f)
  let g := f.comp (toAway F 𝓜.M)
  have hg (x : NumberField.RingOfIntegers F) : j x = algebraMap O K (g x) := hj (toAway F _ x)
  have prime := (Ideal.span_singleton_prime hO.prime_cast.ne_zero).2 hO.prime_cast
  have model (σ) (f : away F 𝓜.M →+* O) (j : F →+* K) (hj : ∀ x : away F 𝓜.M, j x = algebraMap O K (f x)) :
      ((𝓜.T σ).map f).toSys.map (algebraMap O K) = (V σ).map j := by
    rw [← 𝓜.map_T, sys_map]
    exact (sys_map ..).trans (congrArg _ (RingHom.ext fun x => (hj x).symm))
  have eT := model (φ * σ) f j hj
  have eZ := model σ (f.comp (conj φ)) (j.comp φ) fun x => hj (conj φ x)
  generalize ((𝓜.T (φ * σ)).map f).toSys = T at eT
  generalize ((𝓜.T σ).map (f.comp (conj φ))).toSys = Z at eZ
  refine (Nat.tendsto_div_const_atTop E0.ne').frequently ((lucas hO.prime _ (prime.comap g) (by simp) φ (fun x => ?_) σ).mp ?_)
  · rw [Ideal.mem_comap, Ideal.mem_span_singleton, map_sub, map_pow]
    exact hφ (toAway F _ x)
  filter_upwards [eventually_ge_atTop E, eventually_ge_atTop (T.deg + (Z.expand p hp).deg)] with n hn hn' ⟨P, H, x, y, dP, dH, ⟨a, b, k, big⟩, e⟩
  have l0 := Nat.div_pos hn E0
  have l1 : n ≤ 2 * E * (n / E) := by nlinarith [Nat.lt_mul_div_succ n E0]
  have l2 : 2 * (n / E) ≤ ⌊h * n⌋₊ := Nat.le_floor (by
    have : (E * (n / E : ℕ) : ℝ) ≤ n := mod_cast n.mul_div_le E
    grw [← this, Nat.cast_mul, Nat.cast_two, ((div_lt_iff₀' pos).1 hE).le, mul_assoc])
  generalize n / E = l at l0 l1 l2
  have pn := Nat.le_mul_of_pos_left n hO.prime.pos
  obtain ⟨P, G, hP, hG, dP, dG, small⟩ := exists_small (T := T) (Z := Z.expand p hp) (N := p * n) (ε := v p ^ (2 * l)) hO hv
    (eT ▸ (V (φ * σ)).solves_fund.map j) (Y' := ((V σ).fund.map (PowerSeries.map (j.comp φ))).map (PowerSeries.expand p hp))
    (by rw [sys_expand, eZ, ← Sys.fund_map, ← Sys.fund_expand]; exact Sys.solves_fund _)
    (((hw σ).1 K v usual (j.comp φ) (3 * n) (by omega)).expand hp)
    (fun a b => (((hw σ).2 K v usual (j.comp φ) ((3 * w + 1) * n) a b).expand hp).mono (mul_left_comm ..).le le_rfl)
    (by nlinarith) (by nlinarith) (pow_lt_one₀ (by positivity) (vp ▸ inv_lt_one_of_one_lt₀ (mod_cast hO.prime.one_lt)) (by omega))
    (P.map j) (fun a b c d => (H a b c d).map j) (by simpa using natDegree_le_of_degree_le dP.le)
    (fun _ _ _ _ => by simpa using natDegree_le_of_degree_le (dH ..).le)
    ⟨a, b, k, k.2, by
      rw [Matrix.map_apply, Polynomial.polynomial_map_coe, ← map_mul, PowerSeries.coeff_map, ← (e a b k).1, hg]
      exact (hv.one_of_isUnit (hO.isUnit_iff.2 (mt Ideal.mem_span_singleton.2 big))).ge⟩
    (fun a b k hk => by
      obtain ⟨ex, ey, mem⟩ := e a b ⟨k, hk⟩
      have := Ideal.le_comap_pow g _ (Ideal.pow_le_pow_right l2 mem)
      rw [Ideal.span_singleton_pow, Ideal.mem_comap, Ideal.mem_span_singleton, hv.dvd_iff_le, map_sub, map_sub, ← hg, ← hg, ex, ey] at this
      simpa [← PowerSeries.coeff_map j, -PowerSeries.coeff_map, Conjugate.pair, Matrix.trace, Matrix.mul_apply, Sys.fund_expand, Sys.fund_map,
        PowerSeries.map_expand, PowerSeries.map_comp] using this)
  have deg : p * n ≤ 2 * E * p * l := by nlinarith
  refine ⟨P, G, hP, hG, dP.trans deg, fun a b => (dG a b).trans deg, fun a b => ?_⟩
  rw [← coe_err hp, pow_dvd_series]
  refine fun k => hv.dvd_of_le ?_
  have : w ^ ((3 * w + 1) * n) * w ^ (3 * n) ≤ p ^ l := by
    grw [← large, ← pow_add, ← pow_mul]
    exact pow_le_pow w.le_succ (by omega) (by nlinarith)
  have : (w ^ ((3 * w + 1) * n) * w ^ (3 * n) : ℝ≥0) ≤ p ^ l := mod_cast this
  grw [Polynomial.coeff_coe, small, ← mul_assoc, this]
  simp [vp, two_mul, pow_add, hp]

end PCurvatureTheory.Frob
