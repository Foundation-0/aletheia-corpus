import PCurvature.Basic.FundamentalMatrix
import PCurvature.ZeroEstimate.Exponents.LocalExponents

noncomputable section

namespace PCurvatureTheory.Zero.Tangent

open Polynomial Filter IsLocalRing
open Expo (large large_mem)
open scoped PowerSeries

variable {F R R' ι τ : Type} [Field F] [NumberField F] [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι] [Fintype τ]
  {S : Sys F ι} {B : τ → Matrix ι ι F[X]}

theorem schur (irred : S.Irred) {f : Matrix ι ι F[X]} {g : F[X]} (hg : g.coeff 0 ≠ 0)
    (h : S.q • (g • f.map derivative - derivative g • f) + g • (f * S.A - S.A * f) = 0) (d : ι) :
    ∃ c, ∀ a b, f a b = if a = b then C c * g else 0 := by
  obtain ⟨V, hV⟩ : ∃ V : Matrix ι ι F⟦X⟧, (g : F⟦X⟧) • V = f.map (fun a : F[X] => (a : F⟦X⟧)) :=
    ⟨(g : F⟦X⟧)⁻¹ • _, by rw [smul_smul, PowerSeries.mul_inv_cancel _ (by simpa), one_smul]⟩
  have hf (a b) : (f a b : F⟦X⟧) = g * V a b := (congr_fun₂ hV a b).symm
  have h1 : (S.q : F⟦X⟧) • V.map (PowerSeries.derivative (R := F)) + V * S.A.map (fun a : F[X] => (a : F⟦X⟧)) =
      S.A.map (fun a : F[X] => (a : F⟦X⟧)) * V := Matrix.ext fun a b => by
    refine mul_left_cancel₀ (pow_ne_zero 2 (show (g : F⟦X⟧) ≠ 0 from fun h => hg (by simp [coe_eq_zero_iff.1 h]))) ?_
    have := congr_arg coeToPowerSeries.ringHom (congr_fun₂ h a b)
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply, smul_eq_mul,
      map_add, map_sub, map_mul, map_sum, map_zero] at this ⊢
    simp only [coeToPowerSeries.ringHom_apply, ← PowerSeries.derivative_coe, hf, Derivation.leibniz, smul_eq_mul, mul_assoc,
      mul_left_comm (S.A _ _ : F⟦X⟧), ← Finset.mul_sum] at this
    linear_combination this
  have h2 : S.Solves (V * S.fund) := by
    rw [Sys.Solves, Fund.deriv_mul, smul_add, ← Matrix.smul_mul, ← Matrix.mul_smul, S.solves_fund, ← mul_assoc, ← add_mul, h1, mul_assoc]
  obtain ⟨c, hc⟩ : ∃ c : Matrix ι ι F, V * S.fund = S.fund * c.map (PowerSeries.C (R := F)) := ⟨_, h2.eq_fund_mul⟩
  refine ⟨c d d, fun a b => ?_⟩
  have := irred (.of fun i j => (if j = d then f a i else 0) - if a = i then C (c j d) * g else 0) (by
    have := congr_arg ((g : F⟦X⟧) * ·) (congr_fun₂ hc a d)
    simp only [Matrix.mul_apply, Finset.mul_sum, Matrix.map_apply] at this
    simp [sub_mul, apply_ite (fun a : F[X] => (a : F⟦X⟧)), hf, mul_assoc, this, sub_eq_zero]
    exact Finset.sum_congr rfl fun _ _ => by ring)
  simpa [sub_eq_zero] using congr_fun₂ this b d

def cob (q : R[X]) (A : Matrix ι ι R[X]) (B : τ → Matrix ι ι R[X]) (g : R[X]) (c : τ → R) (f : Matrix ι ι R[X]) : Matrix ι ι R[X] :=
  g ^ 2 • ∑ t, c t • B t - (q • (g • f.map derivative - derivative g • f) + g • (f * A - A * f))

theorem cob_map (φ : R →+* R') (q A B g) (c : τ → R) (f : Matrix ι ι R[X]) (a b) :
    cob (q.map φ) (A.map (map φ)) (fun t => (B t).map (map φ)) (g.map φ) (fun t => φ (c t)) (f.map (map φ)) a b = (cob q A B g c f a b).map φ := by
  simp [cob, Matrix.mul_apply, Matrix.sum_apply, Polynomial.map_sum]

theorem large_span {V α : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {L : α → V → F} {K : V → F}
    (hL : ∀ j, IsLinearMap F (L j)) (hK : IsLinearMap F K) (h : ∀ x, (∀ j, L j x = 0) → K x = 0) :
    ∀ᶠ O : ValuationSubring F in large F, ∀ x, (∀ j, O.valuation (L j x) < 1) → O.valuation (K x) < 1 := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 <|
    FiniteDimensional.mem_span_of_iInf_ker_le_ker (L := fun j => (hL j).mk') (K := hK.mk') fun x hx => h x (by simpa using hx)
  filter_upwards [c.support.eventually_all.2 fun j _ => large_mem (c j)] with O hO x hx
  rw [show K x = ∑ j ∈ c.support, c j * L j x by simpa [Finsupp.sum] using (LinearMap.congr_fun hc x).symm]
  exact O.valuation.map_sum_lt one_ne_zero fun j hj => by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO j hj))).trans_lt (hx j)

theorem large_effective (irred : S.Irred) (eff : Effective S B) {Q : F[X]} (hQ : Q.coeff 0 ≠ 0) (m : ℕ) :
    ∀ᶠ O : ValuationSubring F in large F, ∀ {q g : O[X]} {A : Matrix ι ι O[X]} {B₀ : τ → Matrix ι ι O[X]}, q.map O.subtype = S.q →
      A.map (map O.subtype) = S.A → (fun t => (B₀ t).map (map O.subtype)) = B → g.map O.subtype = Q →
      ∀ c (f : Matrix ι ι _), (∀ a b, natDegree (f a b) ≤ m) →
      cob (q.map (residue O)) (A.map (map (residue O))) (fun t => (B₀ t).map (map (residue O))) (g.map (residue O)) c f = 0 →
      c = 0 ∧ ∀ d a b, C (residue O (g.coeff 0)) * f a b = if a = b then C ((f d d).coeff 0) * g.map (residue O) else 0 := by
  have : FiniteDimensional F (degreeLT F (m + 1)) := (degreeLTEquiv F _).symm.finiteDimensional
  let V := (τ → F) × (ι → ι → degreeLT F (m + 1))
  let L (j : ι × ι × ℕ) (x : V) := (cob S.q S.A B Q x.1 (.of fun a b => x.2 a b) j.1 j.2.1).coeff j.2.2
  have hL (j) : IsLinearMap F (L j) := by
    constructor
    · intro x y
      simp only [L, ← coeff_add]; congr 1
      simp [cob, V, Matrix.mul_apply, Matrix.sum_apply, add_smul, add_mul, mul_add, Finset.sum_add_distrib]; ring
    · intro c x
      simp only [L, ← coeff_smul]; congr 1
      simp [cob, V, Matrix.mul_apply, Matrix.sum_apply, mul_smul, ← Finset.smul_sum]
      simp only [smul_eq_C_mul c]; ring
  have ker (x : V) (h : ∀ j, L j x = 0) : x.1 = 0 ∧ ∀ d : ι, ∃ c, ∀ a b, (x.2 a b).1 = if a = b then C c * Q else 0 := by
    have h := sub_eq_zero.1 (show cob S.q S.A B Q x.1 (.of fun a b => x.2 a b) = 0 from
      Matrix.ext fun a b => Polynomial.ext fun n => h (a, b, n))
    have h0 := eff _ _ Q (by rintro rfl; simp at hQ) h
    exact ⟨h0, schur irred hQ (h.symm.trans (by simp [h0]))⟩
  have h1 (t : τ) := large_span (K := fun x : V => x.1 t) hL ⟨fun _ _ => rfl, fun _ _ => rfl⟩ fun x h => congr_fun (ker x h).1 t
  have h2 (d a b : ι) (n : ℕ) := large_span hL
    (K := fun x : V => Q.coeff 0 * (x.2 a b).1.coeff n - if a = b then (x.2 d d).1.coeff 0 * Q.coeff n else 0)
    (by constructor <;> intros <;> split_ifs <;> simp [V] <;> ring) fun x h => by
      obtain ⟨c, hc⟩ := (ker x h).2 d
      by_cases h : a = b <;> simp [hc, h]; ring
  filter_upwards [eventually_all.2 h1, eventually_all.2 fun j : ι × ι × ι × Fin (m + Q.natDegree + 1) => h2 j.1 j.2.1 j.2.2.1 j.2.2.2]
    with O h1 h2 q g A B₀ hq hA hB hg c f hf h
  have val (x : O) : O.valuation (O.subtype x) < 1 ↔ residue O x = 0 := by rw [residue_eq_zero_iff, O.valuation_lt_one_iff]; rfl
  obtain ⟨c, rfl⟩ := (residue_surjective (R := O)).comp_left c
  choose f₀ h3 h4 using fun a b => exists_natDegree_eq_of_mem_lifts (mem_lifts_of_surjective (residue_surjective (R := O)) (f a b))
  obtain rfl : (Matrix.of f₀).map (map (residue O)) = f := Matrix.ext h3
  let x : V := (fun t => O.subtype (c t), fun a b => ⟨(f₀ a b).map O.subtype, mem_degreeLT.2 <|
    (degree_le_of_natDegree_le (natDegree_map_le.trans ((h4 a b).trans_le (hf a b)))).trans_lt (mod_cast m.lt_succ_self)⟩)
  have hx (j) : O.valuation (L j x) < 1 := by
    have e := cob_map O.subtype q A B₀ g c (.of f₀) j.1 j.2.1
    rw [hq, hA, hB, hg] at e
    rw [show L j x = _ from congr_arg (coeff · j.2.2) e, coeff_map, val, ← coeff_map, ← cob_map]
    exact congr_arg (coeff · j.2.2) (congr_fun₂ h j.1 j.2.1)
  refine ⟨funext fun t => (val _).1 (h1 t x hx), fun d a b => Polynomial.ext fun n => ?_⟩
  by_cases hn : n < m + Q.natDegree + 1
  · have := (val (g.coeff 0 * (f₀ a b).coeff n - if a = b then (f₀ d d).coeff 0 * g.coeff n else 0)).1
      (by simpa [x, ← hg, apply_ite Subtype.val] using h2 (d, a, b, ⟨n, hn⟩) x hx)
    split_ifs at this ⊢ <;> simpa [sub_eq_zero, -residue_eq_zero_iff] using this
  · rw [← hg, natDegree_map_eq_of_injective (f := O.subtype) Subtype.val_injective] at hn
    have := (h4 a b).trans_le (hf a b)
    split_ifs <;> simp [coeff_eq_zero_of_natDegree_lt (p := g) (n := n) (by omega), coeff_eq_zero_of_natDegree_lt (p := f₀ a b) (n := n) (by omega)]

end PCurvatureTheory.Zero.Tangent
