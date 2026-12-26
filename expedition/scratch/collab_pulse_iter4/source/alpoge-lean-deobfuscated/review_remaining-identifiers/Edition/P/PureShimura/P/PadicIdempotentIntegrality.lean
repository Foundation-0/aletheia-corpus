/- Reading edition
Proves closure properties of entrywise p-adic norm bounds for matrices under sums,
products and powers, then shows idempotents in the p-adic span of an integral order
representation are integral.
-/

import Mathlib
import P.PureShimura.S.StructuralHypothesesForZilberPink

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix Complex NumberField PureShimura2.GeometricPointStabilizers
open Transfer4 (RulePiece queryKey)
open E (ComplexSubfield UniformResiduesBelowDepth toPadicSquareMatrix)

section Counting3
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem coeffValLe_mul2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A B : SquareMatrix m ℚ_[l]} (hA : EntriesBounded2 a A) (hB : EntriesBounded2 b B) :
    EntriesBounded2 (a * b) (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb)
  intro k _
  rw [norm_mul]
  exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ha

theorem coeffValLe_add2 {a : ℝ} {A B : SquareMatrix m ℚ_[l]} (hA : EntriesBounded2 a A) (hB : EntriesBounded2 a B) : EntriesBounded2 a (A + B) := by
  intro i j
  rw [Matrix.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA i j) (hB i j))

theorem coeffValLe_sum {ι : Type} (s : Finset ι) {a : ℝ} (ha : 0 ≤ a) (f : ι → SquareMatrix m ℚ_[l])
    (h : ∀ i ∈ s, EntriesBounded2 a (f i)) : EntriesBounded2 a (∑ i ∈ s, f i) := by
  intro j k
  rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ha (fun i hi => h i hi j k)

theorem coeffValLe_natCast (c : ℕ) : EntriesBounded2 1 ((c : SquareMatrix m ℚ_[l])) := by
  intro i j
  rw [← Matrix.diagonal_natCast, Matrix.diagonal_apply]
  split_ifs
  · simpa using Padic.norm_int_le_one (p := l) (c : ℤ)
  · simp

theorem coeffValLe_pow {A : SquareMatrix m ℚ_[l]} (hA : EntriesBounded2 1 A) (k : ℕ) : EntriesBounded2 1 (A ^ k) := by
  induction k with
  | zero => simpa using coeffValLe_natCast (l := l) (m := m) 1
  | succ k ih => rw [pow_succ]; simpa using coeffValLe_mul2 zero_le_one zero_le_one ih hA

theorem coeffValLe_pow_idempotent_sub {ε δ : SquareMatrix m ℚ_[l]} {E : ℝ} (hE : 1 ≤ E) (hε : EntriesBounded2 E ε) (hIdem13 : ε * ε = ε)
    (hδ : EntriesBounded2 1 δ) (hc : Commute ε δ) (N : ℕ) : EntriesBounded2 E ((ε - δ) ^ N) := by
  rw [sub_eq_add_neg, (hc.neg_right).add_pow]
  apply coeffValLe_sum _ (by linarith)
  intro k _
  have h1 : EntriesBounded2 1 ((-δ) ^ (N - k)) := coeffValLe_pow (fun i j => by simpa using hδ i j) _
  have h2 : EntriesBounded2 1 ((N.choose k : SquareMatrix m ℚ_[l])) := coeffValLe_natCast _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, one_mul]
    intro i j
    exact ((coeffValLe_mul2 zero_le_one zero_le_one h1 h2) i j).trans (by simpa using hE)
  · rw [IsIdempotentElem.pow_eq hIdem13 hk.ne']
    have := coeffValLe_mul2 (by linarith) zero_le_one (coeffValLe_mul2 (by linarith) zero_le_one hε h1) h2
    simpa using this

theorem exists_nat_div_pow_close (c : ℚ_[l]) : ∃ (k s : ℕ), ‖c - (((k : ℚ) / (l : ℚ) ^ s : ℚ) : ℚ_[l])‖ ≤ 1 := by
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hlPos6 : (0 : ℝ) < l := by linarith
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt ‖c‖ hl
  have hz : ‖(l : ℚ_[l]) ^ s * c‖ ≤ 1 := by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ (by positivity)]
    linarith
  set z : ℤ_[l] := ⟨_, hz⟩ with hzDef
  refine ⟨PadicInt.appr z s, s, ?_⟩
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow _ s).mpr (PadicInt.appr_spec s z)
  rw [PadicInt.norm_def] at h
  have hlNe2 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have key : c - (((PadicInt.appr z s : ℚ) / (l : ℚ) ^ s : ℚ) : ℚ_[l]) =
      ((z - (PadicInt.appr z s : ℤ_[l]) : ℤ_[l]) : ℚ_[l]) / (l : ℚ_[l]) ^ s := by
    rw [PadicInt.coe_sub, hzDef]
    push_cast
    field_simp
  rw [key, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
  calc _ ≤ (l : ℝ) ^ (-(s : ℤ)) * (l : ℝ) ^ s := by gcongr
    _ = 1 := by rw [_root_.zpow_neg, _root_.zpow_natCast, inv_mul_cancel₀ (by positivity)]

theorem exists_int_of_padic_norm_le2 (a : ℤ) (t e : ℕ) (h : ‖((((a : ℚ) / (l : ℚ) ^ t : ℚ)) : ℚ_[l])‖ ≤ (l : ℝ) ^ e) :
    ∃ z : ℤ, (l : ℚ) ^ e * ((a : ℚ) / (l : ℚ) ^ t) = z := by
  have hl : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hlq : (l : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  rcases le_or_gt t e with hte | hte
  · refine ⟨a * (l : ℤ) ^ (e - t), ?_⟩
    push_cast
    rw [← Nat.sub_add_cancel hte, pow_add, Nat.add_sub_cancel]
    field_simp
  · have h2 : ‖((a : ℤ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-((t - e : ℕ) : ℤ)) := by
      have hc : ((((a : ℚ) / (l : ℚ) ^ t : ℚ)) : ℚ_[l]) = (a : ℚ_[l]) / (l : ℚ_[l]) ^ t := by
        push_cast; ring
      rw [hc, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul] at h
      rw [_root_.zpow_neg, _root_.zpow_natCast]
      have ht : (l : ℝ) ^ t = (l : ℝ) ^ (t - e) * (l : ℝ) ^ e := by
        rw [← pow_add, Nat.sub_add_cancel hte.le]
      rw [ht] at h
      have hpos : (0 : ℝ) < (l : ℝ) ^ (t - e) := pow_pos hl _
      have hPowPos : (0 : ℝ) < (l : ℝ) ^ e := pow_pos hl _
      rw [← one_div, le_div_iff₀ hpos]
      have h' : (‖(a : ℚ_[l])‖ * (l : ℝ) ^ (t - e)) * (l : ℝ) ^ e ≤ 1 * (l : ℝ) ^ e := by
        rw [one_mul, mul_assoc]; exact h
      exact le_of_mul_le_mul_right h' hPowPos
    obtain ⟨z, hz⟩ := (Padic.norm_int_le_pow_iff_dvd a (t - e)).mp h2
    refine ⟨z, ?_⟩
    rw [hz]
    push_cast
    rw [← Nat.sub_add_cancel hte.le, pow_add, Nat.add_sub_cancel]
    field_simp

theorem padicCast_mul2 (A B : SquareMatrix m ℚ) : (toPadicSquareMatrix (A * B) : SquareMatrix m ℚ_[l]) = toPadicSquareMatrix A * toPadicSquareMatrix B := by
  ext i j
  simp [toPadicSquareMatrix, Matrix.mul_apply]

theorem padicCast_add (A B : SquareMatrix m ℚ) : (toPadicSquareMatrix (A + B) : SquareMatrix m ℚ_[l]) = toPadicSquareMatrix A + toPadicSquareMatrix B := by
  ext i j
  simp [toPadicSquareMatrix]

theorem padicCast_smul2 (q : ℚ) (A : SquareMatrix m ℚ) : (toPadicSquareMatrix (q • A) : SquareMatrix m ℚ_[l]) = (q : ℚ_[l]) • toPadicSquareMatrix A := by
  ext i j
  simp [toPadicSquareMatrix]

theorem padicCast_pow (A : SquareMatrix m ℚ) (N : ℕ) : (toPadicSquareMatrix (A ^ N) : SquareMatrix m ℚ_[l]) = toPadicSquareMatrix A ^ N := by
  induction N with
  | zero => ext i j; simp [toPadicSquareMatrix, Matrix.one_apply]; split_ifs <;> simp
  | succ N ih => rw [pow_succ, padicCast_mul2, ih, pow_succ]

theorem padicCast_sum {ι : Type} (s : Finset ι) (f : ι → SquareMatrix m ℚ) :
    (toPadicSquareMatrix (∑ i ∈ s, f i) : SquareMatrix m ℚ_[l]) = ∑ i ∈ s, toPadicSquareMatrix (f i) := by
  ext i j
  simp [toPadicSquareMatrix, Matrix.sum_apply]

theorem coeffValLe_one_intMatrix (A : SquareMatrix m ℤ) : EntriesBounded2 1 (toPadicSquareMatrix (queryKey A) : SquareMatrix m ℚ_[l]) := by
  intro i j
  simpa [toPadicSquareMatrix, queryKey] using Padic.norm_int_le_one (p := l) (A i j)

end Counting3

theorem idempotent_endo_is_integral : IdempotentEndoIsIntegral := by
  intro F _ _ m ω l _ ε hO hε hComm
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro i; exact i.elim0
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hlPos6 : (l : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hlNe2 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hComm2 : ∀ a ∈ toPadicSquareMatrix (l := l) '' Set.range ω, ∀ b ∈ toPadicSquareMatrix (l := l) '' Set.range ω, Commute a b := by
    rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩ _ ⟨_, ⟨g, rfl⟩, rfl⟩
    show _ * _ = _ * _
    rw [← padicCast_mul2, ← padicCast_mul2, ← map_mul, ← map_mul, mul_comm]
  have hcomm : ∀ a ∈ Submodule.span ℚ_[l] (toPadicSquareMatrix (l := l) '' Set.range ω), ∀ q ∈ toPadicSquareMatrix (l := l) '' Set.range ω,
      Commute a q := by
    intro a ha q hq
    induction ha using Submodule.span_induction with
    | mem x hx => exact hComm2 x hx q hq
    | zero => exact Commute.zero_left q
    | add x y _ _ hx hy => exact hx.add_left hy
    | smul c x _ hx => exact hx.smul_left c
  have hmul : ∀ f : F, ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : F) * f) := by
    intro f
    have h1 : IsAlgebraic ℤ f :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ F).mpr (Algebra.IsAlgebraic.isAlgebraic f)
    obtain ⟨d, hd, hi⟩ := IsAlgebraic.exists_integral_multiple h1
    exact ⟨d, hd, by simpa [zsmul_eq_mul] using hi⟩
  obtain ⟨r, c, g, hsum⟩ := Submodule.mem_span_set'.mp hε
  have hg : ∀ i, ∃ y : F, (toPadicSquareMatrix (ω y) : SquareMatrix m ℚ_[l]) = (g i : SquareMatrix m ℚ_[l]) := by
    intro i; obtain ⟨_, ⟨y, rfl⟩, h⟩ := (g i).2; exact ⟨y, h⟩
  choose f hf using hg
  choose d hdNe2 hdi using fun i => hmul (f i)
  let b : Fin r → 𝓞 F := fun i => ⟨(d i : F) * f i, hdi i⟩
  have hbv : ∀ i, ((b i : 𝓞 F) : F) = (d i : F) * f i := fun i => rfl
  let c' : Fin r → ℚ_[l] := fun i => c i / (d i : ℚ_[l])
  have hIntSmul : ∀ (z : ℤ) (A : SquareMatrix m ℚ), (toPadicSquareMatrix ((z : SquareMatrix m ℚ) * A) : SquareMatrix m ℚ_[l]) = (z : ℚ_[l]) • toPadicSquareMatrix A := by
    intro z A
    rw [show ((z : SquareMatrix m ℚ) * A) = z • A by rw [zsmul_eq_mul]]
    ext i j
    simp only [toPadicSquareMatrix, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [zsmul_eq_mul]
    push_cast
    ring
  have hNatSmul : ∀ (z : ℕ) (A : SquareMatrix m ℚ), (toPadicSquareMatrix ((z : SquareMatrix m ℚ) * A) : SquareMatrix m ℚ_[l]) = (z : ℚ_[l]) • toPadicSquareMatrix A := by
    intro z A
    rw [show ((z : SquareMatrix m ℚ) * A) = z • A by rw [nsmul_eq_mul]]
    ext i j
    simp only [toPadicSquareMatrix, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [nsmul_eq_mul]
    push_cast
    ring
  have hε' : ε = ∑ i, c' i • (toPadicSquareMatrix (ω (b i)) : SquareMatrix m ℚ_[l]) := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (toPadicSquareMatrix (ω ((b i : 𝓞 F) : F)) : SquareMatrix m ℚ_[l]) = (d i : ℚ_[l]) • (g i : SquareMatrix m ℚ_[l]) := by
      rw [hbv, map_mul, map_intCast, hIntSmul, hf i]
    have hd : (d i : ℚ_[l]) ≠ 0 := by exact_mod_cast hdNe2 i
    rw [h1, smul_smul]
    congr 1
    simp only [c']
    field_simp
  choose k s hEqOn using fun i => exists_nat_div_pow_close (l := l) (c' i)
  let q : Fin r → ℚ := fun i => (k i : ℚ) / (l : ℚ) ^ s i
  let x : F := ∑ i, (q i : F) * (b i : F)
  let S : ℕ := ∑ i, s i
  have hsle : ∀ i, s i ≤ S := fun i =>
    Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)
  let y : 𝓞 F := ∑ i, ((k i * l ^ (S - s i) : ℕ) : 𝓞 F) * b i
  have hyx : ((y : 𝓞 F) : F) = ((l ^ S : ℕ) : F) * x := by
    simp only [y, x, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have hS : (l : F) ^ S = (l : F) ^ (S - s i) * (l : F) ^ (s i) := by
      rw [← pow_add, Nat.sub_add_cancel (hsle i)]
    have hLNeZero : (l : F) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
    simp only [q]
    push_cast
    rw [hS]
    field_simp
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (∑ i, ∑ j, ‖ε i j‖) hlNe2
  have hEpsBound : EntriesBounded2 ((l : ℝ) ^ e) ε := by
    intro i j
    refine le_trans ?_ he.le
    calc ‖ε i j‖ ≤ ∑ j, ‖ε i j‖ :=
          Finset.single_le_sum (fun j _ => norm_nonneg (ε i j)) (Finset.mem_univ j)
      _ ≤ ∑ i, ∑ j, ‖ε i j‖ :=
          Finset.single_le_sum (f := fun i => ∑ j, ‖ε i j‖)
            (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)
  have he1 : (1 : ℝ) ≤ (l : ℝ) ^ e := one_le_pow₀ hlNe2.le
  let Q : SquareMatrix m ℚ_[l] := toPadicSquareMatrix (ω x)
  have hQExpand : Q = ∑ i, ((q i : ℚ) : ℚ_[l]) • (toPadicSquareMatrix (ω (b i)) : SquareMatrix m ℚ_[l]) := by
    simp only [Q, x]
    rw [map_sum, padicCast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hOmegaRat : ω ((q i : ℚ) : F) = algebraMap ℚ (SquareMatrix m ℚ) (q i) := by
      rw [← eq_ratCast (algebraMap ℚ F) (q i)]
      exact ω.toRatAlgHom.commutes (q i)
    rw [map_mul, hOmegaRat, ← Algebra.smul_def, padicCast_smul2]
  let δ := ε - Q
  have hDeltaEq4 : δ = ∑ i, (c' i - ((q i : ℚ) : ℚ_[l])) • (toPadicSquareMatrix (ω (b i)) : SquareMatrix m ℚ_[l]) := by
    simp only [δ]
    rw [hε', hQExpand, ← Finset.sum_sub_distrib]
    simp_rw [sub_smul]
  have hDeltaBound : EntriesBounded2 1 δ := by
    rw [hDeltaEq4]
    apply coeffValLe_sum _ zero_le_one
    intro i _
    obtain ⟨A, hA⟩ := hO (b i)
    rw [hA]
    intro u v
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    have h2 := coeffValLe_one_intMatrix (l := l) A u v
    calc _ ≤ 1 * 1 := mul_le_mul (hEqOn i) h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hCommQ : Commute ε Q := hcomm ε hε Q ⟨ω x, ⟨x, rfl⟩, rfl⟩
  have hεδ : Commute ε δ := (Commute.refl ε).sub_right hCommQ
  have hPowBound : ∀ N : ℕ, EntriesBounded2 ((l : ℝ) ^ e) (Q ^ N) := by
    intro N
    have hQEq : Q = ε - δ := by simp only [δ]; abel
    rw [hQEq]
    exact coeffValLe_pow_idempotent_sub he1 hEpsBound hComm hDeltaBound hεδ N
  have hPowEntriesInt : ∀ N : ℕ, ∀ i j, ∃ z : ℤ, (l : ℚ) ^ e * ((ω x) ^ N) i j = z := by
    intro N i j
    obtain ⟨A, hA⟩ := hO (y ^ N)
    have hy' : ((y ^ N : 𝓞 F) : F) = ((l ^ (S * N) : ℕ) : F) * x ^ N := by
      have h0 : ((y ^ N : 𝓞 F) : F) = ((y : 𝓞 F) : F) ^ N := map_pow (algebraMap (𝓞 F) F) y N
      rw [h0, hyx, mul_pow]
      push_cast
      rw [pow_mul]
    have h1 : (queryKey A) i j = ((l ^ (S * N) : ℕ) : ℚ) * ((ω x) ^ N) i j := by
      rw [← hA, hy', map_mul, map_natCast, map_pow, ← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul]
    have h2 : ((ω x) ^ N) i j = (A i j : ℚ) / (l : ℚ) ^ (S * N) := by
      rw [eq_div_iff (pow_ne_zero _ hlPos6)]
      have h3 : (queryKey A) i j = (A i j : ℚ) := rfl
      rw [h3] at h1
      push_cast at h1
      rw [h1, mul_comm]
    have h4 := hPowBound N i j
    simp only [Q] at h4
    rw [← padicCast_pow] at h4
    have h5 : (toPadicSquareMatrix ((ω x) ^ N) : SquareMatrix m ℚ_[l]) i j = ((((ω x) ^ N) i j : ℚ) : ℚ_[l]) := rfl
    rw [h5, h2] at h4
    obtain ⟨z, hz⟩ := exists_int_of_padic_norm_le2 (l := l) (A i j) (S * N) e h4
    exact ⟨z, by rw [h2]; exact hz⟩
  let φ : SquareMatrix m ℤ →ₗ[ℤ] SquareMatrix m ℚ :=
    (AddMonoidHom.mk' (fun B : SquareMatrix m ℤ => ((l : ℚ) ^ e)⁻¹ • queryKey B) (by
      intro B C
      rw [← smul_add]
      congr 1
      ext i j
      simp [queryKey])).toIntLinearMap
  have hPowMemRange : ∀ N : ℕ, (ω x) ^ N ∈ LinearMap.range φ := by
    intro N
    choose z hz using hPowEntriesInt N
    refine ⟨Matrix.of z, ?_⟩
    ext i j
    have hScaleNeZero : ((l : ℚ) ^ e) ≠ 0 := pow_ne_zero _ hlPos6
    show ((l : ℚ) ^ e)⁻¹ * (z i j : ℚ) = _
    rw [← hz i j]
    field_simp
  have hfg : (LinearMap.range φ).FG := by
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map φ
  haveI : IsNoetherian ℤ (LinearMap.range φ) := isNoetherian_of_fg_of_noetherian _ hfg
  have hle : Subalgebra.toSubmodule (Algebra.adjoin ℤ ({ω x} : Set (SquareMatrix m ℚ))) ≤ LinearMap.range φ := by
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro z hz
    obtain ⟨N, rfl⟩ := Submonoid.mem_closure_singleton.mp hz
    exact hPowMemRange N
  have hOmegaIntegral : IsIntegral ℤ (ω x) :=
    IsIntegral.of_mem_of_fg _ (Submodule.FG.of_le_of_isNoetherian hle) _ (Algebra.subset_adjoin rfl)
  have hXIntegral : IsIntegral ℤ x := (isIntegral_algHom_iff ω.toIntAlgHom ω.injective).mp hOmegaIntegral
  obtain ⟨A, hA⟩ := hO ⟨x, hXIntegral⟩
  have hA' : ω x = queryKey A := hA
  have hEpsEq : ε = Q + δ := by simp only [δ]; abel
  rw [hEpsEq]
  have hQEq2 : Q = toPadicSquareMatrix (queryKey A) := by simp only [Q]; rw [hA']
  rw [hQEq2]
  exact coeffValLe_add2 (coeffValLe_one_intMatrix A) hDeltaBound

end PureShimura2.E7
