import Conjectures.Erdos349Completeness.Spectral
import Conjectures.Erdos349Completeness.Pisot
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Ring.GeomSum

/-!
# Algebraic bases

For an algebraic base below the plastic constant the spectrum of `⌊t α ^ (n + 1)⌋` is torsion
of an order dividing `lcm (1, …, D)`.
-/

open Filter Topology Polynomial

namespace Erdos349

/-- The sequence `⌊t α ^ n⌋`, `n ≥ 1`, indexed from zero. -/
noncomputable def term (t α : ℝ) (n : ℕ) : ℕ := ⌊t * α ^ (n + 1)⌋₊

/-- The height `D` of an integer polynomial: the larger of the sum of its positive
coefficients and minus the sum of its negative ones, minus one. -/
def height (P : ℤ[X]) : ℕ :=
  max (∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).toNat)
    (∑ j ∈ Finset.range (P.natDegree + 1), (-P.coeff j).toNat) - 1

/-- The modulus `lcm (1, …, D)`. -/
def modulus (P : ℤ[X]) : ℕ := (Finset.Icc 1 (height P)).lcm id

lemma modulus_pos (P : ℤ[X]) : 0 < modulus P := by
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [modulus, Finset.lcm_eq_zero_iff] at h
  obtain ⟨x, hx, h0⟩ := h
  simp only [id] at h0
  rw [h0] at hx
  simp at hx

lemma term_bounds {t α : ℝ} (ht : 0 < t) (hα : 0 ≤ α) (n : ℕ) :
    (term t α n : ℝ) ≤ t * α ^ (n + 1) ∧ t * α ^ (n + 1) < term t α n + 1 :=
  ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

/-- Geometric floors are eventually positive and increasing with ratios close to `α`. -/
lemma term_eventually {t α r : ℝ} (ht : 0 < t) (hα : 1 < α) (hr : α < r) :
    ∀ᶠ n in atTop, 0 < term t α n ∧ term t α n < term t α (n + 1) ∧
      (term t α (n + 1) : ℝ) ≤ r * term t α n := by
  have hα0 : 0 < α := by linarith
  have h1 : Tendsto (fun n => t * α ^ (n + 1)) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt hα).comp (tendsto_add_atTop_nat 1)).const_mul_atTop ht
  have h2 := h1.eventually_ge_atTop (max (2 / (α - 1)) (r / (r - α)) + 1)
  refine h2.mono fun n hn => ?_
  set x := t * α ^ (n + 1) with hx
  have hy : t * α ^ (n + 1 + 1) = α * x := by
    rw [hx, pow_succ]
    ring
  have h3 := term_bounds ht hα0.le n
  have h4 := term_bounds ht hα0.le (n + 1)
  rw [hy] at h4
  rw [← hx] at h3
  have hα1 : 0 < α - 1 := by linarith
  have hrα : 0 < r - α := by linarith
  have h5 : 2 ≤ x * (α - 1) := by
    rw [← div_le_iff₀ hα1]
    linarith [le_max_left (2 / (α - 1)) (r / (r - α))]
  have h6 : r ≤ (x - 1) * (r - α) := by
    rw [← div_le_iff₀ hrα]
    linarith [le_max_right (2 / (α - 1)) (r / (r - α))]
  have h7 : 0 < x - 1 := by
    have : 1 < r / (r - α) := by
      rw [one_lt_div hrα]
      linarith
    linarith [le_max_right (2 / (α - 1)) (r / (r - α))]
  have h8 : (0 : ℝ) < term t α n := by linarith
  refine ⟨by exact_mod_cast h8, ?_, ?_⟩
  · have : (term t α n : ℝ) < term t α (n + 1) := by nlinarith
    exact_mod_cast this
  · have h9 : r * (x - 1) ≤ r * term t α n :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith

lemma exists_ratio {α : ℝ} (hρ : α ^ 3 < α + 1) :
    ∃ r, α < r ∧ r ^ 3 < r + 1 := by
  have h1 : ∀ᶠ r in 𝓝 α, r ^ 3 < r + 1 :=
    (isOpen_lt (by fun_prop : Continuous fun r : ℝ => r ^ 3)
      (by fun_prop : Continuous fun r : ℝ => r + 1)).mem_nhds hρ
  obtain ⟨r, h2, h3⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi α))).exists
  exact ⟨r, h3, h2⟩

lemma plasticTail_term {t α : ℝ} (ht : 0 < t) (hα : 1 < α) (hρ : α ^ 3 < α + 1) :
    PlasticTail (term t α) := by
  obtain ⟨r, hαr, hr⟩ := exists_ratio hρ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (term_eventually ht hα hαr)
  exact ⟨r, lt_trans hα hαr, hr, N, hN⟩

/-- The linear functional of `d` consecutive values which isolates the root `x`. -/
private noncomputable def iso (P : ℤ[X]) (w : ℕ → ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    (P.coeff k : ℂ) * ∑ j ∈ Finset.range k, x ^ (k - 1 - j) * w (n + j)

private lemma iso_exp (P : ℤ[X]) {S : Finset ℂ} (hS : ∀ γ ∈ S, aeval γ P = 0) (c : ℂ → ℂ)
    {w : ℕ → ℂ} (hw : ∀ n, w n = ∑ γ ∈ S, c γ * γ ^ n) {x : ℂ} (hx : x ∈ S) (n : ℕ) :
    iso P w n x = c x * x ^ n * aeval x (derivative P) := by
  have hsum : ∀ γ : ℂ, aeval γ P
      = ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k : ℂ) * γ ^ k := by
    intro γ
    rw [aeval_eq_sum_range]
    simp [zsmul_eq_mul]
  set g : ℂ → ℂ := fun γ => ∑ k ∈ Finset.range (P.natDegree + 1),
    (P.coeff k : ℂ) * ∑ j ∈ Finset.range k, γ ^ j * x ^ (k - 1 - j) with hg
  have h1 : iso P w n x = ∑ γ ∈ S, c γ * γ ^ n * g γ := by
    unfold iso
    simp_rw [hw, hg, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  have h2 : ∀ γ ∈ S, γ ≠ x → g γ = 0 := by
    intro γ hγ hne
    have h3 : g γ * (γ - x) = aeval γ P - aeval x P := by
      rw [hsum, hsum, ← Finset.sum_sub_distrib, hg]
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc, ← mul_sub, ← geom_sum₂_mul γ x k, Finset.sum_mul]
    rw [hS γ hγ, hS x hx, sub_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 hne)
  have h4 : g x = aeval x (derivative P) := by
    have h5 : aeval x (derivative P)
        = ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k : ℂ) * ((k : ℂ) * x ^ (k - 1)) := by
      conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
      rw [derivative_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [derivative_C_mul_X_pow]
      simp [mul_assoc]
    rw [h5, hg]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [geom_sum₂_self]
  rw [h1, Finset.sum_eq_single x, h4]
  · intro γ hγ hne
    rw [h2 γ hγ hne, mul_zero]
  · exact fun h => absurd hx h

/-- An integer sequence with a linear recurrence whose characteristic polynomial is
irreducible forces an integral base with small conjugates; this is impossible below the
plastic constant. -/
private lemma no_recurrence {P : ℤ[X]} (hP : Irreducible P) {α t : ℝ} (hα : 1 < α)
    (hρ : α ^ 3 < α + 1) (ht : 0 < t) (hroot : aeval α P = 0) (N : ℕ)
    (hpos : 0 < term t α N)
    (hrec : ∀ n, N ≤ n →
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (term t α (n + j) : ℤ) = 0) :
    False := by
  classical
  have hα0 : 0 < α := by linarith
  set d := P.natDegree with hd
  have hαc : aeval (α : ℂ) P = 0 := by
    have := aeval_algebraMap_apply ℂ α P
    rw [hroot, map_zero] at this
    exact this
  have hP0 : P ≠ 0 := hP.ne_zero
  have hd0 : 0 < d := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [hd] at h
    have h1 := eq_C_of_natDegree_eq_zero h
    rw [h1, aeval_C, eq_intCast] at hαc
    have : P.coeff 0 = 0 := by exact_mod_cast hαc
    exact hP0 (by rw [h1, this, C_0])
  have hprim : P.IsPrimitive := hP.isPrimitive hd0.ne'
  set Pq : ℚ[X] := P.map (algebraMap ℤ ℚ) with hPq
  have hPqi : Irreducible Pq := hprim.irreducible_iff_irreducible_map_fraction_map.1 hP
  set Pc : ℂ[X] := P.map (algebraMap ℤ ℂ) with hPc
  have hdeg : Pc.natDegree = d :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) _
  have hPc0 : Pc ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hP0
  have hPcsep : Pc.Separable := by
    have h2 : Pq.Separable := PerfectField.separable_of_irreducible hPqi
    have h3 := h2.map (f := algebraMap ℚ ℂ)
    rwa [hPq, Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at h3
  set S : Finset ℂ := Pc.roots.toFinset with hS
  have hmem : ∀ γ : ℂ, γ ∈ S ↔ aeval γ P = 0 := fun γ => by
    rw [hS, Multiset.mem_toFinset, mem_roots hPc0, IsRoot.def, hPc, eval_map, aeval_def]
  have hcard : S.card = d := by
    rw [hS, Multiset.toFinset_card_of_nodup (nodup_roots hPcsep),
      IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have hαS : (α : ℂ) ∈ S := (hmem _).2 hαc
  have hder : ∀ γ ∈ S, aeval γ (derivative P) ≠ 0 := by
    intro γ hγ
    have h1 : Pc.eval γ = 0 := by
      rw [hPc, eval_map, ← aeval_def]
      exact (hmem γ).1 hγ
    have h2 := hPcsep.eval₂_derivative_ne_zero (f := RingHom.id ℂ) (x := γ) h1
    rwa [eval₂_id, hPc, derivative_map, eval_map, ← aeval_def] at h2
  -- expand the integer sequence over the roots
  set b : ℕ → ℂ := fun n => (term t α (n + N) : ℂ) with hb
  have hbrec : ∀ n, ∑ j ∈ Finset.range (d + 1), (P.coeff j : ℂ) * b (n + j) = 0 := by
    intro n
    have h1 := congrArg (fun z : ℤ => (z : ℂ)) (hrec (n + N) (by omega))
    push_cast at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hb]
    rw [show n + j + N = n + N + j by omega]
  obtain ⟨c, hc⟩ : ∃ c : ℂ → ℂ, ∀ n, b n = ∑ γ ∈ S, c γ * γ ^ n := by
    set v : Fin d → ℂ := fun i => (S.equivFinOfCardEq hcard).symm i with hv
    have hvinj : Function.Injective v := fun i j h =>
      (S.equivFinOfCardEq hcard).symm.injective (Subtype.ext h)
    have hdet : ((Matrix.vandermonde v).transpose).det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact Matrix.det_vandermonde_ne_zero_iff.2 hvinj
    set τ : Fin d → ℂ := ((Matrix.vandermonde v).transpose)⁻¹.mulVec (fun i => b i) with hτ
    have hsolve : ∀ i : Fin d, ∑ k, v k ^ (i : ℕ) * τ k = b i := by
      intro i
      have h1 : ((Matrix.vandermonde v).transpose).mulVec τ = fun i : Fin d => b i := by
        rw [hτ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
          Matrix.one_mulVec]
      exact congrFun h1 i
    set c : ℂ → ℂ := fun γ =>
      if h : γ ∈ S then τ (S.equivFinOfCardEq hcard ⟨γ, h⟩) else 0 with hcdef
    have hsum : ∀ n, ∑ γ ∈ S, c γ * γ ^ n = ∑ k, v k ^ n * τ k := by
      intro n
      rw [← Finset.sum_coe_sort S]
      refine Fintype.sum_equiv (S.equivFinOfCardEq hcard) _ _ fun γ => ?_
      simp only [hcdef, hv, Equiv.symm_apply_apply, γ.2, dite_eq_left, mul_comm]
    refine ⟨c, fun n => ?_⟩
    set e : ℕ → ℂ := fun n => ∑ γ ∈ S, c γ * γ ^ n with he
    have herec : ∀ n, ∑ j ∈ Finset.range (d + 1), (P.coeff j : ℂ) * e (n + j) = 0 := by
      intro n
      simp only [he, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun γ hγ => ?_
      have h1 : aeval γ P = 0 := (hmem γ).1 hγ
      rw [aeval_eq_sum_range, ← hd] at h1
      simp only [zsmul_eq_mul] at h1
      have h2 : ∑ j ∈ Finset.range (d + 1), (P.coeff j : ℂ) * (c γ * γ ^ (n + j))
          = c γ * γ ^ n * ∑ j ∈ Finset.range (d + 1), (P.coeff j : ℂ) * γ ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_add]
        ring
      rw [h2, h1, mul_zero]
    change b n = e n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < d
      · change b n = ∑ γ ∈ S, c γ * γ ^ n
        rw [hsum]
        exact (hsolve ⟨n, hn⟩).symm
      have h1 := hbrec (n - d)
      have h2 := herec (n - d)
      rw [Finset.sum_range_succ, show n - d + d = n by omega] at h1 h2
      have h3 : ∑ j ∈ Finset.range d, (P.coeff j : ℂ) * b (n - d + j)
          = ∑ j ∈ Finset.range d, (P.coeff j : ℂ) * e (n - d + j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [ih (n - d + j) (by omega)]
      have h4 : (P.coeff d : ℂ) ≠ 0 := by
        have : P.coeff d ≠ 0 := by
          rw [hd]
          exact leadingCoeff_ne_zero.2 hP0
        exact_mod_cast this
      refine mul_left_cancel₀ h4 ?_
      linear_combination h1 - h2 - h3
  have hbiso : ∀ n, ∀ x ∈ S, iso P b n x = c x * x ^ n * aeval x (derivative P) :=
    fun n x hx => iso_exp P (fun γ hγ => (hmem γ).1 hγ) c hc hx n
  -- every coefficient is nonzero
  have hb0 : b 0 ≠ 0 := by
    simp only [hb, zero_add, ne_eq, Nat.cast_eq_zero]
    omega
  have hcne : ∀ γ ∈ S, c γ ≠ 0 := by
    intro γ₀ hγ₀ hc0
    set T : ℚ[X] := ∑ k ∈ Finset.range (d + 1),
      C (P.coeff k : ℚ) * ∑ j ∈ Finset.range k, X ^ (k - 1 - j) * C (term t α (j + N) : ℚ)
      with hT
    have hTiso : ∀ x : ℂ, aeval x T = iso P b 0 x := by
      intro x
      simp [hT, iso, hb, ← hd]
    have hTdeg : T.natDegree < d := by
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := d - 1) fun k hk => ?_)
        (by omega)
      refine le_trans (natDegree_C_mul_le _ _) (natDegree_sum_le_of_forall_le _ _ fun j _ => ?_)
      refine le_trans (natDegree_mul_C_le _ _) ?_
      rw [natDegree_X_pow]
      rw [Finset.mem_range] at hk
      omega
    have hT0 : T = 0 := by
      have h1 : aeval γ₀ T = 0 := by
        rw [hTiso, hbiso 0 γ₀ hγ₀, hc0, zero_mul, zero_mul]
      have h2 : aeval γ₀ Pq = 0 := by
        rw [hPq, aeval_map_algebraMap]
        exact (hmem γ₀).1 hγ₀
      have h3 := minpoly.eq_of_irreducible hPqi h2
      have h4 : minpoly ℚ γ₀ ∣ T := minpoly.dvd ℚ γ₀ h1
      rw [← h3] at h4
      have h5 : Pq ∣ T := (dvd_mul_right _ _).trans h4
      by_contra h6
      have h7 := natDegree_le_of_dvd h5 h6
      rw [hPq, natDegree_map_eq_of_injective (RingHom.injective_int _), ← hd] at h7
      omega
    apply hb0
    rw [hc]
    refine Finset.sum_eq_zero fun γ hγ => ?_
    have h1 := hbiso 0 γ hγ
    rw [← hTiso, hT0, map_zero, pow_zero, mul_one] at h1
    rw [(mul_eq_zero.1 h1.symm).resolve_right (hder γ hγ), zero_mul]
  -- the base is an algebraic integer
  have hint : IsIntegral ℤ (α : ℂ) := by
    set s : ℕ → ℂ := fun n => iso P b n α with hs
    set W : Submodule ℤ ℂ := Submodule.span ℤ (Set.range s) with hW
    have hstep : ∀ n, (α : ℂ) * s n = s (n + 1) := by
      intro n
      simp only [hs]
      rw [hbiso n _ hαS, hbiso (n + 1) _ hαS, pow_succ]
      ring
    set q : ℕ → ℂ := fun j => ∑ k ∈ Finset.range (d + 1),
      if j < k then (P.coeff k : ℂ) * (α : ℂ) ^ (k - 1 - j) else 0 with hq
    have hsq : ∀ n, s n = ∑ j ∈ Finset.range d, (term t α (n + j + N) : ℤ) • q j := by
      intro n
      simp only [hs, iso, hq, ← hd, Finset.smul_sum, zsmul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.range d)]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have h1 : ∑ j ∈ Finset.range d, ((term t α (n + j + N) : ℤ) : ℂ) *
            (if j < k then (P.coeff k : ℂ) * (α : ℂ) ^ (k - 1 - j) else 0)
          = ∑ j ∈ Finset.range k, ((term t α (n + j + N) : ℤ) : ℂ) *
            (if j < k then (P.coeff k : ℂ) * (α : ℂ) ^ (k - 1 - j) else 0) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
        rw [Finset.mem_range] at hj
        rw [ite_eq_right hj, mul_zero]
      rw [h1]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ite_eq_left (Finset.mem_range.1 hj)]
      simp only [hb, Int.cast_natCast]
      ring
    have hWfg : W.FG := by
      set W' : Submodule ℤ ℂ := Submodule.span ℤ ((Finset.range d).image q : Set ℂ) with hW'
      have hle : W ≤ W' := by
        rw [hW, Submodule.span_le]
        rintro _ ⟨n, rfl⟩
        rw [hsq]
        refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact Finset.mem_coe.2 (Finset.mem_image_of_mem q hj)
      have : Module.Finite ℤ W' := Module.Finite.span_of_finite ℤ (Finset.finite_toSet _)
      have h1 : (W.comap W'.subtype).FG := IsNoetherian.noetherian _
      have h2 := h1.map W'.subtype
      rwa [Submodule.map_comap_subtype, inf_eq_right.2 hle] at h2
    have hW0 : W ≠ ⊥ := by
      intro h
      have h1 : s 0 ∈ W := Submodule.subset_span ⟨0, rfl⟩
      rw [h, Submodule.mem_bot] at h1
      simp only [hs] at h1
      rw [hbiso 0 _ hαS, pow_zero, mul_one] at h1
      exact mul_ne_zero (hcne _ hαS) (hder _ hαS) h1
    refine isIntegral_of_smul_mem_submodule W hW0 hWfg (α : ℂ) fun y hy => ?_
    rw [smul_eq_mul]
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n, rfl⟩ := hy
      rw [hstep]
      exact Submodule.subset_span ⟨n + 1, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add]
      exact W.add_mem hx hy
    | smul m x _ hx =>
      rw [mul_smul_comm]
      exact W.smul_mem m hx
  have hintR : IsIntegral ℤ α :=
    isIntegral_algebraMap_iff.1 hint
  set Q : ℤ[X] := minpoly ℤ α with hQ
  have hQm : Q.Monic := minpoly.monic hintR
  have hQi : Irreducible Q := minpoly.irreducible hintR
  have hPQ : Associated Q P :=
    hQi.associated_of_dvd hP (minpoly.isIntegrallyClosed_dvd hintR hroot)
  have hroots : ∀ γ : ℂ, aeval γ Q = 0 ↔ aeval γ P = 0 := by
    intro γ
    obtain ⟨u, hu⟩ := hPQ
    have h1 : aeval γ (u : ℤ[X]) ≠ 0 := (u.isUnit.map (aeval γ)).ne_zero
    rw [← hu, map_mul, mul_eq_zero, or_iff_left h1]
  -- the rounding errors
  set ε : ℕ → ℝ := fun n => t * α ^ (n + N + 1) - term t α (n + N) with hε
  have hε0 : ∀ n, 0 ≤ ε n ∧ ε n ≤ 1 := by
    intro n
    have h := term_bounds ht hα0.le (n + N)
    simp only [hε]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  set e : ℂ → ℂ := fun γ => (if γ = α then (t : ℂ) * α ^ (N + 1) else 0) - c γ with he
  have hεe : ∀ n, (ε n : ℂ) = ∑ γ ∈ S, e γ * γ ^ n := by
    intro n
    simp only [he, sub_mul, Finset.sum_sub_distrib, ← hc, ite_mul, zero_mul,
      Finset.sum_ite_eq', hαS, ite_true, hε, hb]
    push_cast
    rw [show n + N + 1 = N + 1 + n by omega, pow_add]
    ring
  have heiso : ∀ n, ∀ x ∈ S,
      iso P (fun n => (ε n : ℂ)) n x = e x * x ^ n * aeval x (derivative P) :=
    fun n x hx => iso_exp P (fun γ hγ => (hmem γ).1 hγ) e hεe hx n
  have hbound : ∀ x : ℂ, ∃ K : ℝ, ∀ n,
      ‖iso P (fun n => (ε n : ℂ)) n x‖ ≤ K * ∑ j ∈ Finset.range d, ε (n + j) := by
    intro x
    refine ⟨∑ k ∈ Finset.range (d + 1), ‖(P.coeff k : ℂ)‖ * ∑ j ∈ Finset.range k,
      ‖x‖ ^ (k - 1 - j), fun n => ?_⟩
    unfold iso
    rw [← hd, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hε0 _).1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mem_range] at hj hk
    exact Finset.single_le_sum (f := fun j => ε (n + j)) (fun i _ => (hε0 _).1)
      (Finset.mem_range.2 (by omega))
  have heα : e α = 0 := by
    by_contra h
    obtain ⟨K, hK⟩ := hbound α
    have h1 : ∀ n, ‖e α‖ * α ^ n * ‖aeval (α : ℂ) (derivative P)‖ ≤ |K| * d := by
      intro n
      have h2 := hK n
      rw [heiso n _ hαS, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hα0.le] at h2
      refine h2.trans ?_
      have h3 : ∑ j ∈ Finset.range d, ε (n + j) ≤ d := by
        refine (Finset.sum_le_sum fun j _ => (hε0 (n + j)).2).trans ?_
        simp
      exact mul_le_mul (le_abs_self _) h3 (Finset.sum_nonneg fun _ _ => (hε0 _).1) (abs_nonneg _)
    have h4 : Tendsto (fun n => ‖e α‖ * α ^ n * ‖aeval (α : ℂ) (derivative P)‖) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt hα).const_mul_atTop (norm_pos_iff.2 h)).atTop_mul_const
        (norm_pos_iff.2 (hder _ hαS))
    obtain ⟨n, hn⟩ := (h4.eventually_gt_atTop (|K| * d)).exists
    exact absurd (h1 n) (not_le.2 hn)
  have hec : ∀ γ ∈ S, γ ≠ α → e γ ≠ 0 := by
    intro γ hγ hne
    simp only [he, ite_eq_right hne, zero_sub, ne_eq, neg_eq_zero]
    exact hcne γ hγ
  have hle : ∀ γ ∈ S, γ ≠ α → ‖γ‖ ≤ 1 := by
    intro γ hγ hne
    by_contra hgt
    push Not at hgt
    obtain ⟨K, hK⟩ := hbound γ
    have h1 : ∀ n, ‖e γ‖ * ‖γ‖ ^ n * ‖aeval γ (derivative P)‖ ≤ |K| * d := by
      intro n
      have h2 := hK n
      rw [heiso n _ hγ, norm_mul, norm_mul, norm_pow] at h2
      refine h2.trans ?_
      have h3 : ∑ j ∈ Finset.range d, ε (n + j) ≤ d := by
        refine (Finset.sum_le_sum fun j _ => (hε0 (n + j)).2).trans ?_
        simp
      exact mul_le_mul (le_abs_self _) h3 (Finset.sum_nonneg fun _ _ => (hε0 _).1) (abs_nonneg _)
    have h4 : Tendsto (fun n => ‖e γ‖ * ‖γ‖ ^ n * ‖aeval γ (derivative P)‖) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt hgt).const_mul_atTop
        (norm_pos_iff.2 (hec γ hγ hne))).atTop_mul_const (norm_pos_iff.2 (hder _ hγ))
    obtain ⟨n, hn⟩ := (h4.eventually_gt_atTop (|K| * d)).exists
    exact absurd (h1 n) (not_le.2 hn)
  -- `1` is not a conjugate
  have hne1 : ∀ γ ∈ S, γ ≠ 1 := by
    intro γ hγ h
    subst h
    have h1 : aeval (1 : ℂ) Q = 0 := (hroots _).2 ((hmem _).1 hγ)
    have h2 : Q.eval 1 = 0 := by
      have h3 := aeval_algebraMap_apply ℂ (1 : ℤ) Q
      rw [map_one, h1] at h3
      have h4 : ((aeval (1 : ℤ) Q : ℤ) : ℂ) = 0 := by
        rw [← eq_intCast (algebraMap ℤ ℂ)]
        exact h3.symm
      rw [coe_aeval_eq_eval] at h4
      exact_mod_cast h4
    have h3 : (X - C 1 : ℤ[X]) ∣ Q := dvd_iff_isRoot.2 h2
    have h4 := (irreducible_X_sub_C (1 : ℤ)).associated_of_dvd hQi h3
    have h5 : X - C 1 = Q := eq_of_monic_of_associated (monic_X_sub_C _) hQm h4
    have h6 : aeval α Q = 0 := minpoly.aeval ℤ α
    rw [← h5, map_sub, aeval_X, aeval_C, map_one, sub_eq_zero] at h6
    linarith
  -- hence the errors are summable and tend to zero
  have hεsum : Summable ε := by
    refine summable_of_sum_range_le (c := ∑ γ ∈ S.erase (α : ℂ), ‖e γ‖ * (2 / ‖γ - 1‖))
      (fun n => (hε0 n).1) fun M => ?_
    have h1 : ((∑ n ∈ Finset.range M, ε n : ℝ) : ℂ)
        = ∑ γ ∈ S.erase (α : ℂ), e γ * ∑ n ∈ Finset.range M, γ ^ n := by
      push_cast
      simp_rw [hεe, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine (Finset.sum_erase _ ?_).symm
      simp [heα]
    have h2 : ∑ n ∈ Finset.range M, ε n = ‖((∑ n ∈ Finset.range M, ε n : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun n _ => (hε0 n).1)]
    rw [h2, h1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ hγ => ?_)
    rw [Finset.mem_erase] at hγ
    rw [norm_mul, geom_sum_eq (hne1 γ hγ.2), norm_div]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    have : ‖γ‖ ^ M ≤ 1 := pow_le_one₀ (norm_nonneg _) (hle γ hγ.2 hγ.1)
    rw [norm_pow, norm_one]
    linarith
  have hεlim : Tendsto (fun n => ∑ j ∈ Finset.range d, ε (n + j)) atTop (𝓝 0) := by
    have h1 := tendsto_finsetSum (Finset.range d) fun j (_ : j ∈ Finset.range d) =>
      hεsum.tendsto_atTop_zero.comp (tendsto_add_atTop_nat j)
    simpa using h1
  have hsmall : ∀ γ : ℂ, aeval γ Q = 0 → γ ≠ α → ‖γ‖ < 1 := by
    intro γ h1 hne
    have hγ : γ ∈ S := (hmem _).2 ((hroots _).1 h1)
    refine lt_of_le_of_ne (hle γ hγ hne) fun h => ?_
    obtain ⟨K, hK⟩ := hbound γ
    have h2 : ∀ n, ‖e γ‖ * ‖aeval γ (derivative P)‖
        ≤ K * ∑ j ∈ Finset.range d, ε (n + j) := by
      intro n
      have h3 := hK n
      rwa [heiso n _ hγ, norm_mul, norm_mul, norm_pow, h, one_pow, mul_one] at h3
    have h3 := ge_of_tendsto' (hεlim.const_mul K) h2
    rw [mul_zero] at h3
    exact absurd h3 (not_le.2 (mul_pos (norm_pos_iff.2 (hec γ hγ hne))
      (norm_pos_iff.2 (hder γ hγ))))
  exact no_small_pisot hQm hQi hα hρ (minpoly.aeval ℤ α) hsmall

/-- **The spectrum at an algebraic base** is `lcm (1, …, D)`-torsion. -/
theorem spectrum_torsion {P : ℤ[X]} (hP : Irreducible P) {α t : ℝ} (hα : 1 < α)
    (hρ : α ^ 3 < α + 1) (ht : 0 < t) (hroot : aeval α P = 0) :
    ∀ θ, InSpec 1 (term t α) Set.univ θ → modulus P • θ = 0 := by
  classical
  intro θ hθ
  have hα0 : 0 < α := by linarith
  set d := P.natDegree with hd
  set R : ℕ → ℤ := fun n => ∑ j ∈ Finset.range (d + 1), P.coeff j * (term t α (n + j) : ℤ)
    with hR
  set pos := ∑ j ∈ Finset.range (d + 1), (P.coeff j).toNat with hpos
  set neg := ∑ j ∈ Finset.range (d + 1), (-P.coeff j).toNat with hneg
  set u : ℕ → ℝ := fun n => t * α ^ (n + 1) - term t α n with hu
  have hu0 : ∀ n, 0 ≤ u n ∧ u n < 1 := by
    intro n
    have h := term_bounds ht hα0.le n
    simp only [hu]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hPsum : ∑ j ∈ Finset.range (d + 1), (P.coeff j : ℝ) * α ^ j = 0 := by
    rw [aeval_eq_sum_range] at hroot
    simpa [zsmul_eq_mul] using hroot
  have hlead : P.coeff d ≠ 0 := leadingCoeff_ne_zero.2 hP.ne_zero
  -- both signs occur
  have hsigns : (∃ j ∈ Finset.range (d + 1), 0 < P.coeff j) ∧
      ∃ j ∈ Finset.range (d + 1), P.coeff j < 0 := by
    have hdm : d ∈ Finset.range (d + 1) := Finset.mem_range.2 (Nat.lt_succ_self d)
    constructor
    · by_contra h
      push Not at h
      have h1 : ∑ j ∈ Finset.range (d + 1), (P.coeff j : ℝ) * α ^ j < 0 := by
        refine Finset.sum_neg' (fun j hj => ?_) ⟨d, hdm, ?_⟩
        · have : (P.coeff j : ℝ) ≤ 0 := by exact_mod_cast h j hj
          exact mul_nonpos_of_nonpos_of_nonneg this (by positivity)
        · have : (P.coeff d : ℝ) < 0 := by exact_mod_cast lt_of_le_of_ne (h d hdm) hlead
          exact mul_neg_of_neg_of_pos this (by positivity)
      linarith
    · by_contra h
      push Not at h
      have h1 : 0 < ∑ j ∈ Finset.range (d + 1), (P.coeff j : ℝ) * α ^ j := by
        refine Finset.sum_pos' (fun j hj => ?_) ⟨d, hdm, ?_⟩
        · have : (0 : ℝ) ≤ P.coeff j := by exact_mod_cast h j hj
          positivity
        · have : (0 : ℝ) < P.coeff d := by exact_mod_cast lt_of_le_of_ne (h d hdm) hlead.symm
          positivity
      linarith
  have hRu : ∀ n, (R n : ℝ) = -∑ j ∈ Finset.range (d + 1), (P.coeff j : ℝ) * u (n + j) := by
    intro n
    have h1 : ∑ j ∈ Finset.range (d + 1), (P.coeff j : ℝ) * (t * α ^ (n + j + 1)) = 0 := by
      have h2 : ∑ j ∈ Finset.range (d + 1), (P.coeff j : ℝ) * (t * α ^ (n + j + 1))
          = t * α ^ (n + 1) * ∑ j ∈ Finset.range (d + 1), (P.coeff j : ℝ) * α ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show n + j + 1 = n + 1 + j by omega, pow_add]
        ring
      rw [h2, hPsum, mul_zero]
    simp only [hR, hu, mul_sub, Finset.sum_sub_distrib, h1, zero_sub, neg_neg]
    push_cast
    rfl
  have hcoef : ∀ j, ((P.coeff j).toNat : ℝ) - ((-P.coeff j).toNat : ℝ) = P.coeff j := by
    intro j
    have h := Int.toNat_sub_toNat_neg (P.coeff j)
    exact_mod_cast h
  have hRbound : ∀ n, (R n).natAbs ≤ height P := by
    intro n
    have h1 : ∑ j ∈ Finset.range (d + 1), (P.coeff j : ℝ) * u (n + j) < pos := by
      rw [hpos]
      push_cast
      obtain ⟨j, hj, hjpos⟩ := hsigns.1
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, hj, ?_⟩
      · rw [← hcoef i]
        have := hu0 (n + i)
        nlinarith [Nat.cast_nonneg (α := ℝ) (P.coeff i).toNat,
          Nat.cast_nonneg (α := ℝ) (-P.coeff i).toNat]
      · have h2 : (-P.coeff j).toNat = 0 := by omega
        have h3 : (0 : ℝ) < (P.coeff j).toNat := by exact_mod_cast (show 0 < (P.coeff j).toNat by omega)
        rw [← hcoef j, h2, Nat.cast_zero, sub_zero]
        have := hu0 (n + j)
        nlinarith
    have h2 : -(neg : ℝ) < ∑ j ∈ Finset.range (d + 1), (P.coeff j : ℝ) * u (n + j) := by
      rw [hneg]
      push_cast
      rw [← Finset.sum_neg_distrib]
      obtain ⟨j, hj, hjneg⟩ := hsigns.2
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, hj, ?_⟩
      · rw [← hcoef i]
        have := hu0 (n + i)
        nlinarith [Nat.cast_nonneg (α := ℝ) (P.coeff i).toNat,
          Nat.cast_nonneg (α := ℝ) (-P.coeff i).toNat]
      · have h2 : (P.coeff j).toNat = 0 := by omega
        have h3 : (0 : ℝ) < (-P.coeff j).toNat := by
          exact_mod_cast (show 0 < (-P.coeff j).toNat by omega)
        rw [← hcoef j, h2, Nat.cast_zero, zero_sub]
        have := hu0 (n + j)
        nlinarith
    have h3 : (R n : ℝ) < neg := by rw [hRu]; linarith
    have h4 : -(pos : ℝ) < R n := by rw [hRu]; linarith
    have h5 : R n < (neg : ℤ) := by exact_mod_cast h3
    have h6 : -(pos : ℤ) < R n := by exact_mod_cast h4
    have h7 : height P = max pos neg - 1 := rfl
    omega
  by_cases hfreq : ∃ᶠ n in atTop, R n ≠ 0
  swap
  · rw [not_frequently] at hfreq
    simp only [ne_eq, not_not] at hfreq
    obtain ⟨r, hαr, -⟩ := exists_ratio hρ
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hfreq.and (term_eventually ht hα hαr))
    exact (no_recurrence hP hα hρ ht hroot N (hN N le_rfl).2.1
      fun n hn => (hN n hn).1).elim
  have : ∃ b : ℤ, b ≠ 0 ∧ b.natAbs ≤ height P ∧ ∃ᶠ n in atTop, R n = b := by
    by_contra h
    push Not at h
    apply hfreq
    have h1 : ∀ᶠ n in atTop, ∀ b ∈ Set.Icc (-(height P : ℤ)) (height P), b ≠ 0 → R n ≠ b := by
      rw [eventually_all_finite (Set.finite_Icc _ _)]
      intro b hb
      by_cases hb0 : b = 0
      · exact Eventually.of_forall fun n h => absurd hb0 h
      rw [Set.mem_Icc] at hb
      exact (h b hb0 (by omega)).mono fun n hn _ => hn
    refine h1.mono fun n hn => ?_
    rw [not_not]
    by_contra hne
    have := hRbound n
    exact hn (R n) (Set.mem_Icc.2 (by omega)) hne rfl
  obtain ⟨b, hb0, hbD, hb⟩ := this
  have hlim : Tendsto (fun n => ‖term t α n • θ‖) atTop (𝓝 0) := by
    have := Summable.tendsto_atTop_zero
      (f := Set.univ.indicator fun n => ‖term t α n • θ‖ ^ 1) hθ
    simpa using this
  have hRlim : Tendsto (fun n => ‖R n • θ‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∑ j ∈ Finset.range (d + 1),
        ‖P.coeff j‖ * ‖term t α (n + j) • θ‖) atTop (𝓝 0) := by
      have h2 := tendsto_finsetSum (Finset.range (d + 1)) fun j (_ : j ∈ Finset.range (d + 1)) =>
        (hlim.comp (tendsto_add_atTop_nat j)).const_mul ‖P.coeff j‖
      simpa using h2
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
    simp only [hR, Finset.sum_smul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [mul_smul, natCast_zsmul]
    exact norm_zsmul_le _ _
  have hbθ : b • θ = 0 := by
    rw [← norm_le_zero_iff]
    by_contra h
    push Not at h
    obtain ⟨n, hn1, hn2⟩ := (hb.and_eventually (hRlim.eventually_lt_const h)).exists
    rw [hn1] at hn2
    exact lt_irrefl _ hn2
  have hdvd : b.natAbs ∣ modulus P :=
    Finset.dvd_lcm (f := id) (Finset.mem_Icc.2 ⟨Int.natAbs_pos.2 hb0, hbD⟩)
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, mul_comm, mul_smul]
  have : b.natAbs • θ = 0 := by
    rcases Int.natAbs_eq b with h | h
    · rw [h, natCast_zsmul] at hbθ
      exact hbθ
    · rw [h, neg_smul, neg_eq_zero, natCast_zsmul] at hbθ
      exact hbθ
  rw [this, smul_zero]

end Erdos349
