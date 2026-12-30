import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.LocalTaylorMaps

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.ZeroEstimateCount

open MvPowerSeries IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z IsogenyEstimate.TranscendenceArgument.CommutingDerivationTaylor IsogenyEstimate.TranscendenceArgument.MinimalPrimeChain

noncomputable section

def mon (a b : Fin 4 → ℕ) : Pol := ∏ i, xv i ^ a i * yv i ^ b i

def okw (J : Finset (Fin 4)) (K : ℕ) (a b : Fin 4 → ℕ) : Prop :=
  (∀ i, i ∉ J → a i = 0 ∧ b i = 0) ∧ ∀ i, 2 * a i + 3 * b i ≤ K

def MonomialFiltration (J : Finset (Fin 4)) (K : ℕ) : Submodule ℂ Pol :=
  Submodule.span ℂ {q | ∃ a b, okw J K a b ∧ q = mon a b}

theorem mon_add (a b a' b' : Fin 4 → ℕ) : mon (a + a') (b + b') = mon a b * mon a' b' := by
  rw [mon, mon, mon, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, pow_add]
  ring

theorem mon_zero : mon 0 0 = 1 := by
  simp [mon]

theorem mon_single (i : Fin 4) (a b : ℕ) :
    mon (Pi.single i a) (Pi.single i b) = xv i ^ a * yv i ^ b := by
  rw [mon, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem mon_mem {J : Finset (Fin 4)} {K : ℕ} {a b : Fin 4 → ℕ} (h : okw J K a b) :
    mon a b ∈ MonomialFiltration J K :=
  Submodule.subset_span ⟨a, b, h, rfl⟩

theorem monotone_Om (J : Finset (Fin 4)) : Monotone (MonomialFiltration J) := by
  intro K K' hK
  refine Submodule.span_mono ?_
  rintro q ⟨a, b, ⟨h1, h2⟩, rfl⟩
  exact ⟨a, b, ⟨h1, fun i => (h2 i).trans hK⟩, rfl⟩

theorem mul_mem_monomialFiltration (J : Finset (Fin 4)) (K K' : ℕ) (x y : Pol) (hx : x ∈ MonomialFiltration J K) (hy : y ∈ MonomialFiltration J K') :
    x * y ∈ MonomialFiltration J (K + K') := by
  have h := Submodule.mul_mem_mul hx hy
  rw [MonomialFiltration, MonomialFiltration, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro z ⟨x', ⟨a, b, ⟨ha1, ha2⟩, rfl⟩, y', ⟨a', b', ⟨hb1, hb2⟩, rfl⟩, rfl⟩
  refine ⟨a + a', b + b', ⟨fun i hi => ?_, fun i => ?_⟩, (mon_add a b a' b').symm⟩
  · simp [(ha1 i hi).1, (ha1 i hi).2, (hb1 i hi).1, (hb1 i hi).2]
  · have := ha2 i
    have := hb2 i
    simp only [Pi.add_apply]
    omega

theorem one_mem_monomialFiltration (J : Finset (Fin 4)) : (1 : Pol) ∈ MonomialFiltration J 0 := by
  rw [← mon_zero]
  exact mon_mem ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => by simp⟩

theorem C_mem_monomialFiltration (J : Finset (Fin 4)) (K : ℕ) (c : ℂ) : MvPolynomial.C c ∈ MonomialFiltration J K := by
  have : MvPolynomial.C c = c • (1 : Pol) := by
    rw [MvPolynomial.smul_eq_C_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (monotone_Om J (Nat.zero_le K) (one_mem_monomialFiltration J))

theorem xv_mem_Om_two (J : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ J) : xv i ∈ MonomialFiltration J 2 := by
  have := mon_single i 1 0
  rw [pow_one, pow_zero, mul_one] at this
  rw [← this]
  refine mon_mem ⟨fun j hj => ?_, fun j => ?_⟩
  · have : j ≠ i := fun h => hj (h ▸ hi)
    simp [this]
  · by_cases h : j = i
    · subst h; simp
    · simp [h]

theorem yv_mem_Om_three (J : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ J) : yv i ∈ MonomialFiltration J 3 := by
  have := mon_single i 0 1
  rw [pow_one, pow_zero, one_mul] at this
  rw [← this]
  refine mon_mem ⟨fun j hj => ?_, fun j => ?_⟩
  · have : j ≠ i := fun h => hj (h ▸ hi)
    simp [this]
  · by_cases h : j = i
    · subst h; simp
    · simp [h]

theorem pow_mem_monomialFiltration (J : Finset (Fin 4)) (K : ℕ) (x : Pol) (hx : x ∈ MonomialFiltration J K) :
    ∀ n : ℕ, x ^ n ∈ MonomialFiltration J (K * n)
  | 0 => by simpa using one_mem_monomialFiltration J
  | n + 1 => by
    rw [pow_succ, show K * (n + 1) = K * n + K by ring]
    exact mul_mem_monomialFiltration J _ _ _ _ (pow_mem_monomialFiltration J K x hx n) hx

theorem prod_mem_monomialFiltration {α : Type} [DecidableEq α] (J : Finset (Fin 4)) (K : ℕ) (s : Finset α)
    (f : α → Pol) (hf : ∀ j ∈ s, f j ∈ MonomialFiltration J K) : ∏ j ∈ s, f j ∈ MonomialFiltration J (K * s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_monomialFiltration J
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx,
      show K * (s.card + 1) = K + K * s.card by ring]
    exact mul_mem_monomialFiltration J _ _ _ _ (hf x (Finset.mem_insert_self x s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem mem_of_castAdd_mem_variables (J : Finset (Fin 4)) (i : Fin 4) (h : Fin.castAdd 4 i ∈ CoordinateVariables J) : i ∈ J := by
  obtain ⟨i', hi', h1 | h1⟩ := h
  · have : i = i' := by
      have := congrArg Fin.val h1
      simp at this
      exact Fin.ext this
    exact this ▸ hi'
  · have := congrArg Fin.val h1
    simp at this
    omega

theorem mem_of_natAdd_mem_variables (J : Finset (Fin 4)) (i : Fin 4) (h : Fin.natAdd 4 i ∈ CoordinateVariables J) : i ∈ J := by
  obtain ⟨i', hi', h1 | h1⟩ := h
  · have := congrArg Fin.val h1
    simp at this
    omega
  · have : i = i' := by
      have := congrArg Fin.val h1
      simp at this
      exact Fin.ext this
    exact this ▸ hi'

theorem monomial_eq_mon (v : Fin 8 →₀ ℕ) :
    MvPolynomial.monomial v (1 : ℂ) =
      mon (fun i => v (Fin.castAdd 4 i)) (fun i => v (Fin.natAdd 4 i)) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  show ∏ i : Fin (4 + 4), MvPolynomial.X i ^ v i = _
  rw [Fin.prod_univ_add, mon, Finset.prod_mul_distrib]
  rfl

theorem mem_monomialFiltration_of_totalDegree_le (J : Finset (Fin 4)) (d : ℕ) (b : Pol)
    (hb : b ∈ MvPolynomial.supported ℂ (CoordinateVariables J)) (hd : b.totalDegree ≤ d) : b ∈ MonomialFiltration J (3 * d) := by
  rw [MvPolynomial.as_sum b]
  refine Submodule.sum_mem _ fun v hv => ?_
  rw [show MvPolynomial.monomial v (b.coeff v) =
      b.coeff v • MvPolynomial.monomial v (1 : ℂ) by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
  refine Submodule.smul_mem _ _ ?_
  rw [monomial_eq_mon]
  have hvars : ∀ k, v k ≠ 0 → k ∈ CoordinateVariables J := by
    intro k hk
    have : k ∈ b.vars := MvPolynomial.mem_vars k |>.mpr ⟨v, hv, by simpa using hk⟩
    exact MvPolynomial.mem_supported.mp hb (by simpa using this)
  have hsum : ∀ i, v (Fin.castAdd 4 i) + v (Fin.natAdd 4 i) ≤ d := by
    intro i
    have h1 := MvPolynomial.le_totalDegree hv
    rw [Finsupp.sum_fintype _ _ (by simp)] at h1
    have hne : Fin.castAdd 4 i ≠ Fin.natAdd 4 i := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have h2 : v (Fin.castAdd 4 i) + v (Fin.natAdd 4 i) ≤ ∑ k, v k := by
      rw [← Finset.sum_pair hne]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  refine mon_mem ⟨fun i hi => ⟨?_, ?_⟩, fun i => ?_⟩
  · by_contra h
    exact hi (mem_of_castAdd_mem_variables J i (hvars _ h))
  · by_contra h
    exact hi (mem_of_natAdd_mem_variables J i (hvars _ h))
  · have := hsum i
    simp only
    omega

end

end IsogenyEstimate.TranscendenceArgument.ZeroEstimateCount
