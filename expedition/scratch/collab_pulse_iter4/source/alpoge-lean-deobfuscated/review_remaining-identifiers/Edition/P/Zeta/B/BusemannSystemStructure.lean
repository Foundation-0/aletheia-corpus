/- Reading edition
Defines a system of basepoints with a retraction map and Busemann-type functions, the
relative Busemann value and section mass defect, and the forward closure of a point under
admissible steps.
-/

module

public import P.Auxiliary.F.FiltrationConeAndOppositePairs
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
public import P.PrimeCoordinates.E.EvaluationTransferPenalizedEnergy

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates
open scoped NNReal

variable {𝔏 : Type*} [CompleteValuedLattice 𝔏] {X : Type*} [MetricSpace X]

def HasZeroFirstMoment (z : Filtration2 𝔏) : Prop := z.mean2 = 0

def IsBoundedStep2 (z : Filtration2 𝔏) : Prop := ∃ a, IsBoundedBy z a

structure BusemannSystem (𝔏 : Type*) [CompleteValuedLattice 𝔏] (X : Type*) [MetricSpace X] where
  Z : Set X
  baseSubmodule : Set X
  R : X → Filtration2 𝔏 → X
  b : Filtration2 𝔏 → X → ℝ
  hIndexSubset : baseSubmodule ⊆ Z
  hRMemZ : ∀ n ∈ baseSubmodule, ∀ z, HasZeroFirstMoment z → R n z ∈ Z
  hRMemIndex : ∀ n ∈ baseSubmodule, ∀ z, HasZeroFirstMoment z → ∀ a, IsBoundedBy z a → R n z ∈ baseSubmodule
  mapZero2 : ∀ n ∈ baseSubmodule, R n 0 = n
  hNonexpansiveRight : ∀ n ∈ baseSubmodule, ∀ z z', HasZeroFirstMoment z → HasZeroFirstMoment z' → dist (R n z) (R n z') ≤ dist z z'
  hNonexpansiveLeft : ∀ n ∈ baseSubmodule, ∀ n' ∈ baseSubmodule, ∀ z, HasZeroFirstMoment z → dist (R n z) (R n' z) ≤ dist n n'
  hDistREqNorm : ∀ n ∈ baseSubmodule, ∀ z, HasZeroFirstMoment z → dist (R n z) n = norm2 z
  hGramAddLe : ∀ n ∈ baseSubmodule, ∀ y z, HasZeroFirstMoment y → HasZeroFirstMoment z → b y n + pairing2 y z ≤ b y (R n z)
  cmp : ∀ n ∈ baseSubmodule, ∀ m ∈ Z, ∀ y, HasZeroFirstMoment y →
    dist m (R n y) ^ 2 ≤ dist m n ^ 2 + norm2 y ^ 2 - 2 * (b y m - b y n)
  mixed_difference_bound : ∀ m ∈ Z, ∀ m' ∈ Z, ∀ y y', HasZeroFirstMoment y → HasZeroFirstMoment y' →
    |(b y m - b y' m) - (b y m' - b y' m')| ≤ dist y y' * dist m m'
  b_zero : ∀ m ∈ Z, b 0 m = 0
  busemann_smul_shift : ∀ m ∈ Z, ∀ (ξ : ℝ≥0) y, HasZeroFirstMoment y → b (ξ • y) m = ξ * b y m
  concaveOnRay : ∀ n ∈ baseSubmodule, ∀ y z, HasZeroFirstMoment y → HasZeroFirstMoment z →
    ConcaveOn ℝ (Set.Ici 0) fun s : ℝ => b y (R n (s.toNNReal • z))

namespace BusemannSystem

variable (S : BusemannSystem 𝔏 X)

def busemannDifference (n : X) (y : Filtration2 𝔏) (m : X) : ℝ := S.b y m - S.b y n

def sectionMassDefect (n : X) (y z : Filtration2 𝔏) : ℝ := S.busemannDifference n y (S.R n z) - pairing2 y z

theorem isCentered_smul {z : Filtration2 𝔏} (hz : HasZeroFirstMoment z) (t : ℝ≥0) : HasZeroFirstMoment (t • z) := by
  unfold HasZeroFirstMoment at *
  rw [Filtration2.degree_smul, hz, mul_zero]

theorem section_mass_defect_nonneg2 {n : X} (hn : n ∈ S.baseSubmodule) {y z : Filtration2 𝔏} (hy : HasZeroFirstMoment y) (hz : HasZeroFirstMoment z) :
    0 ≤ S.sectionMassDefect n y z := by
  have := S.hGramAddLe n hn y z hy hz
  unfold sectionMassDefect busemannDifference
  linarith

theorem section_mass_defect_smul_mono {n : X} (hn : n ∈ S.baseSubmodule) {y z : Filtration2 𝔏} (hy : HasZeroFirstMoment y) (hz : HasZeroFirstMoment z)
    {s t : ℝ≥0} (hst : s ≤ t) : S.sectionMassDefect n y (s • z) ≤ S.sectionMassDefect n y (t • z) := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun u : ℝ => S.b y (S.R n (u.toNNReal • z)) := ⟨_, rfl⟩
  have hConcaveOn : ConcaveOn ℝ (Set.Ici 0) f := hf ▸ S.concaveOnRay n hn y z hy hz
  have hD : ∀ u : ℝ≥0, S.sectionMassDefect n y (u • z) = f u - S.b y n - u * pairing2 y z := by
    intro u
    rw [hf]
    simp only [sectionMassDefect, busemannDifference, inner_smul_right2, Real.toNNReal_coe]
  have hpos : ∀ u : ℝ≥0, 0 ≤ f u - S.b y n - u * pairing2 y z := fun u =>
    hD u ▸ S.section_mass_defect_nonneg2 hn hy (isCentered_smul hz u)
  rw [hD s, hD t]
  rcases eq_or_lt_of_le hst with h | h
  · rw [h]
  have hst' : (s : ℝ) < t := h
  by_contra hlt
  push_neg at hlt
  have he0 : 0 < (f s - S.b y n - s * pairing2 y z) - (f t - S.b y n - t * pairing2 y z) := by linarith
  have hDs := hpos s
  obtain ⟨T, hTNonneg, htLtT, hETBound⟩ : ∃ T : ℝ, 0 ≤ T ∧ (t : ℝ) < T ∧
      ((t : ℝ) - s) * (f s - S.b y n - s * pairing2 y z) <
        (T - s) * ((f s - S.b y n - s * pairing2 y z) - (f t - S.b y n - t * pairing2 y z)) := by
    set gapAtS := f s - S.b y n - s * pairing2 y z
    set e := (f s - S.b y n - s * pairing2 y z) - (f t - S.b y n - t * pairing2 y z)
    have hX : 0 ≤ ((t : ℝ) - s) * gapAtS / e := div_nonneg (mul_nonneg (by linarith) hDs) he0.le
    have hXe : ((t : ℝ) - s) * gapAtS / e * e = ((t : ℝ) - s) * gapAtS := div_mul_cancel₀ _ he0.ne'
    have hpe : 0 < ((t : ℝ) - s) * e := mul_pos (by linarith) he0
    refine ⟨t + ((t : ℝ) - s) * gapAtS / e + 1, by positivity, by linarith, ?_⟩
    nlinarith
  have hTs : 0 < T - s := by linarith
  have hTSubSNeZero : T - s ≠ 0 := hTs.ne'
  have key := hConcaveOn.2 (Set.mem_Ici.mpr (NNReal.coe_nonneg s)) (Set.mem_Ici.mpr hTNonneg)
    (div_nonneg (by linarith : (0 : ℝ) ≤ T - t) hTs.le)
    (div_nonneg (by linarith : (0 : ℝ) ≤ t - s) hTs.le)
    (by rw [← add_div, div_eq_one_iff_eq hTSubSNeZero]; ring :
      (T - t) / (T - s) + (t - s) / (T - s) = 1)
  have hmid : (T - t) / (T - s) * (s : ℝ) + (t - s) / (T - s) * T = t := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hTSubSNeZero]
    ring
  simp only [smul_eq_mul] at key
  replace key := key.trans_eq (congrArg f hmid)
  have hConcavityIneq : (T - t) * f s + (t - s) * f T ≤ (T - s) * f t := by
    have h1 := mul_le_mul_of_nonneg_left key hTs.le
    have h2 : (T - s) * ((T - t) / (T - s) * f s + (t - s) / (T - s) * f T) =
        (T - t) * f s + (t - s) * f T := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, mul_div_assoc']
      rw [mul_div_cancel_left₀ _ hTSubSNeZero]
    linarith
  have hAffineLeFT : S.b y n + T * pairing2 y z ≤ f T := by
    have := hpos T.toNNReal
    rw [Real.coe_toNNReal _ hTNonneg] at this
    linarith
  have hScaledAffineLe := mul_le_mul_of_nonneg_left hAffineLeFT (by linarith : (0 : ℝ) ≤ t - s)
  nlinarith

def reachableWithin (IsAdmissibleExtension : Set (Filtration2 𝔏)) (n : X) : ℕ → Set X
  | 0 => {n}
  | k + 1 => reachableWithin IsAdmissibleExtension n k ∪ {m | ∃ n' ∈ reachableWithin IsAdmissibleExtension n k, ∃ z ∈ IsAdmissibleExtension, m = S.R n' z}

theorem forwardClosure_subset_basepoints {IsAdmissibleExtension : Set (Filtration2 𝔏)} (hBounds7 : ∀ z ∈ IsAdmissibleExtension, HasZeroFirstMoment z ∧ IsBoundedStep2 z)
    {n : X} (hn : n ∈ S.baseSubmodule) (k : ℕ) : S.reachableWithin IsAdmissibleExtension n k ⊆ S.baseSubmodule := by
  induction k with
  | zero => simpa [reachableWithin] using hn
  | succ k ih =>
    rintro m (hm | ⟨n', hn', z, hz, rfl⟩)
    · exact ih hm
    · obtain ⟨hc, a, ha⟩ := hBounds7 z hz
      exact S.hRMemIndex n' (ih hn') z hc a ha

end BusemannSystem

end ZetaTheory.ScalarExtensionEquiv
