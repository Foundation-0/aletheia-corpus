/- Reading edition
Shows entropy is subadditive over coordinates, bounds distances between sheared elements
under small disagreement probability via an entropy expression, and controls differences
of squared fibre interpolation norms.
-/

module

public import P.AuxiliaryBounds.S.ShearedFieldElementsAndErrorBound
public import P.AuxiliaryBounds.C.ConeSumGramAndDistanceBounds
public import P.PrimeCoordinates.T.TransportedProjectiveLinePairs

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality AuxiliaryTheory.CoordinateModels MetricCone LocalModels ZeroEstimates.Cone

section FiniteFamilies3
variable {σ Γ : Type} [Fintype σ] [DecidableEq σ]

theorem entropy_le_sum_marginals (F : SampleDomain → σ → Γ) (hF : ∀ α, Loc fun ω => F ω α) : H F ≤ ∑ α, H fun ω => F ω α := by
  have key : ∀ s : Finset σ, H (fun ω (x : s) => F ω x) ≤ ∑ α ∈ s, H fun ω => F ω α := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hc : Loc fun _ : SampleDomain => () := ⟨∅, fun _ _ _ => rfl⟩
      have h0 := entropy_le_fano_const hc ()
      have hpr : prob (fun _ : SampleDomain => () ≠ ()) = 0 := by simp [prob]
      rw [hpr] at h0
      simp only [Real.binEntropy_zero, zero_mul, add_zero] at h0
      have h1 : H (fun ω (x : (∅ : Finset σ)) => F ω x) ≤ H fun _ : SampleDomain => () :=
        entropy_le_of_measurable hc fun ω ω' _ => funext fun x => absurd x.2 (Finset.notMem_empty _)
      simpa using h1.trans h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hs : Loc fun ω (x : s) => F ω x := Loc.stack (Z := fun (x : s) ω => F ω x) fun x => hF x
      have hInsertDetermined : determinedBy (fun ω (x : (insert a s : Finset σ)) => F ω x)
          (pair2 (fun ω => F ω a) fun ω (x : s) => F ω x) := by
        intro ω ω' h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
        funext ⟨x, hx⟩
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact h1
        · exact congrFun h2 ⟨x, hx'⟩
      calc H (fun ω (x : (insert a s : Finset σ)) => F ω x)
          ≤ H (pair2 (fun ω => F ω a) fun ω (x : s) => F ω x) := entropy_le_of_measurable ((hF a).pair2 hs) hInsertDetermined
        _ ≤ H (fun ω => F ω a) + H (fun ω (x : s) => F ω x) := joint_entropy_le_add (hF a) hs
        _ ≤ _ := by linarith
  calc H F ≤ H (fun ω (x : (Finset.univ : Finset σ)) => F ω x) :=
        entropy_le_of_measurable (Loc.stack (Z := fun (x : (Finset.univ : Finset σ)) ω => F ω x) fun x => hF x)
          fun ω ω' h => funext fun α => congrFun h ⟨α, Finset.mem_univ α⟩
    _ ≤ _ := key _

theorem nondegenerate_shear5 {m : ℕ} [NeZero m] {i j : σ} (hij : i ≠ j) {E : σ → SampleDomain → ZMod m}
    (hE : Uniform2 fun ω α => E α ω) (s : ZMod m) : Uniform2 fun ω α => rowShear2 E i j s α ω := by
  let e : (σ → ZMod m) ≃ (σ → ZMod m) :=
    { toFun := fun x => Function.update x i (x i + s * x j)
      invFun := fun x => Function.update x i (x i - s * x j)
      left_inv := fun x => by
        funext α
        by_cases h : α = i
        · subst h; simp [Function.update_of_ne hij.symm]
        · simp [Function.update_of_ne h]
      right_inv := fun x => by
        funext α
        by_cases h : α = i
        · subst h; simp [Function.update_of_ne hij.symm]
        · simp [Function.update_of_ne h] }
  have h := nondegenerate_comp_equiv hE e
  convert h using 1
  funext ω α
  by_cases h : α = i
  · subst h; simp [e, rowShear2, Function.update_of_ne hij.symm]
  · simp [e, rowShear2, Function.update_of_ne h]

end FiniteFamilies3

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : AuxiliaryTheory.CoordinateModels.Scheme2 D)
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem sheared_element_dist_le_entropy {n : ℕ} (b : σ → ℕ → ℝ → ℝ≥0) (hb : ∀ α, IsDecreasingProfile n (b α)) {ϱ : ℝ≥0}
    (hGammaLe10 : ∀ α, ∀ μ ∈ admissibleInterval p, b α 0 μ ≤ ϱ) {i j : σ} (hij : i ≠ j) {E E'' : σ → SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 fun ω α => E α ω) (hNondegEDoublePrime : Uniform2 fun ω α => E'' α ω) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (h : ∀ (s : ZMod (p ^ n)) α, prob (fun ω => rowShear2 E i j s α ω ≠ rowShear2 E'' i j s α ω) ≤ ε)
    (s : ℤ) :
    dist (shearedFieldElement S n b E i j s) (shearedFieldElement S n b E'' i j s) ≤
      4 * ϱ * (√(Fintype.card σ) * entropyScale ε (n * Real.log p)) := by
  have h₁ := nondegenerate_shear5 hij hE (s : ZMod (p ^ n))
  have h₂ := nondegenerate_shear5 hij hNondegEDoublePrime (s : ZMod (p ^ n))
  refine (dist_cone_sum_le_entropy S hb hGammaLe10 h₁ h₂).trans ?_
  gcongr
  rw [entropyScale, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  have hloc : ∀ α, Loc fun ω => rowShear2 E i j (s : ZMod (p ^ n)) α ω -
      rowShear2 E'' i j (s : ZMod (p ^ n)) α ω := fun α =>
    (h₁.1.pair2 h₂.1).comp fun x : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) => x.1 α - x.2 α
  refine (entropy_le_sum_marginals _ hloc).trans ?_
  have hcard : Real.log (Fintype.card (ZMod (p ^ n))) = n * Real.log p := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have hNLogPNonneg : 0 ≤ (n : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  calc ∑ α, H (fun ω => rowShear2 E i j (s : ZMod (p ^ n)) α ω - rowShear2 E'' i j (s : ZMod (p ^ n)) α ω)
      ≤ ∑ _α : σ, (Real.binEntropy ε + ε * (n * Real.log p)) := by
        refine Finset.sum_le_sum fun α _ => ?_
        refine (entropy_le_fano_const (hloc α) 0).trans ?_
        have hq : prob (fun ω => rowShear2 E i j (s : ZMod (p ^ n)) α ω -
            rowShear2 E'' i j (s : ZMod (p ^ n)) α ω ≠ 0) ≤ ε := by
          simpa only [ne_eq, sub_eq_zero] using h (s : ZMod (p ^ n)) α
        have hDiffMeasureNonneg : 0 ≤ prob (fun ω => rowShear2 E i j (s : ZMod (p ^ n)) α ω -
            rowShear2 E'' i j (s : ZMod (p ^ n)) α ω ≠ 0) := by
          unfold prob; exact MeasureTheory.measureReal_nonneg
        rw [hcard]
        gcongr
        exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hDiffMeasureNonneg, by linarith⟩ ⟨hε, by linarith⟩ hq
    _ = Fintype.card σ * (Real.binEntropy ε + ε * (n * Real.log p)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem fibre_interp_norm_sq_sub_le {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) (z z' : OnePoint (ZMod p) → M.F)
    (r : OnePoint (ZMod p)) :
    norm2 (fibreInterp p N z r) ^ 2 - norm2 (fibreInterp p N z' r) ^ 2 ≤
      (∑ v ∈ N, dist (z v) (z' v)) * ∑ v ∈ N, (norm2 (z v) + norm2 (z' v)) := by
  have hd := ImportedGap.dist_fibre_interp_le_sum_dist N r (z := z) (z' := z')
  have hn : ∀ y : OnePoint (ZMod p) → M.F, norm2 (fibreInterp p N y r) ≤ ∑ v ∈ N, norm2 (y v) := fun y => by
    have h := ImportedGap.dist_fibre_interp_le_sum_dist N r (z := y) (z' := fun _ => 0)
    rw [ImportedGap.forty_sigma_le_two_hundred_sq] at h
    exact h
  have ha := hn z
  have hb := hn z'
  have h0 : 0 ≤ norm2 (fibreInterp p N z' r) := dist_nonneg
  have hFiberNormNonneg : 0 ≤ norm2 (fibreInterp p N z r) := dist_nonneg
  have hFiberNormSubLe : norm2 (fibreInterp p N z r) - norm2 (fibreInterp p N z' r) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
    have := dist_triangle (fibreInterp p N z r) (fibreInterp p N z' r) 0
    unfold norm2
    linarith
  rw [Finset.sum_add_distrib]
  have hD : 0 ≤ ∑ v ∈ N, dist (z v) (z' v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  nlinarith [mul_le_mul_of_nonneg_right hFiberNormSubLe (add_nonneg hFiberNormNonneg h0), mul_le_mul_of_nonneg_left (add_le_add ha hb) hD]

end ZeroEstimates
