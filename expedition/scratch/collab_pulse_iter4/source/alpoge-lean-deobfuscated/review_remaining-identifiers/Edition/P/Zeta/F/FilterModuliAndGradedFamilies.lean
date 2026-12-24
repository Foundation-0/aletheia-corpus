/- Reading edition
Defines filter environments, parameter bundles, level-indexed modular vector spaces, a
moduli dominance condition, bijective triangular shear and reversal maps, and projected
graded families.
-/

module

public import P.Zeta.F.FilterGridLiftsAndWindowWeights
public import P.Zeta.G.GradedFamilyProjection
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

structure ScaleBounds7 (c : ℕ) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) : Prop where
  width_params_exist : ScaleConditions2 c sc g
  hundred_le_lam : (g.β * sc.T) ^ c ≤ sc.G
  lambdaLe : sc.G ^ c ≤ sc.ω.Λ
  prime_power_scale_of_bounds : PrimePowerApproximation.isAdmissible2 sc

def uncurryFinset {κ m : ℕ} (E : Finset (Fin κ → Fin (m + 1) → ℤ)) : Finset (CoordIndex2 κ m → ℤ) :=
  E.map (Equiv.curry (Fin κ) (Fin (m + 1)) ℤ).symm.toEmbedding

abbrev ResidueBox {κ m : ℕ} (Q : Fin (m + 1) → ℕ) : Type := ∀ α : CoordIndex2 κ m, ZMod (Q α.2)

def isModuliDominated {m : ℕ} (K : ℝ) (Q : Fin (m + 1) → ℕ) : Prop :=
  ∀ i : Fin (m + 1), ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
    ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l * K ≤ Q i

def binomialShift {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (a : ℤ) (B : ResidueBox (κ := κ) Q) : ResidueBox (κ := κ) Q := fun α =>
  B α + (((∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => α.2 < l),
    ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * ((B (α.1, l)).val : ℤ)) : ℤ) : ZMod (Q α.2))

theorem binomial_shear_bijective {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (a : ℤ) :
    Function.Bijective (binomialShift (κ := κ) (Q := Q) a) := by
  have hS : ∀ (B B' : ResidueBox (κ := κ) Q) (α : CoordIndex2 κ m), (∀ β : CoordIndex2 κ m, α.2 < β.2 → B β = B' β) →
      binomialShift a B α - B α = binomialShift a B' α - B' α := by
    intro B B' α h
    simp only [binomialShift, add_sub_cancel_left]
    refine congrArg (fun z : ℤ => (z : ZMod (Q α.2))) (Finset.sum_congr rfl fun l hl => ?_)
    rw [h (α.1, l) (Finset.mem_filter.mp hl).2]
  have inj : Function.Injective (binomialShift (κ := κ) (Q := Q) a) := by
    intro B B' h
    have key : ∀ k : ℕ, ∀ α : CoordIndex2 κ m, m + 1 ≤ (α.2 : ℕ) + k → B α = B' α := by
      intro k
      induction k with
      | zero => intro α hα; have := α.2.isLt; omega
      | succ k ih =>
        intro α hα
        have e := hS B B' α fun β hβ => ih β (by have : (α.2 : ℕ) < β.2 := hβ; omega)
        rw [h] at e
        exact sub_right_injective e
    funext α
    exact key (m + 1) α (by omega)
  have surj : Function.Surjective (binomialShift (κ := κ) (Q := Q) a) := by
    intro C
    let T : ResidueBox (κ := κ) Q → ResidueBox (κ := κ) Q := fun B α => C α - (binomialShift a B α - B α)
    have hT : ∀ k : ℕ, ∀ α : CoordIndex2 κ m, m + 1 ≤ (α.2 : ℕ) + k →
        T^[k] (T 0) α = T^[k] (0 : ResidueBox (κ := κ) Q) α := by
      intro k
      induction k with
      | zero => intro α hα; have := α.2.isLt; omega
      | succ k ih =>
        intro α hα
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact congrArg (C α - ·) (hS (T^[k] (T 0)) (T^[k] 0) α fun β hβ =>
          ih β (by have : (α.2 : ℕ) < β.2 := hβ; omega))
    have hfix : T (T^[m + 1] 0) = T^[m + 1] 0 := by
      rw [(Function.iterate_succ_apply' T (m + 1) 0).symm.trans (Function.iterate_succ_apply T (m + 1) 0)]
      funext α
      exact hT (m + 1) α (by omega)
    obtain ⟨X, hX⟩ : ∃ X, T X = X := ⟨_, hfix⟩
    refine ⟨X, funext fun α => ?_⟩
    have h1 : C α - (binomialShift a X α - X α) = X α := congrFun hX α
    linear_combination -h1
  exact ⟨inj, surj⟩

def revModVector {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (B : ResidueBox (κ := κ) Q) : ∀ α : CoordIndex2 κ m, ZMod (Q (Fin.rev α.2)) :=
  fun α => B (α.1, Fin.rev α.2)

theorem revModVector_bijective {κ m : ℕ} {Q : Fin (m + 1) → ℕ} : Function.Bijective (revModVector (κ := κ) (Q := Q)) := by
  exact (Equiv.piCongrLeft' (fun α : CoordIndex2 κ m => ZMod (Q α.2))
    ((Equiv.refl (Fin κ)).prodCongr Fin.revPerm)).bijective

theorem is_balanced_map_of_bijective {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {f : Γ' → Γ} (hf : Function.Bijective f) :
    isBalancedMap f := by
  intro c
  have h1 : Nat.card {a // f a = c} = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => Subtype.ext (hf.1 (x.2.trans y.2.symm))⟩,
      ⟨⟨_, (hf.2 c).choose_spec⟩⟩⟩
  rw [h1, one_mul]
  exact (Fintype.card_of_bijective hf).symm

variable {w : ZeroEstimates.Setup2}

def placeModFamily {sc : InfiniteDepthScaling} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {a : ℕ → ℝ → ℝ≥0}
    (J : ∀ i, w.VanishingWeights sc (Q i) a) : IntegralProjectivePoint → StructuralData w (ResidueBox (κ := κ) Q)
  | some b => TransferCertificate.comap2 (binomialShift b) (is_balanced_map_of_bijective (binomial_shear_bijective b))
      (StructuralData.stack fun α : CoordIndex2 κ m => StructuralData.smul ((m : ℝ≥0) - (α.2 : ℕ)) (J α.2).toRationalApproximantFamily.toStructuralData)
  | none => TransferCertificate.comap2 revModVector (is_balanced_map_of_bijective revModVector_bijective)
      (StructuralData.stack fun α : CoordIndex2 κ m => StructuralData.smul ((m : ℝ≥0) - (α.2 : ℕ)) (J (Fin.rev α.2)).toRationalApproximantFamily.toStructuralData)

def shiftModVector {κ m N : ℕ} {𝓔 : Finset (CoordIndex2 κ m → ℤ)} {Q : Fin (m + 1) → ℕ} (c : ℤ) (B : ResidueBox (κ := κ) Q)
    (x : weightedSimplex 𝓔 N) : ResidueBox (κ := κ) Q :=
  fun α => B α + ((c * gridLiftInt 𝓔 N x α : ℤ) : ZMod (Q α.2))

theorem shiftModVector_balanced {κ m N : ℕ} [NeZero N] {𝓔 : Finset (CoordIndex2 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] :
    isBalancedMap fun p : ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N => shiftModVector 1 p.1 p.2 := by
  intro c
  have e : {p : ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N // shiftModVector 1 p.1 p.2 = c} ≃ weightedSimplex 𝓔 N :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(fun α => c α - ((1 * gridLiftInt 𝓔 N x α : ℤ) : ZMod (Q α.2)), x), by
        funext α
        exact sub_add_cancel (c α) _⟩
      left_inv := fun p => by
        obtain ⟨⟨B, x⟩, hp⟩ := p
        subst hp
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        funext α
        exact add_sub_cancel_right (B α) _
      right_inv := fun x => rfl }
  have h1 : Nat.card {p : ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N // shiftModVector 1 p.1 p.2 = c} = Fintype.card (weightedSimplex 𝓔 N) :=
    (Nat.card_congr e).trans Nat.card_eq_fintype_card
  exact (congrArg (· * Fintype.card (ResidueBox (κ := κ) Q)) h1).trans
    ((mul_comm _ _).trans (Fintype.card_prod (ResidueBox (κ := κ) Q) (weightedSimplex 𝓔 N)).symm)

def pushForward {κ m N : ℕ} [NeZero N] (𝓔 : Finset (CoordIndex2 κ m → ℤ)) {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    (J : ∀ α : CoordIndex2 κ m, StructuralData w (ZMod (Q α.2))) : StructuralData w (weightedSimplex 𝓔 N) :=
  StructuralData.proj (TransferCertificate.reweight 1 Prod.fst
    (TransferCertificate.comap2 (fun p : ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N => shiftModVector 1 p.1 p.2) shiftModVector_balanced (StructuralData.stack J)))

structure FilterParameterBounds (C c : ℕ) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (ε Θ : ℝ) (r κ m N : ℕ) (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ) :
    Prop where
  ε_pos : 0 < ε
  epsBound : ε ≤ 1 / 10
  etaLe : g.η ≤ 1 / 10
  hKeyEq : κ = ⌈ε⁻¹ ^ 2⌉₊
  r_le_n : r ≤ sc.n
  one_le_m3 : 1 ≤ m
  mLeR : m ≤ r
  r_le : (r : ℝ) ≤ Θ
  kappaLe : (κ : ℝ) ≤ Θ
  epsInvLe : ε⁻¹ ≤ Θ
  log_Y_le : Real.log sc.Y ≤ Θ
  theta_ge_hundred : 100 ≤ Θ
  cBound : (C : ℝ) ≤ Θ
  baseLe2 : Θ ^ c ≤ sc.T
  kl_le_start : kl ≤ i₀
  indexLe : i₀ + logTwoSteps ≤ g.K
  varpiEq : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))
  hKTwoEq : logTwoSteps = ⌈Real.log 2 / g.η⌉₊
  kl_eq : kl = ⌈Real.log ε⁻¹ / g.η⌉₊
  alphaSizeBound : ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N
  logNLe : Real.log N ≤ Θ

end ZetaTheory.Filter
