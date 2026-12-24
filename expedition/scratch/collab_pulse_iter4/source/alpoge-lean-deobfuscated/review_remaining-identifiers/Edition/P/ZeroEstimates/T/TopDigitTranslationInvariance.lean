/- Reading edition
Constructs a residue pair equivalence that compensates for integer lift carries and proves
joint translation invariance of the top digits under shifts from a specified ideal.
-/

module
public import P.ZeroEstimates.W.WeightedDigitsAndTopResidues
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field.DisjointSwapHelpers
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)


namespace SplitData2

theorem coord_reduce_sub (q : ℕ) (x y : 𝓞 L) : coordReduce b q (x - y) = coordReduce b q x - coordReduce b q y := by
  simpa [coordReduceHom_apply b] using (coordReduceHom b q).map_sub x y

theorem coordReduce_eq_iff_sub_mem_span (q : ℕ) (x y : 𝓞 L) :
    coordReduce b q x = coordReduce b q y ↔ x - y ∈ Ideal.span {((q : ℕ) : 𝓞 L)} := by
  rw [← coordReduce_eq_zero_iff b, coord_reduce_sub, sub_eq_zero]

theorem integerLift_shift_diff_mem_span (q : ℕ) [NeZero q] (r : ResidueVector D q) (ρ : 𝓞 L) :
    lift2 b r + ρ - lift2 b (r + coordReduce b q ρ) ∈ Ideal.span {((q : ℕ) : 𝓞 L)} := by
  rw [← coordReduce_eq_zero_iff b, coord_reduce_sub, coordReduce_add b, coordReduce_integerLift b, coordReduce_integerLift b, sub_self]

def shiftCarry (b : Module.Basis D ℤ (𝓞 L)) (q : ℕ) [NeZero q] (ρ : 𝓞 L) (r : ResidueVector D q) : 𝓞 L :=
  (Ideal.mem_span_singleton'.1 (integerLift_shift_diff_mem_span (b := b) q r ρ)).choose

theorem foldToWindow_mul_modulus (q : ℕ) [NeZero q] (ρ : 𝓞 L) (r : ResidueVector D q) :
    shiftCarry b q ρ r * (q : 𝓞 L) = lift2 b r + ρ - lift2 b (r + coordReduce b q ρ) :=
  (Ideal.mem_span_singleton'.1 (integerLift_shift_diff_mem_span (b := b) q r ρ)).choose_spec

def residuePairTranslation (ρ ζ : 𝓞 L) : ResidueVector D G.topModulus × ResidueVector D G.B₀ ≃ ResidueVector D G.topModulus × ResidueVector D G.B₀ :=
  Equiv.prodShear (Equiv.addRight (coordReduce b G.topModulus ρ))
    fun r => Equiv.addRight (coordReduce b G.B₀ (ζ + (G.R' : 𝓞 L) * G.totalLift * shiftCarry b G.topModulus ρ r))

theorem coordReduce_pair_translation (ρ ζ l : 𝓞 L) (p : ResidueVector D G.topModulus × ResidueVector D G.B₀) :
    coordReduce b (G.M 0) (l + G.totalLift * lift2 b (residuePairTranslation G ρ ζ p).1 + (G.S : 𝓞 L) * lift2 b (residuePairTranslation G ρ ζ p).2) =
      coordReduce b (G.M 0) (l + G.totalLift * lift2 b p.1 + (G.S : 𝓞 L) * lift2 b p.2) +
        coordReduce b (G.M 0) (ρ * G.totalLift + ζ * (G.S : 𝓞 L)) := by
  obtain ⟨r, z⟩ := p
  simp only [residuePairTranslation, Equiv.prodShear_apply, Equiv.coe_addRight]
  set κ := shiftCarry b G.topModulus ρ r
  set w := ζ + (G.R' : 𝓞 L) * G.totalLift * κ
  have h1 := foldToWindow_mul_modulus (b := b) G.topModulus ρ r
  have h2 : lift2 b (z + coordReduce b G.B₀ w) - (lift2 b z + w) ∈ Ideal.span {((G.B₀ : ℕ) : 𝓞 L)} := by
    rw [← coordReduce_eq_iff_sub_mem_span (b := b), coordReduce_integerLift b, coordReduce_add b _ (lift2 b z) w, coordReduce_integerLift b]
  obtain ⟨μ, hμ⟩ := Ideal.mem_span_singleton'.1 h2
  have hQ : ((G.topModulus : ℕ) : 𝓞 L) = (G.S : 𝓞 L) * (G.R' : 𝓞 L) := by
    simp only [ChainGluingData.topModulus, ChainGluingData.S]; push_cast; ring
  have hM : ((G.M 0 : ℕ) : 𝓞 L) = (G.S : 𝓞 L) * (G.B₀ : 𝓞 L) := by
    simp only [ChainGluingData.M, ChainGluingData.S, Nat.sub_zero]; push_cast; ring
  rw [hQ] at h1
  rw [← coordReduce_add b, coordReduce_eq_iff_sub_mem_span (b := b), Ideal.mem_span_singleton']
  refine ⟨μ, ?_⟩
  rw [hM]
  linear_combination (G.S : 𝓞 L) * hμ - G.totalLift * h1

end SplitData2

open SplitData2 in
theorem top_translation_invariance {t : Fin G.N → 𝓞 L} (ht : ∀ j, t j ∈ Ideal.span {G.totalLift, (G.S : 𝓞 L)})
    (S' : Set (Fin G.N → ResidueVector D (G.M 0))) :
    prob (fun ω => (fun j : Fin G.N => top G j ω) ∈ S') =
      prob (fun ω => (fun j : Fin G.N => top G j ω + coordReduce b (G.M 0) (t j)) ∈ S') := by
  classical
  choose ρ ζ hRhoBound14 using fun j => Ideal.mem_span_pair.1 (ht j)
  let Y := fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω,
    fun j : Fin G.N => (G.modulus5 j ω, G.baseCondition3 j ω))
  let Φ := (Equiv.refl ((k : Fin G.n) → ResidueVector D (G.stepModulus k))).prodCongr
    ((Equiv.refl (ResidueVector D G.B₀)).prodCongr ((Equiv.refl (ResidueVector D G.topModulus)).prodCongr
      (Equiv.piCongrRight fun j : Fin G.N => residuePairTranslation G (ρ j) (ζ j))))
  let F : ((k : Fin G.n) → ResidueVector D (G.stepModulus k)) × ResidueVector D G.B₀ × ResidueVector D G.topModulus ×
      (Fin G.N → ResidueVector D G.topModulus × ResidueVector D G.B₀) → Fin G.N → ResidueVector D (G.M 0) := fun y j =>
    coordReduce b (G.M 0) ((∑ k : Fin G.n, (G.s : 𝓞 L) ^ (k : ℕ) * lift2 b (y.1 k)) +
      G.totalLift * lift2 b (y.2.2.2 j).1 + (G.S : 𝓞 L) * lift2 b (y.2.2.2 j).2)
  have hF : ∀ ω, (fun j : Fin G.N => top G j ω) = F (Y ω) := by
    intro ω; funext j
    simp only [top, lam, F, Y, Finset.sum_range]
  have hFShift : ∀ y, F (Φ y) = fun j => F y j + coordReduce b (G.M 0) (t j) := by
    intro y; funext j
    rw [← hRhoBound14 j]
    exact coordReduce_pair_translation G _ _ _ _
  have hU : Uniform2 Y := G.exists_uniform_multiplier_of_lifts
  have hU' : Uniform2 fun ω => Φ (Y ω) := Locality.nondegenerate_comp_equiv hU Φ
  have e1 := FiniteProbability.prob_eq_average_indicator hU (fun y => F y ∈ S')
  have e2 := FiniteProbability.prob_eq_average_indicator hU' (fun y => F y ∈ S')
  have l1 : prob (fun ω => (fun j : Fin G.N => top G j ω) ∈ S') = prob (fun ω => F (Y ω) ∈ S') := by
    congr 1; funext ω; rw [hF]
  have hEventEq : prob (fun ω => (fun j : Fin G.N => top G j ω + coordReduce b (G.M 0) (t j)) ∈ S') =
      prob (fun ω => F (Φ (Y ω)) ∈ S') := by
    have hF' : ∀ ω (j : Fin G.N), top G j ω = F (Y ω) j := fun ω j => congrFun (hF ω) j
    congr 1; funext ω; rw [hFShift]; simp only [hF']
  exact l1.trans (e1.trans (e2.symm.trans hEventEq.symm))

end ZeroEstimates.Field.DisjointSwapHelpers
