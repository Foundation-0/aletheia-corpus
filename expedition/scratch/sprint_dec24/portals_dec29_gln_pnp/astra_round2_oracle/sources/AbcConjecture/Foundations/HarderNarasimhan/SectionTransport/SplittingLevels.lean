module

public import AbcConjecture.Foundations.HarderNarasimhan.SectionTransport.PolynomialRepresentation
public import AbcConjecture.Foundations.HarderNarasimhan.SectionTransport.RationalSections
public import AbcConjecture.Foundations.HarderNarasimhan.SectionTransport.SplittingMatrix
import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity
import AbcConjecture.Foundations.Preliminaries.Filtrations.StepIntegrals

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace AbcFoundations.JetTheory.SectionTransport
open HarderNarasimhan HCone
variable {K : Type} [Field K] [IsAlgClosed K] {M : FiniteLengthSystem.{0} K} {m k : ℕ} {S : SL2Structure M} (hS : S.toIntGrading.Bdd m)
  {D D' : Data M k} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}
  (hg : ∀ v, D.g v = nodeMat (b v : OnePoint K)) (hg' : D'.g = D.g) (hy : ∀ v a, S.Stable ((D.z v).step a))
  (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.wh (l v) ⊞₂ D.z v)
  {G : ℕ} {g : SpecialLinearGroup (Fin 2) (RatFunc K)} (hc : Carries b (fun v => lineTransportMatrix (l v)) n G g)
  {t : (RatFunc K)ˣ} {β : RatFunc K} {g₀ : SpecialLinearGroup (Fin 2) K} {s : K}
  (h₀ : ∀ i j, RegAt (s : OnePoint K) ((g * (diagonalSL2 t * upperM β)) i j) ∧
    g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (diagonalSL2 t * upperM β)) i j))
include hS hg hg' hy hz hc h₀

theorem cell_mem {c : ℤ} {x : M.W} (hx : x ∈ el ((D.hn.fib (s, 1)).step c)) (i : ℤ) :
    (S.ρ g₀).1.1 ((S.π i).1 x) ∈ el ((D'.hn.fib (s, 1)).step (c + G * (2 * i + 1) : ℤ)) := by
  obtain ⟨R, hR⟩ := exists_rep S hS
  obtain ⟨w, hw, hv⟩ := exists_gen hg hx
  have hv' := R.ϱ_val s _ g₀ h₀ _ _ (hasVal_baseChange (R.π i) hv)
  have hw' := R.gen_carry (z' := lab D') hc (fun v a => hR ▸ polyRep_stable_elements S hS (hy v a))
    (fun v a j => hR ▸ stab_iff.1 ((hy v a).1 j)) (fun v a j u hu => ?_) t β i hw
  · have := mem_fib_of_gen (fun v => hg' ▸ hg v) hw' hv'
    rwa [hR] at this
  · rw [hR, lab, hz, add_comm a, Int.cast_add, Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one]
    exact ρ_π_mem_box S (lineTransportMatrix (l v)) (n v) (hy v a) j hu

theorem levels (a a' : ℝ) : (((2 * G : ℕ) : ℝ≥0) • autFiltration (S.ρ g₀) S.toIntGrading.w).step a ⊓ (D.hn.fib (s, 1)).step a' ≤
    (D'.hn.fib (s, 1)).step (a + a') := by
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  refine le_of_elements_subset fun x ⟨hx, hx'⟩ => ?_
  rw [← autFiltration_smul, autFiltration_step] at hx
  obtain ⟨x₀, hx₀, rfl⟩ := mem_elements_mapEnd.1 hx
  have back : x₀ ∈ el ((D.hn.fib (s, 1)).step (⌈a'⌉ : ℤ)) := by
    have h := stab_iff.1 ((mapEnd_hFam D (S.ρ g₀⁻¹).1 fun v a => S.stab_ρ (hy v a) g₀⁻¹).2.2 _ hp a') _ hx'
    rw [← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one] at h
    rwa [← (D.intLab_fib hp).1]
  rw [← sum_π hS x₀, map_sum]
  refine sum_mem fun i _ => ?_
  rcases eq_or_ne ((S.π i).1 x₀) 0 with h | h
  · rw [h, map_zero]; exact zero_mem _
  · refine elements_mono ((D'.hn.fib (s, 1)).anti ?_) (cell_mem hS hg hg' hy hz hc h₀ back i)
    have := le_of_mem_smul_w hx₀ h
    have := Int.le_ceil a'
    push_cast
    linarith

theorem fiber_eq_smul_automorphism_box : D'.hn.fib (s, 1) = ((2 * G : ℕ) : ℝ≥0) • autFiltration (S.ρ g₀) S.toIntGrading.w ⊞₂ D.hn.fib (s, 1) := by
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  refine (Fil.box_eq_of_levels (levels hS hg hg' hy hz hc h₀) (le_of_eq ?_)).symm
  simp only [D'.mean_fib hp, D.mean_fib hp, hz, Fil.mean_box, Fil.mean_smul, S.autFiltration_weight_eq_flagAt_ratio, mean_flag_eq_zero, mul_zero, zero_add]

omit hc h₀ in
theorem fib_eq_of_split {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : IsSec n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : IsSec n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = nodePoly n Finset.univ fun v => (b v : OnePoint K)) {f f' : K[X]} (hf : IsCoprime f f')
    (hpar : f * y = f' * x) (s : K) :
    D'.hn.fib (s, 1) = ((2 * G : ℕ) : ℝ≥0) • S.wh (lineVal f f' s) ⊞₂ D.hn.fib (s, 1) := by
  obtain ⟨g, hc, e₀, e₁⟩ := exists_carries (injective_nodes hg) hG h h' hd
  obtain ⟨t, β, g₀, v₀, v₁, h₀⟩ := exists_factor (g := g) hf
    (by rw [e₀, e₁, ← mul_div_assoc, ← mul_div_assoc, ← map_mul, ← map_mul, hpar]) s
  rw [fiber_eq_smul_automorphism_box hS hg hg' hy hz hc h₀, S.autFiltration_weight_eq_flagAt_ratio, v₀, v₁]
  rfl

end AbcFoundations.JetTheory.SectionTransport
