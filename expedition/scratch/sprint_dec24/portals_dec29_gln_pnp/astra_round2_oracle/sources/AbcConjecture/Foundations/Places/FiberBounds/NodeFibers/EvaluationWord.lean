module

public import AbcConjecture.Foundations.Places.FiberBounds.SectionHeight.Jets
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace NodeFibers
open HarderNarasimhan PP.Sub
variable {k : ℕ}

def shifts (e e' : ℕ) : Matrix (Fin e') (Fin e × Fin (e' - e + 1)) ℤ :=
  fun r p => mulBy (X ^ (p.2 : ℕ)) e e' r p.1

def lStarInt (gz : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) : ℤ[X] := ∏ v, rowLinearForm (gz v) 0 ^ (2 * R v)

section Field
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem map_pi_eq_iSup {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] (t : J → Matrix κ ι K)
    (S : J → M.Sub ι) :
    ((PP.Sub.pi S).map (Matrix.of fun r p => t p.2 r p.1) : M.Sub κ) = ⨆ j, ((S j).map (t j) : M.Sub κ) := by
  refine le_antisymm ?_ (iSup_le fun j => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have split : act M.W (Matrix.of fun r (p : ι × J) => t p.2 r p.1) x =
        ∑ j, act M.W (t j) fun i => x (i, j) := by
      funext r
      simp [act_apply, Fintype.sum_prod_type_right]
    rw [split]
    exact Submodule.sum_mem _ fun j _ =>
      (le_iSup (fun j => ((S j).map (t j) : M.Sub κ)) j :) ⟨_, mem_pi.1 hx j, rfl⟩
  · have block : t j =
        (Matrix.of fun r (p : ι × J) => t p.2 r p.1) * (selectionMatrix₂ K fun i : ι => (i, j)).transpose := by
      classical
      ext r i
      simp [Matrix.mul_apply, selectionMatrix₂]
    rw [block, ← PP.Sub.map_map]
    exact PP.Sub.map_mono _ (map_le_pi S j)

variable (D : Data M k) {gz : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem GammaJ_eq_map_pi (e e' : ℕ) :
    D.GeneratedSections e e' = (PP.Sub.pi fun _ : Fin (e' - e + 1) => D.Gam e).map (intCastMatrix₂ K (shifts e e')) := by
  rw [Data.GeneratedSections, ← map_pi_eq_iSup]
  congr 1
  ext r p
  simpa [shifts] using (congrFun₂ (mulBy_map (Int.castRingHom K) (X ^ (p.2 : ℕ)) e e') r p.1).symm

theorem intCastMatrix₂_lStarInt (hg : ∀ v, D.g v = intCastMatrix₂ K (gz v)) (e e' : ℕ) :
    intCastMatrix₂ K (mulBy (lStarInt gz D.R) e e') = mulBy D.linearFormProduct e e' := by
  refine (mulBy_map (Int.castRingHom K) _ e e').trans (congrArg (mulBy · e e') ?_)
  simp [lStarInt, Data.linearFormProduct, rowLinearForm, hg, Polynomial.map_prod]

theorem fib_step_eq [Infinite K] (hg : ∀ v, D.g v = intCastMatrix₂ K (gz v)) {p : ℤ × ℤ} (hp : ((p.1 : K), (p.2 : K)) ≠ 0)
    {j : ℕ} (hj : j < 2 * D.RR) :
    (D.hn.fib (p.1, p.2)).step (D.RR - j) =
      (((PP.Sub.pi fun _ => D.Gam (j + 1)).map (intCastMatrix₂ K (shifts (j + 1) (j + 1 + 2 * D.RR)))).comap
        (intCastMatrix₂ K (mulBy (lStarInt gz D.R) (j + 1) (j + 1 + 2 * D.RR)))).map (intCastMatrix₂ K (evRow p (j + 1))) := by
  have idx : D.idx (D.RR - j) = j + 1 := by
    rw [Data.idx, show (D.RR - j : ℝ) = ((D.RR - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [D.hnCurve_fiber_step, idx, D.labelWordSubbundle_fib _ hp, Data.hFam, min_eq_left (by omega), ← GammaJ_eq_map_pi, intCastMatrix₂_lStarInt D hg]
  exact congrArg (PP.Sub.map · _) (evRow_map (Int.castRingHom K) p _).symm
end Field

theorem normLe_shifts (e e' : ℕ) : NormLe (intCastMatrix₂ ℚ (shifts e e')) 1 := by
  intro r p
  simp only [shifts, mulBy, ← pow_add, coeff_X_pow, Matrix.map_apply]
  split_ifs <;> simp

theorem normLe_evRow (p : ℤ × ℤ) (j : ℕ) :
    NormLe (intCastMatrix₂ ℚ (evRow p (j + 1))) ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) := by
  intro u i
  have nat : (evRow p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
    rw [evRow, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ p.2.natAbs) _)
      (Nat.pow_le_pow_left (le_max_right p.1.natAbs _) _)).trans_eq ?_
    rw [← pow_add, Nat.add_sub_cancel, Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)]
  simp only [Matrix.map_apply]
  rw [Rat.cast_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast nat

variable {A : Arith} (E : Arith.IntegerNodeData A k)

theorem abs_coeff_lStarInt (i : ℕ) : |(lStarInt E.gz E.R).coeff i| ≤ (2 * E.H) ^ (2 * E.RR) := by
  have part : ∀ (s : Finset (Fin k)) (i : ℕ),
      |(∏ v ∈ s, rowLinearForm (E.gz v) 0 ^ (2 * E.R v)).coeff i| ≤ (2 * E.H) ^ (2 * ∑ v ∈ s, E.R v) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      intro i
      rw [Finset.prod_empty, coeff_one]
      split_ifs <;> simp
    | insert v s hv ih =>
      intro i
      rw [Finset.prod_insert hv, Finset.sum_insert hv, mul_comm, mul_add, add_comm, pow_add]
      exact SectionHeight.abs_coeff_mul_lin_pow ih (SectionHeight.abs_intMatrix_le_height E v 0 0) (SectionHeight.abs_intMatrix_le_height E v 0 1) _ i
  exact part Finset.univ i

theorem normLe_lStarInt (e e' : ℕ) :
    NormLe (intCastMatrix₂ ℚ (mulBy (lStarInt E.gz E.R) e e')) ((2 * E.H) ^ (2 * E.RR)) := by
  intro r i
  have int : |mulBy (lStarInt E.gz E.R) e e' r i| ≤ (2 * E.H) ^ (2 * E.RR) := by
    rw [mulBy, coeff_mul_X_pow']
    split_ifs
    · exact abs_coeff_lStarInt E _
    · rw [abs_zero]
      positivity
  simp only [Matrix.map_apply]
  exact_mod_cast int

end NodeFibers
end AbcFoundations
