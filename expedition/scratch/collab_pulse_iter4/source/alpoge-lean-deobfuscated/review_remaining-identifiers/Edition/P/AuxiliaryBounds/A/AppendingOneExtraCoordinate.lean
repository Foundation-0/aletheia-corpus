/- Reading edition
Appends one further variable to the family of block coordinates, proves the joining
homomorphism surjective so nondegeneracy persists, and produces residue approximations for
all coordinates with explicit failure probabilities.
-/

module
public import P.ZeroEstimates.M.ModularChainRecurrenceApproximation
public import P.ZeroEstimates.D.DigitTowerNondegeneracyAndRecurrences
public import P.AuxiliaryBounds.R.ResidueApproximationOfLatticeDigits

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace Append2
open ChainApproximation2
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

def appendModulus (extraModulus : ℕ) : Fin G.n ⊕ Fin 1 → ℕ := Sum.elim (fun k => G.stepModulus k) (fun _ => extraModulus)

instance neZero_extendedModuli (extraModulus : ℕ) [NeZero extraModulus] (α : Fin G.n ⊕ Fin 1) : NeZero (appendModulus G extraModulus α) := by
  rcases α with k | _
  · exact G.instNeZeroStepModulus k
  · exact (inferInstance : NeZero extraModulus)

def appendFamily3 {extraModulus : ℕ} (T : SampleDomain → ResidueVector D extraModulus) : (α : Fin G.n ⊕ Fin 1) → SampleDomain → ResidueVector D (appendModulus G extraModulus α)
  | Sum.inl k => G.X k
  | Sum.inr _ => T

def initialNodeLabel {extraModulus : ℕ} (T : SampleDomain → ResidueVector D extraModulus) (j : ℕ) : SampleDomain → 𝓞 L :=
  if j < G.n then fun ω => lift2 b (G.X j ω) else fun ω => lift2 b (T ω)

def joinHom (extraModulus : ℕ) : ((k : Fin G.n) → ResidueVector D (G.stepModulus k)) × ResidueVector D extraModulus →+
    ((α : Fin G.n ⊕ Fin 1) → ResidueVector D (appendModulus G extraModulus α)) where
  toFun p α := match α with
    | Sum.inl k => p.1 k
    | Sum.inr _ => p.2
  map_zero' := by funext α; rcases α with k | _ <;> rfl
  map_add' x y := by funext α; rcases α with k | _ <;> rfl

theorem joinHom_surjective (extraModulus : ℕ) : Function.Surjective (joinHom G extraModulus) := by
  intro f
  refine ⟨(fun k => f (Sum.inl k), f (Sum.inr 0)), ?_⟩
  funext α
  rcases α with k | i
  · rfl
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

theorem nondegenerate_appended {extraModulus : ℕ} [NeZero extraModulus] (T : SampleDomain → ResidueVector D extraModulus)
    (hT : Uniform2 fun ω => ((fun k : Fin G.n => G.X k ω), T ω)) :
    Uniform2 fun ω α => appendFamily3 G T α ω := by
  have h := Uniform2.comp hT (uniform_fibers_surjective_add_hom (joinHom G extraModulus) (joinHom_surjective G extraModulus))
  have e : (fun ω α => appendFamily3 G T α ω) = (joinHom G extraModulus) ∘ (fun ω => ((fun k : Fin G.n => G.X k ω), T ω)) := by
    funext ω α
    rcases α with k | _ <;> rfl
  rw [e]
  exact h

def projToBase : ((k : Fin G.n) → ResidueVector D (G.stepModulus k)) × ResidueVector D G.B₀ × ResidueVector D G.topModulus × (Fin G.N → ResidueVector D G.topModulus × ResidueVector D G.B₀) →+
    ((k : Fin G.n) → ResidueVector D (G.stepModulus k)) × ResidueVector D G.B₀ where
  toFun p := (p.1, p.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

def projToRemainder : ((k : Fin G.n) → ResidueVector D (G.stepModulus k)) × ResidueVector D G.B₀ × ResidueVector D G.topModulus × (Fin G.N → ResidueVector D G.topModulus × ResidueVector D G.B₀) →+
    ((k : Fin G.n) → ResidueVector D (G.stepModulus k)) × ResidueVector D G.topModulus where
  toFun p := (p.1, p.2.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem nondegenerate_coords_base : Uniform2 fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω) :=
  Uniform2.comp G.exists_uniform_multiplier_of_lifts (uniform_fibers_surjective_add_hom (projToBase G) (by rintro ⟨x, z⟩; exact ⟨(x, z, 0, 0), rfl⟩))

theorem nondegenerate_coords_remainder : Uniform2 fun ω => ((fun k : Fin G.n => G.X k ω), G.R ω) :=
  Uniform2.comp G.exists_uniform_multiplier_of_lifts (uniform_fibers_surjective_add_hom (projToRemainder G) (by rintro ⟨x, z⟩; exact ⟨(x, 0, z, 0), rfl⟩))

theorem base_le_bound2 (k : ℕ) : G.B₀ ≤ G.stepModulus k := Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)

theorem exists_residue_approx_family {extraModulus : ℕ} [NeZero extraModulus] (T : SampleDomain → ResidueVector D extraModulus)
    (hT : Uniform2 fun ω => ((fun k : Fin G.n => G.X k ω), T ω)) (m : ℕ) [NeZero m] (hmLe4 : m ≤ G.B₀)
    (hmLeExtraModulus : m ≤ extraModulus) :
    ∃ F : SampleDomain → (Fin (G.n + 1) → ResidueVector D m), Uniform2 F ∧ ∀ j : Fin (G.n + 1),
      prob (fun ω => F ω j ≠ coordReduce b m (initialNodeLabel G T j ω)) ≤
        if (j : ℕ) < G.n then (Fintype.card D : ℝ) * m / G.B₀ else (Fintype.card D : ℝ) * m / extraModulus := by
  have hX := nondegenerate_appended G T hT
  have hm : ∀ α, m ≤ appendModulus G extraModulus α := by
    rintro (k | _)
    · exact le_trans hmLe4 (base_le_bound2 G k)
    · exact hmLeExtraModulus
  obtain ⟨F', Q, hu, -, he⟩ := exists_digit_split_family (fun _ => b) hX (FiniteProbability.loc_const ()) (FiniteProbability.indep_const_unit hX.1) hm
  beta_reduce at he
  let e : ((α : Fin G.n ⊕ Fin 1) → ResidueVector D m × (D → Fin (appendModulus G extraModulus α / m))) ≃
      ((Fin G.n ⊕ Fin 1) → ResidueVector D m) × ((α : Fin G.n ⊕ Fin 1) → (D → Fin (appendModulus G extraModulus α / m))) :=
    { toFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      invFun := fun p α => (p.1 α, p.2 α)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hF' : Uniform2 fun o α => F' α o :=
    Locality.nondegenerate_fst_of_pair (E' := fun o α => Q α o) (Locality.nondegenerate_comp_equiv hu e)
  have hDisagreementBound : ∀ α, prob (fun o => F' α o ≠ coordReduce b m (lift2 b (appendFamily3 G T α o))) ≤
      Fintype.card D * (m : ℝ) / appendModulus G extraModulus α := by
    intro α
    refine le_trans (FiniteProbability.prob_mono ?_) (he α)
    intro o hNotMem heq
    apply hNotMem
    rw [heq, coordReduce_add, coordReduce_modulus_smul, add_zero, coordReduce_integerLift]
  refine ⟨fun ω j => F' (finSumFinEquiv.symm j) ω,
    Locality.nondegenerate_comp_equiv hF' (Equiv.arrowCongr finSumFinEquiv (Equiv.refl _)), ?_⟩
  rintro ⟨j, hj⟩
  simp only [Fin.val_mk]
  by_cases hjn : j < G.n
  · have hs : finSumFinEquiv.symm (⟨j, hj⟩ : Fin (G.n + 1)) = Sum.inl ⟨j, hjn⟩ :=
      finSumFinEquiv_symm_apply_castAdd (⟨j, hjn⟩ : Fin G.n)
    have hl : initialNodeLabel G T j = fun ω => lift2 b (appendFamily3 G T (Sum.inl ⟨j, hjn⟩) ω) := by
      unfold initialNodeLabel
      rw [ite_eq_left hjn]
      rfl
    rw [ite_eq_left hjn, hs, hl]
    refine le_trans (hDisagreementBound _) (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast G.b0_pos) ?_)
    exact_mod_cast base_le_bound2 G j
  · obtain rfl : j = G.n := by omega
    have hs : finSumFinEquiv.symm (⟨G.n, hj⟩ : Fin (G.n + 1)) = Sum.inr 0 :=
      finSumFinEquiv_symm_apply_natAdd (0 : Fin 1)
    have hl : initialNodeLabel G T G.n = fun ω => lift2 b (appendFamily3 G T (Sum.inr 0) ω) := by
      unfold initialNodeLabel
      rw [ite_eq_right (lt_irrefl _)]
      rfl
    rw [ite_eq_right (lt_irrefl _), hs, hl]
    exact hDisagreementBound _

theorem sum_ite_lt_last (n : ℕ) (A B : ℝ) :
    ∑ j : Fin (n + 1), (if (j : ℕ) < n then A else B) = n * A + B := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.val_last]

end Append2
end ZeroEstimates.Field
