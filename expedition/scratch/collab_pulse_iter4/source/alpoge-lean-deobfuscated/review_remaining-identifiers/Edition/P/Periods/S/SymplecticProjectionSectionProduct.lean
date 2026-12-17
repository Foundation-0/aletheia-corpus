/- Reading edition
Splits the symplectic pairing along a projection and its complement to construct a lattice
section from two sections evaluated on scaled components.
-/

import P.Periods.S.SymplecticProjectionsAndLatticeDenominators
import P.Periods.T.ThetaSectionExpansionAndVanishing

namespace PeriodLatticeRealization.ConcreteEstimates.VanishingSectionExists

open Transcendence.K Torsion5 Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {e : V (Fin g) →ₗ[ℝ] V (Fin g)}

theorem sym_complement_add_projection (he : IsSymplecticProjection Ω e) (a b : V (Fin g)) :
    sym (a - e a) (b - e b) + sym (e a) (e b) = sym a b := by
  have h₁ : sym (e a) (e b) = sym a (e b) := by rw [he.adjoint, he.idempotent]
  have h₂ : sym (e a) b = sym a (e b) := he.adjoint a b
  simp only [sym, Prod.fst_sub, Prod.snd_sub, sub_dotProduct, dotProduct_sub] at h₁ h₂ ⊢
  linarith

theorem isLatticeSection_product (hPos22 : CellAssignment Ω) (he : IsSymplecticProjection Ω e) {L : AddSubgroup (RatCharSpace (Fin g))}
    {F₁ F₂ : V (Fin g) → ℂ} (c : ℕ) (h₁ : IsLatticeSection Ω (intLattice (Fin g)) (2 ^ 2) F₁)
    (h₂ : IsLatticeSection Ω (intLattice (Fin g)) (2 ^ 2) F₂)
    (int : ∀ l ∈ L, (∃ m, (c : ℝ) • (withTensor l - e (withTensor l)) = localShiftPoint m) ∧ ∃ m, (c : ℝ) • e (withTensor l) = localShiftPoint m) :
    IsLatticeSection Ω L ((2 * c) ^ 2) fun x => F₁ ((c : ℝ) • (x - e x)) * F₂ ((c : ℝ) • e x) := by
  obtain ⟨N, hN⟩ := he.linear
  obtain ⟨N', hN'⟩ := he.id_sub.linear
  have scale (a b : V (Fin g)) : ((2 ^ 2 : ℕ) : ℝ) * sym ((c : ℝ) • (a - e a)) ((c : ℝ) • (b - e b)) +
      ((2 ^ 2 : ℕ) : ℝ) * sym ((c : ℝ) • e a) ((c : ℝ) • e b) = (((2 * c) ^ 2 : ℕ) : ℝ) * sym a b := by
    rw [PiIExponential.sym_smul_left, PiIExponential.sym_smul_right, PiIExponential.sym_smul_left, PiIExponential.sym_smul_right, ← sym_complement_add_projection he a b]
    push_cast
    ring
  refine ⟨?_, fun l hl => funext fun x => ?_⟩
  · have := IsHolomorphicAtIdentity.abelianProd hPos22 (α := Fin 2) (W := fun _ => Ω) (fun _ => hPos22) (l := fun _ => (c : ℝ) ^ 2 * ((2 ^ 2 : ℕ) : ℝ))
      (G := ![fun y => F₁ ((c : ℝ) • y), fun y => F₂ ((c : ℝ) • y)])
      (Fin.forall_fin_two.2 ⟨holomorphic_of_scaled_argument h₁.1 _, holomorphic_of_scaled_argument h₂.1 _⟩) ![LinearMap.id - e, e] ![N', N]
      (Fin.forall_fin_two.2 ⟨hN', hN⟩) (k := (((2 * c) ^ 2 : ℕ) : ℝ)) (fun a b => by
        rw [Fin.sum_univ_two, ← scale]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.sub_apply, LinearMap.id_apply,
          PiIExponential.sym_smul_left, PiIExponential.sym_smul_right]
        ring)
    convert this using 1
    funext x
    simp [Fin.prod_univ_two]
  · obtain ⟨⟨m₁, hm₁⟩, m₂, hm₂⟩ := int l hl
    have e₁ := congrFun (h₁.2 _ (ofIntPair_mem_intLattice m₁)) ((c : ℝ) • (x - e x))
    have e₂ := congrFun (h₂.2 _ (ofIntPair_mem_intLattice m₂)) ((c : ℝ) • e x)
    simp only [translateWitt, withTensor_ofIntPair] at e₁ e₂ ⊢
    have s₁ : (c : ℝ) • (x + withTensor l - e (x + withTensor l)) = (c : ℝ) • (x - e x) + localShiftPoint m₁ := by
      rw [← hm₁, map_add, ← smul_add]
      congr 1
      abel
    have s₂ : (c : ℝ) • e (x + withTensor l) = (c : ℝ) • e x + localShiftPoint m₂ := by rw [← hm₂, map_add, smul_add]
    have hex : ex (((((2 * c) ^ 2 : ℕ) : ℝ) : ℂ) * (sym (withTensor l) x : ℂ)) =
        ex ((((2 ^ 2 : ℕ) : ℝ) : ℂ) * (sym (localShiftPoint m₁) ((c : ℝ) • (x - e x)) : ℂ)) *
          ex ((((2 ^ 2 : ℕ) : ℝ) : ℂ) * (sym (localShiftPoint m₂) ((c : ℝ) • e x) : ℂ)) := by
      rw [← PiIExponential.ex_add, ← hm₁, ← hm₂]
      congr 1
      exact_mod_cast (scale (withTensor l) x).symm
    rw [s₁, s₂, ← e₁, ← e₂, hex]
    ring

end PeriodLatticeRealization.ConcreteEstimates.VanishingSectionExists
