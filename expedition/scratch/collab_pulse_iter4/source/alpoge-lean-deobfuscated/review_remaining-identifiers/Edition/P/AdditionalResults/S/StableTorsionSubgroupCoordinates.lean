/- Reading edition
Pulls arithmetic action invariant subgroups back to stable subgroups of modular vectors
and identifies the coordinate map’s image with the n-torsion points.
-/

import P.AdditionalResults.T.TorsionParametrizationReductions

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.StableTorsionCoordinates
open NumberFieldHeights4 CategoryTheory MonObj Matrix Multiplicative

variable {K : Ground2} {A : AbelianVariety2 K} {g : ℕ}

def pre (Φ : LevelStructure3 A g) (n : ℕ+) (H : Subgroup (GeometricPoint2 A)) : AddSubgroup (Siegel2.SymplecticIndex g → ZMod n) where
  carrier := {p | Φ.t n (ofAdd p) ∈ H}
  zero_mem' := by
    show Φ.t n (ofAdd 0) ∈ H
    rw [ofAdd_zero, map_one]; exact H.one_mem
  add_mem' {a b} ha hb := by
    show Φ.t n (ofAdd (a + b)) ∈ H
    rw [ofAdd_add, map_mul]; exact H.mul_mem ha hb
  neg_mem' {a} ha := by
    show Φ.t n (ofAdd (-a)) ∈ H
    rw [ofAdd_neg, map_inv]; exact H.inv_mem ha

theorem diagonal_equalizer_stable (Φ : LevelStructure3 A g) (n : ℕ+) (H : Subgroup (GeometricPoint2 A)) (h : ∀ P ∈ H, ∀ s, act2 s P ∈ H) :
    Stab Φ.L n (pre Φ n H) := fun s p hp => by
  show Φ.t n (ofAdd (reduceMod4 n (Φ.L.ρ s) *ᵥ p)) ∈ H
  rw [← Φ.law]; exact h _ hp s

theorem point2 (Φ : LevelStructure3 A g) (n : ℕ+) (P : GeometricPoint2 A) (hP : P ^ (n : ℕ) = 1) : ∃ p, Φ.t n (ofAdd p) = P := by
  obtain ⟨x, hx⟩ := MonoidHom.mem_range.1 (((Φ.tEmbedding n).2 P).2 hP)
  exact ⟨toAdd x, by rw [ofAdd_toAdd]; exact hx⟩

theorem tor (Φ : LevelStructure3 A g) (n : ℕ+) (p : Siegel2.SymplecticIndex g → ZMod n) : Φ.t n (ofAdd p) ^ (n : ℕ) = 1 :=
  ((Φ.tEmbedding n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)

theorem _root_.TorsionPoints2.P.fourth_supplement_of_torsion_coords : TorsionPoints2.SubgroupProjectorReduction := by
  intro K _ A _ g Φ X hD hS hP n hn H hH
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  have hst := diagonal_equalizer_stable Φ m H (fun P h s => (hH P h).2 s)
  obtain ⟨hSpec, -, -, hNBound, hNX0, -⟩ := hS 1 ⊥ (fun s p hp => by
    rw [AddSubgroup.mem_bot] at hp ⊢; rw [hp, Matrix.mulVec_zero])
  have hX : 1 ≤ X := le_trans hNBound hNX0
  by_cases hpr : (m : ℕ).Prime ∧ X < m
  · obtain ⟨u, hu, h1, h2⟩ := hP m (pre Φ m H) hst hpr.1 hpr.2
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine ⟨1, f, one_pos, hX, ?_, ?_, fun _ _ P hPMem14 => ?_⟩
    · intro P hMTorsion
      obtain ⟨p, rfl⟩ := point2 Φ m P hMTorsion
      exact (congrArg (· ∈ H) (hf m p)).mpr (h1 p)
    · intro P hPMem14
      obtain ⟨p, rfl⟩ := point2 Φ m P (hH P hPMem14).1
      refine ⟨Φ.t m (ofAdd p), tor Φ m p, ?_⟩
      rw [pow_one]
      exact (hf m p).trans (congrArg (fun x => Φ.t m (ofAdd x)) (h2 p hPMem14))
    · obtain ⟨p, rfl⟩ := point2 Φ m P (hH P hPMem14).1
      exact (hf m p).trans (congrArg (fun x => Φ.t m (ofAdd x)) (h2 p hPMem14))
  · obtain ⟨N, u, hu, hN, hNX, h1, h2⟩ := hS m (pre Φ m H) hst
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine ⟨N, f, hN, hNX, ?_, ?_, fun hLeft h2' => absurd ⟨hLeft, h2'⟩ hpr⟩
    · intro P hMTorsion
      obtain ⟨p, rfl⟩ := point2 Φ m P hMTorsion
      exact (congrArg (· ∈ H) (hf m p)).mpr (h1 p)
    · intro P hPMem14
      obtain ⟨p, rfl⟩ := point2 Φ m P (hH P hPMem14).1
      obtain ⟨q, hq⟩ := h2 p hPMem14
      refine ⟨Φ.t m (ofAdd q), tor Φ m q, ?_⟩
      rw [← map_pow (Φ.t m), ← ofAdd_nsmul, ← hq]
      exact hf m q

end TorsionPoints2.P.StableTorsionCoordinates
