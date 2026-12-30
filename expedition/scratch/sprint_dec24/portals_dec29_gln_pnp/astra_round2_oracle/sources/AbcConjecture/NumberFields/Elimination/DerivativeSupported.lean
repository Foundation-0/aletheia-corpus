import AbcConjecture.NumberFields.Elimination.Statement
import AbcConjecture.Foundations.WittJets.WittPolynomials.WittTaylor.Carry

open MvPolynomial Finsupp
noncomputable section
namespace AbcNumberFields.Elimination
open AbcFoundations.WittJets.WittPolynomials AbcFoundations.WittJets.WittPolynomials.WittTaylor

private abbrev coeffSupported (K : Type) [Field K] {r n : ℕ} (S : Set (Var (constDepth r n))) :
    Subalgebra K (O (O K (constDepth r n)) (constDepth r n)) :=
  (MvPolynomial.mapAlgHom (σ := Var (constDepth r n)) (supported K S).val).range

private theorem cop_X_mem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {r n : ℕ} {S : Set (Var (constDepth r n))}
    (hS : IsBase S) {u : Var (constDepth r n)} (hu : u ∈ S) :
    cop p (constDepth r n) K (X u) ∈ coeffSupported K S := by
  have hC : ∀ t ∈ S, C (X t) ∈ coeffSupported K S := fun t ht =>
    ⟨C ⟨X t, X_mem_supported' ht⟩, by simp⟩
  have hX : ∀ t, (X t : O (O K (constDepth r n)) (constDepth r n)) ∈ coeffSupported K S := fun t => ⟨X t, by simp⟩
  have hc : carry p K u ∈ coeffSupported K S :=
    carry_mem_subring u (coeffSupported K S).toSubring
      (fun t ht => hC t (hS u hu t ht.1 ht.2.le)) fun t _ => hX t
  have h : cop p (constDepth r n) K (X u) = carry p K u + C (X u) + X u := by rw [carry]; ring
  rw [h]
  exact add_mem (add_mem hc (hC u hu)) (hX u)

theorem derivSupported : DerivSupported := by
  intro p _ K _ r n S hS I F hF
  have hle : supported K S ≤ (coeffSupported K S).comap (cop p (constDepth r n) K) :=
    Algebra.adjoin_le (by rintro _ ⟨u, hu, rfl⟩; exact cop_X_mem p K hS hu)
  obtain ⟨G, hG⟩ := hle hF
  have hG' : MvPolynomial.mapAlgHom (supported K S).val G = cop p (constDepth r n) K F := hG
  change ((cop p (constDepth r n) K) F).coeff I ∈ supported K S
  rw [← hG']
  simp [MvPolynomial.mapAlgHom]

end AbcNumberFields.Elimination
