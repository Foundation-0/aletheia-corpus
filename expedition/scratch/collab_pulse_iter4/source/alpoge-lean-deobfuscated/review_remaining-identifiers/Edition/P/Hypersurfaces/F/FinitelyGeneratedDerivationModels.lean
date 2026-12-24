/- Reading edition
Shows derivations preserving generators preserve generated subalgebras, and finds a
finitely generated subalgebra with fraction field E, containing a given finite set, stable
under finitely many derivations.
-/

import Mathlib
set_option autoImplicit false

namespace SmoothHypersurfaces2.DerivationStableSubalgebras
variable {k E ι : Type} [Field k] [Field E] [Algebra k E]
theorem derivation_mem_of_mem_adjoin3 (δ : Derivation k E E) {V : Set E} {A : Subalgebra k E} (l : Algebra.adjoin k V ≤ A) (h : ∀ u ∈ V, δ u ∈ A) : ∀ a ∈ Algebra.adjoin k V, δ a ∈ A := fun a m => by
  induction m using Algebra.adjoin_induction with
  | mem x q => exact h x q
  | algebraMap c => rw [δ.map_algebraMap]; exact zero_mem _
  | add x y _ _ p q => rw [map_add]; exact add_mem p q
  | mul x y u v p q => rw [δ.leibniz, smul_eq_mul, smul_eq_mul]; exact add_mem (mul_mem (l u) q) (mul_mem (l v) p)
theorem exists_fg_fraction_model_for_derivations [Finite ι] (T : Set E) (δ : ι → Derivation k E E) (fg : (⊤ : IntermediateField k E).FG) (hTFinite3 : T.Finite) : ∃ A : Subalgebra k E, A.FG ∧
    IsFractionRing A E ∧ T ⊆ A ∧ ∃ δ' : ι → Derivation k A A, ∀ i (a : A), (δ' i a : E) = δ i a := by
  obtain ⟨G, hG⟩ := fg
  have fU := hTFinite3.union G.finite_toSet
  choose r hNumMem s ms e using fun x : E => IntermediateField.mem_adjoin_iff_div.1 ((hG.ge.trans (IntermediateField.adjoin.mono k _ (T ∪ G) Set.subset_union_right))
    (IntermediateField.mem_top (x := x)))
  have hSubUnion : T ⊆ T ∪ G := Set.subset_union_left
  generalize T ∪ G = U at fU hNumMem ms hSubUnion
  let V := U ∪ ⋃ i, (fun u => (s (δ i u))⁻¹) '' U
  have l : Algebra.adjoin k U ≤ Algebra.adjoin k V := Algebra.adjoin_mono Set.subset_union_left
  have a : ∀ i, ∀ u ∈ U, δ i u ∈ Algebra.adjoin k V := fun i u m => by
    rw [e (δ i u), div_eq_mul_inv]
    exact mul_mem (l (hNumMem _)) (Algebra.subset_adjoin (.inr (Set.mem_iUnion.2 ⟨i, u, m, rfl⟩)))
  have b := fun i => derivation_mem_of_mem_adjoin3 (δ i) (V := V) le_rfl fun u m => m.elim (a i u) fun o => by
    obtain ⟨j, x, -, rfl⟩ := Set.mem_iUnion.1 o
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (Algebra.subset_adjoin m) 2)) (derivation_mem_of_mem_adjoin3 (δ i) l (a i) _ (ms _))
  exact ⟨_, Subalgebra.fg_def.2 ⟨V, fU.union (Set.finite_iUnion fun i => fU.image _), rfl⟩, .of_field _ _ fun x => ⟨⟨_, l (hNumMem x)⟩, ⟨_, l (ms x)⟩, e x⟩,
    hSubUnion.trans (Set.subset_union_left.trans Algebra.subset_adjoin), fun i => Derivation.mk' ⟨⟨fun x => ⟨δ i x, b i x x.2⟩, fun x y => Subtype.ext (map_add (δ i) x.1 y.1)⟩,
      fun c x => Subtype.ext ((δ i).map_smul c x.1)⟩ fun x y => Subtype.ext ((δ i).leibniz x.1 y.1), fun _ _ => rfl⟩
end SmoothHypersurfaces2.DerivationStableSubalgebras
