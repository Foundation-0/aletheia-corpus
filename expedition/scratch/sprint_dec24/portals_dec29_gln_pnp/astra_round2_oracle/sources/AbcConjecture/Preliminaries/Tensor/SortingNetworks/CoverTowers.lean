module
public import AbcConjecture.Preliminaries.Tensor.SortingNetworks.RoutingStep
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

namespace SortingNetworks
open Finset SpectralPoints
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
variable {D D' D'' X X' Y Z : Type} [Fintype D] [Fintype D'] [Fintype D''] [Fintype X] [AddCommGroup Z]

def ProductSplittingSubgroup (e : Y × Z ≃ X) : Subgroup (Equiv.Perm X) :=
  Subgroup.centralizer (Set.range fun w : Z => skew e (fun _ => 1) (Equiv.addRight w))
lemma mem_Cm {e : Y × Z ≃ X} {p : Equiv.Perm X} :
    p ∈ ProductSplittingSubgroup e ↔ ∃ (σ : Y → Y) (v : Y → Z), ∀ y w, p (e (y, w)) = e (σ y, w + v y) := by
  simp only [ProductSplittingSubgroup, Subgroup.mem_centralizer_iff, Set.forall_mem_range, Equiv.ext_iff,
    e.surjective.forall, Prod.forall, Equiv.Perm.mul_apply, skew_apply]
  refine ⟨fun h => ⟨fun y => (e.symm (p (e (y, 0)))).1, fun y => (e.symm (p (e (y, 0)))).2,
    fun y w => ?_⟩, fun ⟨σ, v, h⟩ w y u => by simp [h, add_right_comm]⟩
  have := h w y 0
  rw [← e.apply_symm_apply (p _), skew_apply] at this
  simpa [add_comm] using this.symm
def Sym (n s : ℕ) (π : D → Equiv.Perm X) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (e : Y × Bits s ≃ X), Fintype.card Y ≤ n ∧ ∀ k, π k ∈ ProductSplittingSubgroup e

lemma shear {ι : Type} [Fintype ι] {s : ℕ} (h : Fintype.card ι < 2 ^ s) (f : ℕ) (b : ι → Bits s)
    (b' : ι → Bits f) : ∃ φ : Bits f →+ Bits s, ∀ i, b i = φ (b' i) → b' i = 0 := by
  induction f with
  | zero => exact ⟨0, fun _ _ => Subsingleton.elim ..⟩
  | succ f ih =>
    obtain ⟨φ, hφ⟩ := ih fun i => Fin.tail (b' i)
    obtain ⟨u, hu⟩ : ∃ u, ∀ i, b i - φ (Fin.tail (b' i)) ≠ u := by
      by_contra hh; push Not at hh
      have := Fintype.card_le_of_surjective _ hh
      simp at this; omega
    refine ⟨AddMonoidHom.mk' (fun x => x 0 • u + φ (Fin.tail x)) fun x y => ?_, fun i hi => ?_⟩
    · rw [show Fin.tail (x + y) = Fin.tail x + Fin.tail y from rfl, map_add, Pi.add_apply, add_smul]
      abel
    · rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (b' i 0) with h0 | h0
      · rw [← Fin.cons_self_tail (b' i), h0, hφ i (by simpa [h0] using hi)]
        ext j; cases j using Fin.cases <;> rfl
      · exact absurd (by simp [hi, h0]) (hu i)

lemma unfold {F : Type} [AddCommGroup F] [Module (ZMod 2) F] [Finite F] {n s : ℕ} [Nonempty X]
    {π : D → Equiv.Perm X} (h : Sym n (s + Module.finrank (ZMod 2) F) π)
    (hs : Fintype.card D * n < 2 ^ s) : ∃ (X' : Type) (_ : Fintype X') (_ : Nonempty X')
    (π' : D → Equiv.Perm X') (ε : X' × F ≃ X) (v : _), Lift π π' ε v ∧ Sym n s π' := by
  obtain ⟨Y, _, e, h1, h2⟩ := h
  choose σ v hv using fun k => mem_Cm.1 (h2 k)
  let q := (Module.finBasis (ZMod 2) F).equivFun
  obtain ⟨t⟩ : Nonempty (Bits (s + Module.finrank (ZMod 2) F) ≃ₗ[ZMod 2] Bits s × F) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp)
  obtain ⟨φ, hφ⟩ := shear (ι := D × Y) (s := s) (by
    rw [Fintype.card_prod]; exact (Nat.mul_le_mul_left _ h1).trans_lt hs) _
    (fun i => (t (v i.1 i.2)).1) fun i => q (t (v i.1 i.2)).2
  let ε : (Y × Bits s) × F ≃ X := Equiv.trans ⟨fun x => (x.1.1, t.symm (x.1.2 + φ (q x.2), x.2)),
    fun x => ((x.1, (t x.2).1 - φ (q (t x.2).2)), (t x.2).2), fun x => by simp, fun x => by simp⟩ e
  let p : D → Y × Bits s → Y × Bits s := fun k o =>
    (σ k o.1, o.2 + ((t (v k o.1)).1 - φ (q (t (v k o.1)).2)))
  have hp : ∀ k o f, π k (ε (o, f)) = ε (p k o, f + (t (v k o.1)).2) := fun k o f => by
    simp only [ε, Equiv.trans_apply, Equiv.coe_fn_mk, hv, p]
    congr 2
    apply t.injective
    ext1 <;> simp
    abel
  have hi : ∀ k, (p k).Bijective := fun k => Finite.injective_iff_bijective.1 fun o o' h =>
    congrArg Prod.fst (ε.injective ((π k).injective (by simp only [hp, h, add_comm] :
      π k (ε (o, (t (v k o'.1)).2)) = π k (ε (o', (t (v k o.1)).2)))))
  refine ⟨Y × Bits s, inferInstance, ⟨(ε.symm (Classical.arbitrary X)).1⟩,
    fun k => Equiv.ofBijective _ (hi k), ε, _, ⟨hp, fun k o h => ?_⟩, Y, _, .refl _, h1,
    fun k => mem_Cm.2 ⟨σ k, fun y => (t (v k y)).1 - φ (q (t (v k y)).2), fun _ _ => rfl⟩⟩
  have := congrArg Prod.snd h
  simpa using hφ (k, o.1) (by simpa [p, sub_eq_zero] using this)

end
end SortingNetworks
