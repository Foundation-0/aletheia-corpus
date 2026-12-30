import PCurvature.DifferentialEquations.Charts
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.Algebra.FreeMonoid.Basic

namespace PCurvatureTheory.Universal

def relation (P : Finset ℂ) (e : ℕ) : Con (FreeMonoid (Chart P × Chart P)) where
  r a b := ∀ (G : Type) [Monoid G] (M : Cochain P G), IsRep e M → FreeMonoid.lift (fun p => M p.1 p.2) a = FreeMonoid.lift (fun p => M p.1 p.2) b
  iseqv := ⟨fun _ _ _ _ _ => rfl, fun h G _ M r => (h G M r).symm, fun h k G _ M r => (h G M r).trans (k G M r)⟩
  mul' h k G _ M r := by rw [map_mul, map_mul, h G M r, k G M r]

structure IsInitial {P : Finset ℂ} (e : ℕ) {Γ : Type} [Group Γ] (s : Cochain P Γ) (word : Γ → List (Chart P × Chart P)) : Prop where
  rep : IsRep e s
  lift {G : Type} [Monoid G] {M : Cochain P G} : IsRep e M →
    ∃ φ : Γ →* G, (∀ g, holonomy M (word g) = φ g) ∧ ∀ ⦃i j : Chart P⦄ ⦃z⦄, z ∈ i.set → z ∈ j.set → M i j = φ (s i j)

theorem exists_initial (P : Finset ℂ) (e : ℕ) : ∃ (Γ : Type) (_ : Group Γ) (s : Cochain P Γ) (word : Γ → _), IsInitial e s word := by
  classical
  let c := relation P e
  let t : Cochain P c.Quotient := fun i j => c.mk' (.of (i, j))
  have eq {a b} (h : c a b) : c.mk' a = c.mk' b := c.eq.2 h
  have ht : IsRep e t := by
    refine ⟨⟨fun i => eq fun G _ M r => by simpa using r.refl i, fun {i j k z} hi hj hk => ?_⟩, fun x => ?_⟩
    · exact eq (a := .of (i, j) * .of (j, k)) (b := .of (i, k)) fun G _ M r => by simpa using r.trans hi hj hk
    · rw [holonomy_map c.mk' (M := fun i j => .of (i, j)), ← map_pow]
      exact eq (b := 1) fun G _ M r => by rw [map_pow, ← holonomy_map]; simpa using r.turn x
  have (i j : Chart P) : ∃ u : c.Quotientˣ, (i.set ∩ j.set).Nonempty → u = t i j := by
    by_cases h : (i.set ∩ j.set).Nonempty
    · obtain ⟨z, hi, hj⟩ := h
      exact ⟨⟨t i j, t j i, ht.inv hi hj, ht.inv hj hi⟩, fun _ => rfl⟩
    · exact ⟨1, (absurd · h)⟩
  choose s hs using this
  choose word hw using c.mk'_surjective
  refine ⟨c.Quotientˣ, inferInstance, fun i j => if i = j then 1 else s i j, fun g => (word g).toList, ?_⟩
  replace hs (i j : Chart P) (h : (i.set ∩ j.set).Nonempty) : (if i = j then 1 else s i j : c.Quotientˣ) = t i j := by
    split_ifs with k
    exacts [k ▸ (ht.refl i).symm, hs i j h]
  refine ⟨⟨⟨by simp, fun {i j k z} hi hj hk => Units.ext ?_⟩, fun x => Units.ext ?_⟩, fun {G _ M} r => ?_⟩
  · rw [Units.val_mul, hs i j ⟨z, hi, hj⟩, hs j k ⟨z, hj, hk⟩, hs i k ⟨z, hi, hk⟩, ht.trans hi hj hk]
  · rw [Units.val_pow_eq_pow_val, ← Units.coeHom_apply, ← holonomy_map]
    simpa only [holonomy, Chart.turn, List.map_map, Function.comp_def, Units.coeHom_apply, hs _ _ (Chart.loop_overlap x _), Units.val_one] using ht.turn x
  · refine ⟨(c.lift (FreeMonoid.lift fun p => M p.1 p.2) fun a b h => h G M r).comp (Units.coeHom _), fun g => ?_, fun i j z hi hj => ?_⟩
    · conv_rhs => rw [MonoidHom.comp_apply, Units.coeHom_apply, ← hw g]
      exact (FreeMonoid.lift_apply ..).symm
    · rw [MonoidHom.comp_apply, Units.coeHom_apply, hs i j ⟨z, hi, hj⟩]
      rfl

end PCurvatureTheory.Universal
