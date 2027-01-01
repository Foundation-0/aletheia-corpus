import VerificationMaster.Ranks
import TransportSyntax

namespace VerificationMaster
noncomputable section
open ZFSet UniversalDet SieveTransport
variable {X Y f : Z} {j : Z → Z} {M P : Sieve.Region Z}

theorem represent (k : Sieve.maps M f X Y) :
    ∃ j : Z → Z, f = graphOn X j ∧ ∀ x ∈ X, j x ∈ Y := by
  classical
  let j (x : Z) := if h : x ∈ X then (k.1.2.2 x h).choose else ∅
  have h (x : Z) (a : x ∈ X) : Sieve.atGraph f x (j x) := by
    rw [show j x = _ from dite_eq_left a]
    exact (k.1.2.2 x a).choose_spec.1
  refine ⟨j,?_,fun x a => k.2 _ _ (h x a)⟩
  ext z
  constructor
  · intro hz
    obtain ⟨x,y,hx,e⟩ := k.1.2.1 z hz
    rw [pair_iff.mp e] at hz ⊢
    exact pair_graphOn.mpr ⟨hx,(isFunc_iff.mp (maps_iff.mp k).2).2.1 hz (at_iff.mp (h _ hx))⟩
  intro hz
  obtain ⟨x,hx,rfl⟩ := mem_graphOn.mp hz
  exact at_iff.mp (h _ hx)

theorem aligned {a b : List Z} (h : Sieve.params (Sieve.inside X) a) :
    Sieve.align (Sieve.atGraph (graphOn X j)) a b ↔ b = a.map j := by
  induction a generalizing b with
  | nil => cases b <;> simp [Sieve.align]
  | cons x l ih =>
    have k : x ∈ X := h _ (by simp)
    have u : Sieve.params (Sieve.inside X) l := fun y t => h y (List.mem_cons_of_mem _ t)
    cases b <;> simp [Sieve.align,at_iff,pair_graphOn,k,ih u]

theorem elementary :
    Sieve.elementary M X Y f P ↔ M f ∧ ∃ j, f = graphOn X j ∧ Elementary P X Y j := by
  constructor
  · rintro ⟨k,_,e⟩
    obtain ⟨j,rfl,t⟩ := represent k
    refine ⟨k.1.1,j,rfl,t,?_⟩
    intro n p v hv
    have d := (ofFn_params v (Sieve.inside X)).mpr hv
    have l : Sieve.align (Sieve.atGraph (graphOn X j)) (List.ofFn v) (List.ofFn (j ∘ v)) :=
      (aligned d).mpr List.map_ofFn.symm
    exact (sat_encode p v Fin.val (List.ofFn v) (fun i => by simp) (P := P)).symm.trans
      ((e _ _ _ d l).trans (sat_encode p (j ∘ v) Fin.val _ (fun i => by simp)))
  rintro ⟨k,j,rfl,e⟩
  have g := is_graphOn X j
  refine ⟨⟨⟨k,g.2⟩,?_⟩,?_,?_⟩
  · intro x y h
    obtain ⟨a,rfl⟩ := pair_graphOn.mp (at_iff.mp h)
    exact e.maps a
  · intro x y z a b
    obtain ⟨hx,rfl⟩ := pair_graphOn.mp (at_iff.mp a)
    obtain ⟨hy,l⟩ := pair_graphOn.mp (at_iff.mp b)
    let v : Fin 2 → Z := ![x,y]
    have k : InModel X v := by intro i; fin_cases i; exact hx; exact hy
    exact (e.2 2 (.eq 0 1) v k).mpr l
  intro p a b h q
  rw [(aligned h).mp q]
  have t := e.2 a.length (translate p (List.finRange _)) a.get ((enum_params _ _).mp h)
  rw [sat_translate,sat_translate,enum_list,←List.map_map,enum_list] at t
  exact t

end
end VerificationMaster
