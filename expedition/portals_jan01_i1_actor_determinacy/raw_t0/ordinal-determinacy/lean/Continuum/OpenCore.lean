import Continuum.OpenGeneric
namespace CanonicalContinuum.Parameters
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0

theorem pairs (m : ModelsZF M) (a : Def M π A) (b : Def M π B) {S : Z → Z → Prop}
    (s : Pred M π (fun v : Env (Option Unit) => S (v none) (v (some ())))) :
    Def M π (filterPairs (prod A B) S) := by
  have e : Expressible (fun _ (v : Option (Option Unit) → Z) =>
      v (some (some ())) = pair (v (some none)) (v none)) := by firstOrder
  let f : Option Unit → Option (Option Unit) := fun i => i.elim (some none) (fun _ => none)
  have h : Class M π (filterPairs (prod A B) S) := by
    apply ((((Pred.of_code m e).conj (s.relabel f)).groundExists b.members
      (m.trans _ b.1)).groundExists a.members (m.trans _ a.1)).change
    intro v _
    change (∃ x ∈ A, ∃ y ∈ B, v () = pair x y ∧ S x y) ↔ _
    constructor
    · rintro ⟨_,u,_,w,l,p⟩
      rw [l]
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨u,w⟩,p⟩
    intro l
    have g : filterPairs (prod A B) S ⊆ prod A B := by unfold filterPairs; exact sep_subset
    obtain ⟨_,u,_,w,r⟩ := mem_prod.mp (g l)
    rw [r] at l
    exact ⟨_,u,_,w,r,(pair_filterPairs.mp l).2⟩
  exact h.capture m (m.product a.1 b.1) (by unfold filterPairs; exact sep_subset)

structure Core (M N : Z) : Prop where
  ambient : ModelsZF M
  inner : ModelsZF N
  inside : N ⊆ M
  contains : HOD M ⊆ N
  absorb : ∀ {A X : Z}, A ∈ N → OD M X → X ⊆ A → X ∈ N

theorem core (m : ModelsZF M) (a : OD M T) : Core M (hereditary M T) := by
  refine ⟨m,model m ((od_iff.mp a).enlarge (fun _ j => .inl j)),sub,?_,?_⟩
  · intro x h
    obtain ⟨_,B,b,u,p,t⟩ := mem_sep.mp h
    exact (member m).mpr ⟨_,b,u,fun y i => ⟨fun _ l => p _ i l,
      complete m ((od_iff.mp (t y i)).enlarge (fun _ j => .inl j))⟩⟩
  intro A X h o s
  exact introduce m a.1 ((od_iff.mp o).enlarge (fun _ j => .inl j))
    (fun _ i => trans m _ h (s i))

theorem Core.basis (c : Core M N) (b : Base N P R) (p : OD M P) (r : OD M R) :
    ∃ I, Basis M N P R I := by
  obtain ⟨I,d⟩ := numbers c.ambient (opens_od c.ambient p r)
    (fun _ i => ((open_iff c.ambient).mp i).2.2)
  exact ⟨I,c.ambient,b,p,r,d,fun o s => c.absorb b.order.conditions o s⟩

end
end CanonicalContinuum.Parameters
