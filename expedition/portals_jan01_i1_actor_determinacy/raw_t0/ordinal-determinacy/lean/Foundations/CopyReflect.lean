import Foundations.CopyDescent

/-! Reflecting the action of a generated shift to a countable sample.
In particular no extra graph in the range of the sample is required
for the restriction to internal subsets of the small support. -/
namespace UniversalDet.Foundations.Copy
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}

theorem down (e : Elementary (fun _ => False) Q R j)
    (q : Q.IsTransitive) (r : ModelsZFC R) : ModelsZFC Q := by
  have c : Expressible (fun W (_ : Fin 0 → Z) => ∃ z ∈ W, Seed.Omega z) := by
    apply Expressible.bound
    exact Seed.omega_code _
  obtain ⟨_,u,h⟩ := (c.transfer e q r.1.trans Fin.elim0 (fun i => i.elim0)).mpr
    ⟨_,r.1.omega_mem,Seed.omega_iff.mpr rfl⟩
  exact Hull.down_model q r (Seed.omega_iff.mp h ▸ u) e

theorem down_inner (e : Elementary (fun _ => False) H T ρ)
    (h : H.IsTransitive) (t : T.IsTransitive) (q : Q ∈ H) (m : ModelsZFC (ρ Q)) :
    ModelsZFC Q :=
  down (restriction e h t q) ((trans e h t q).mpr m.1.trans) m

theorem reflect_graph (e : Elementary (fun _ => False) H T ρ)
    (h : H.IsTransitive) (t : T.IsTransitive) (q : Q ∈ H) (d : D ∈ H)
    (g : G ∈ H) (a : ρ G = graphOn (ρ Q) j)
    (v : Elementary (fun _ => False) (ρ Q) (ρ D) j) :
    ∃ k, G = graphOn Q k ∧ Elementary (fun _ => False) Q D k ∧
      ∀ z ∈ Q, ρ (k z) = j (ρ z) := by
  obtain ⟨k,rfl,b⟩ := decode ((encodes_iff e h t q d g).mpr (a.symm ▸ encode v))
  refine ⟨k,rfl,b,?_⟩
  intro z i
  have r := e.entry h t g (pair_graphOn.mpr ⟨i,rfl⟩)
  rw [a] at r
  exact (pair_graphOn.mp r).2

theorem restrict_image (e : Elementary (fun _ => False) H T ρ)
    (h : ModelsZF H) (t : T.IsTransitive) (q : Q ∈ H) (a : A ∈ H) (s : A ⊆ Q)
    (g : graphOn Q k ∈ H) (b : ρ (graphOn Q k) = graphOn (ρ Q) j) :
    ρ (graphOn A k) = graphOn (ρ A) j := by
  have z := h.restrictGraph g a s
  have c : Expressible (fun W (v : Fin 3 → Z) =>
    (∀ p ∈ v 2, p ∈ v 1 ∧ ∃ x ∈ v 0, ∃ y ∈ W, p = pair x y) ∧
      ∀ x ∈ v 0, ∀ y ∈ W, pair x y ∈ v 1 → pair x y ∈ v 2) := by firstOrder
  have u := (c.transfer e h.trans t ![A,graphOn Q k,graphOn A k]
    (by intro i; fin_cases i; exact a; exact g; exact z)).mp (by
      constructor
      · intro p l
        obtain ⟨_,i,rfl⟩ := mem_graphOn.mp l
        exact ⟨pair_graphOn.mpr ⟨s i,rfl⟩,_,i,_,snd_in h.trans (h.trans _ z l),rfl⟩
      intro x i y _ l
      exact pair_graphOn.mpr ⟨i,(pair_graphOn.mp l).2⟩)
  have sub : ρ A ⊆ ρ Q := by
    have l : Expressible (fun _ (v : Fin 2 → Z) => ∀ x ∈ v 0, x ∈ v 1) := by firstOrder
    exact fun _ i => (l.transfer e h.trans t ![A,Q]
      (by intro i; fin_cases i; exact a; exact q)).mp (fun _ l => s l) _ i
  ext p
  constructor
  · intro i
    obtain ⟨g',_,l,_,_,rfl⟩ := u.1 _ i
    change _ ∈ ρ (graphOn Q k) at g'
    rw [b] at g'
    exact pair_graphOn.mpr ⟨l,(pair_graphOn.mp g').2⟩
  intro i
  obtain ⟨x,l,rfl⟩ := mem_graphOn.mp i
  have i' : pair x (j x) ∈ ρ (graphOn Q k) := b.symm ▸ pair_graphOn.mpr ⟨sub l,rfl⟩
  exact u.2 x l _ (snd_in t (t _ (e.maps g) i')) i'

end
end UniversalDet.Foundations.Copy
