import Foundations.BandSupply

/-! A single internally countable sample supplies all required
evaluations, parameters and subgraphs. -/
namespace UniversalDet.Foundations.Band
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
open Limit.Packing

theorem supply (h : ModelsZF H) (t : ModelsZF T) (e : Elementary (fun _ => False) H T ρ) :
    Supply (pool H T ρ) := by
  refine ⟨?_,?_,fun n => (pool_iff e).mpr ⟨_,natZ_mem h n,Copy.number e h t.trans n⟩,
    ?_,?_,fun g a s => restrict_pool h t e g a s⟩
  · intro x y i l
    obtain ⟨_,a,rfl⟩ := (pool_iff e).mp i
    obtain ⟨_,b,rfl⟩ := (pool_iff e).mp l
    exact (pool_iff e).mpr ⟨_,h.ordered a b,e.ordered h.trans t.trans a b (h.ordered a b)⟩
  · intro x y i
    obtain ⟨_,a,g⟩ := (pool_iff e).mp i
    obtain ⟨p,q⟩ := Magidor.unpack e h.trans t.trans a g
    exact ⟨(pool_iff e).mpr p,(pool_iff e).mpr q⟩
  · intro F x y i l u g
    obtain ⟨G,a,rfl⟩ := (pool_iff e).mp i
    obtain ⟨b,r,rfl⟩ := (pool_iff e).mp l
    have c : Expressible (fun W (v : Fin 2 → Z) => ∃ z ∈ W, pair (v 0) z ∈ v 1) := by firstOrder
    obtain ⟨_,z,k⟩ := (c.transfer e h.trans t.trans ![b,G]
      (by intro i; fin_cases i; exact r; exact a)).mpr ⟨_,snd_in t.trans
        (t.trans _ (e.maps a) g),g⟩
    exact (pool_iff e).mpr ⟨_,z,u (e.entry h.trans t.trans a k) g⟩
  intro F x A i l b r
  obtain ⟨G,a,rfl⟩ := (pool_iff e).mp i
  obtain ⟨p,k,rfl⟩ := (pool_iff e).mp l
  obtain ⟨D,d,rfl⟩ := (pool_iff e).mp b
  have c : Expressible (fun _ (v : Fin 3 → Z) => ∃ z ∈ v 2, pair (v 0) z ∈ v 1) := by firstOrder
  obtain ⟨_,z,g⟩ := (c.transfer e h.trans t.trans ![p,G,D]
    (by intro i; fin_cases i; exact k; exact a; exact d)).mpr r
  have v := h.trans _ d z
  exact ⟨_,(pool_iff e).mpr ⟨_,v,rfl⟩,(e.mem v d).mp z,e.entry h.trans t.trans a g⟩

theorem enlarge (m : ModelsZFC M) (u : UnboundedSupercompacts M)
    (b : B ∈ M) (l : Lists M omegaZ B) :
    ∃ C, B ⊆ C ∧ Supply C ∧ ∃ H T ρ, Copy.Sample M C H T ρ := by
  obtain ⟨H,T,ρ,v⟩ := Copy.sample m u b l
  have t := Copy.up v.elem v.model v.trans
  exact ⟨pool H T ρ,fun _ a => (pool_iff v.elem).mpr (v.contains _ a),
    supply v.model.1 t.1 v.elem,H,T,ρ,v.member,v.model,v.trans,v.small,v.graph,
    v.elem,fun _ h => (pool_iff v.elem).mp h⟩

theorem Supply.graph (s : Supply B) (e : Elementary (fun _ => False) Q D j)
    (g : graphOn Q j ∈ B) (i : A ∈ Q) (a : A ∈ B) : j A ∈ B :=
  s.eval g a (isFunc_unique (Copy.encode e).1) (pair_graphOn.mpr ⟨i,rfl⟩)

theorem Supply.mark (s : Supply C) (l : Ladder M K B F)
    (t : F ∈ C) (p : a ∈ C) (h : Rung M K B F a I) : I ∈ C :=
  s.eval t p l.unique h.entry

end
end UniversalDet.Foundations.Band
