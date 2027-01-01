import Foundations.BandMove

/-! Use the range of one countable sample throughout a play. The
range is closed under evaluation and restriction of graphs. It also
provides witnesses to membership tests with parameters in the range. -/
namespace UniversalDet.Foundations.Band
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
open Limit.Packing

structure Supply (B : Z) : Prop where
  pair : ∀ {x y}, x ∈ B → y ∈ B → ZFSet.pair x y ∈ B
  parts : ∀ {x y}, ZFSet.pair x y ∈ B → x ∈ B ∧ y ∈ B
  nat : ∀ n, natZ n ∈ B
  eval : ∀ {F x y}, F ∈ B → x ∈ B → UniqueValues F → ZFSet.pair x y ∈ F → y ∈ B
  pick : ∀ {F x A}, F ∈ B → x ∈ B → A ∈ B →
    (∃ y ∈ A, ZFSet.pair x y ∈ F) → ∃ y ∈ B, y ∈ A ∧ ZFSet.pair x y ∈ F
  restrict : ∀ {Q A} {k : Z → Z}, graphOn Q k ∈ B → A ∈ B → A ⊆ Q → graphOn A k ∈ B

abbrev pool (H T : Z) (ρ : Z → Z) := values H T (graphOn H ρ)

theorem pool_iff (e : Elementary (fun _ => False) H T ρ) : x ∈ pool H T ρ ↔ ∃ y ∈ H, ρ y = x := by
  constructor
  · intro i
    obtain ⟨_,_,t,g⟩ := mem_sep.mp i
    exact ⟨_,t,(pair_graphOn.mp g).2.symm⟩
  rintro ⟨_,i,rfl⟩
  exact mem_sep.mpr ⟨e.maps i,_,i,pair_graphOn.mpr ⟨i,rfl⟩⟩

theorem restrict_pool (h : ModelsZF H) (t : ModelsZF T) (e : Elementary (fun _ => False) H T ρ)
    (g : graphOn Q k ∈ pool H T ρ) (a : A ∈ pool H T ρ) (s : A ⊆ Q) :
    graphOn A k ∈ pool H T ρ := by
  obtain ⟨G,p,r⟩ := (pool_iff e).mp g
  obtain ⟨D,u,rfl⟩ := (pool_iff e).mp a
  have c : Expressible (fun W (v : Fin 2 → Z) =>
    ∃ F ∈ W, (∀ z ∈ F, z ∈ v 0 ∧ ∃ x ∈ v 1, ∃ y ∈ W, z = ZFSet.pair x y) ∧
      ∀ x ∈ v 1, ∀ y ∈ W, ZFSet.pair x y ∈ v 0 → ZFSet.pair x y ∈ F) := by firstOrder
  have v := c.transfer e h.trans t.trans ![G,D] (by intro i; fin_cases i; exact p; exact u)
  have b := e.maps p
  rw [r] at b
  have z := t.restrictGraph b (e.maps u) s
  obtain ⟨F,f,q⟩ := v.mpr (by
    refine ⟨_,z,?_,?_⟩
    · intro y j
      obtain ⟨_,i,rfl⟩ := mem_graphOn.mp j
      exact ⟨(show _ ∈ ρ G from r.symm ▸ pair_graphOn.mpr ⟨s i,rfl⟩),_,i,_,snd_in t.trans (t.trans _ z j),rfl⟩
    intro x i y _ j
    change ZFSet.pair x y ∈ ρ G at j
    rw [r] at j
    exact pair_graphOn.mpr ⟨i,(pair_graphOn.mp j).2⟩)
  have c' : Expressible (fun W (v : Fin 3 → Z) =>
    (∀ z ∈ v 2, z ∈ v 0 ∧ ∃ x ∈ v 1, ∃ y ∈ W, z = ZFSet.pair x y) ∧
      ∀ x ∈ v 1, ∀ y ∈ W, ZFSet.pair x y ∈ v 0 → ZFSet.pair x y ∈ v 2) := by firstOrder
  have w := (c'.transfer e h.trans t.trans ![G,D,F]
    (by intro i; fin_cases i; exact p; exact u; exact f)).mp q
  refine (pool_iff e).mpr ⟨_,f,?_⟩
  ext x
  constructor
  · intro i
    obtain ⟨l,_,b,_,_,rfl⟩ := w.1 _ i
    change _ ∈ ρ G at l
    rw [r] at l
    exact pair_graphOn.mpr ⟨b,(pair_graphOn.mp l).2⟩
  intro i
  obtain ⟨_,a,rfl⟩ := mem_graphOn.mp i
  exact w.2 _ a _ (snd_in t.trans (t.trans _ z i)) (show _ ∈ ρ G from r.symm ▸ pair_graphOn.mpr ⟨s a,rfl⟩)

end
end UniversalDet.Foundations.Band
