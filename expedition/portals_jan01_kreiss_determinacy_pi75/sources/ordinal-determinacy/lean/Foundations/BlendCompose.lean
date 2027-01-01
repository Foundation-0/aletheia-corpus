import Foundations.BlendRules

/-! Composition and both projections on a club of samples of
the ambient operation space. -/
namespace UniversalDet.Foundations.Blend
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda
variable {Γ Δ σ τ u v : Z}

theorem projections (m : ModelsZFC M) (hu : U ∈ M) :
    (∃ f ∈ ops M U, ∀ x ∈ U, ∀ y ∈ U, Tower.Link f x y x) ∧
    (∃ f ∈ ops M U, ∀ x ∈ U, ∀ y ∈ U, Tower.Link f x y y) := by
  have h : InModel M ![] := fun i => i.elim0
  constructor
  · let T : Rule3 (Fin 0) := fun _ _ x _ z => z = x
    have c : Described3 T := by intro β r x y z; unfold T; firstOrder
    obtain ⟨f,hf,e⟩ := binary m hu hu c h (fun _ i _ _ => ⟨_,i,rfl⟩)
    refine ⟨_,hf,?_⟩
    intro x hx y hy
    obtain ⟨_,_,l⟩ := value hf hx hy
    exact (show _ = x from e _ hx _ hy _ l) ▸ l
  let T : Rule3 (Fin 0) := fun _ _ _ y z => z = y
  have c : Described3 T := by intro β r x y z; unfold T; firstOrder
  obtain ⟨f,hf,e⟩ := binary m hu hu c h (fun _ _ _ i => ⟨_,i,rfl⟩)
  refine ⟨_,hf,?_⟩
  intro x hx y hy
  obtain ⟨_,_,l⟩ := value hf hx hy
  exact (show _ = y from e _ hx _ hy _ l) ▸ l

theorem composed (m : ModelsZFC M) (hu : U ∈ M) (f : F ∈ ops M U) (g : G ∈ ops M U)
    (h : H ∈ ops M U) : ∃ L ∈ ops M U, Combine U F G H L := by
  let T : Rule3 (Fin 4) := fun _ r x y z =>
    ∃ a ∈ r 0, ∃ b ∈ r 0, Tower.Link (r 1) x y a ∧
      Tower.Link (r 2) x y b ∧ Tower.Link (r 3) a b z
  have c : Described3 T := by
    intro β r x y z
    unfold T
    iterate 2 apply Expressible.bounded
    iterate 2 apply Expressible.conj (Tower.link_code _ _ _ _)
    apply Tower.link_code
  have k : InModel M ![U,G,H,F] := by
    intro j; fin_cases j; exact hu; exact (book_iff.mp g).1; exact (book_iff.mp h).1; exact (book_iff.mp f).1
  obtain ⟨L,t,r⟩ := binary m hu hu c k (by
    intro x i y j
    obtain ⟨_,a,l⟩ := value g i j
    obtain ⟨_,b,s⟩ := value h i j
    obtain ⟨_,z,w⟩ := value f a b
    exact ⟨_,z,_,a,_,b,l,s,w⟩)
  refine ⟨_,t,?_⟩
  intro x i y j a _ b _ z _ l s w
  obtain ⟨_,_,n⟩ := value t i j
  obtain ⟨_,_,_,_,o,u,v⟩ := r _ i _ j _ n
  obtain rfl := isFunc_unique (book_iff.mp g).2 o l
  obtain rfl := isFunc_unique (book_iff.mp h).2 u s
  exact isFunc_unique (book_iff.mp f).2 v w ▸ n

theorem combine_code (u f a b g : ι) :
    Expressible (fun _ v => Combine (v u) (v f) (v a) (v b) (v g)) := by
  unfold Combine
  iterate 5 apply Expressible.boundedAll
  iterate 3 apply Expressible.impl (Tower.link_code _ _ _ _)
  apply Tower.link_code

theorem Room.algebra (ρ : Room M U W) :
    HoldsClub M W (fun a => Algebra U (a ∩ ops M U)) := by
  let T : Rule3 (Fin 2) := fun _ r f p z =>
    ∀ g ∈ r 0, ∀ h ∈ r 0, p = pair g h → Combine (r 1) f g h z
  have c : Described3 T := by
    intro β r x y z
    unfold T
    iterate 2 apply Expressible.boundedAll
    apply Expressible.impl (by firstOrder)
    apply combine_code
  have k : InModel M ![ops M U,U] := by intro i; fin_cases i; exact ρ.ops_mem; exact ρ.ground
  have m := ρ.model
  have w := ρ.member
  obtain ⟨l,r⟩ := projections m ρ.ground
  apply ((ρ.single l).and m w ((ρ.single r).and m w (ρ.paired.and m w (ρ.select c k)))).mono
  rintro a _ ⟨u,v,t,j⟩
  refine ⟨u,v,?_⟩
  intro f hf g hg h hh
  obtain ⟨_,x,y⟩ := composed m ρ.ground (mem_inter.mp hf).2 (mem_inter.mp hg).2 (mem_inter.mp hh).2
  obtain ⟨L,p,q⟩ := j _ (mem_inter.mp hf).1 _ (t _ hg _ hh) (by
    refine ⟨_,x,?_⟩
    intro _ _ _ _ e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact y)
  exact ⟨_,p,q _ (mem_inter.mp hg).2 _ (mem_inter.mp hh).2 rfl⟩

end
end UniversalDet.Foundations.Blend
