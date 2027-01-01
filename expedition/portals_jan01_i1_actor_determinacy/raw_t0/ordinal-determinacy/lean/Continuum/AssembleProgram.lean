import Continuum.OrdinalProgram
namespace CanonicalContinuum.Referee
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}

theorem Child.lift (w : Child H r i x) (e : H ⊆ G) : Child G r i x :=
  let ⟨_,a,b⟩ := w
  ⟨_,a,e b⟩

theorem Instruction.lift (w : Instruction M K F H r i x) (e : H ⊆ G) :
    Instruction M K F G r i x := by
  rcases w with p|⟨_,q,_,v,_,j,_,s,_,l,u,_,a,_,b,_,c,_,d,t₁,t₂,t₃,t₄,g⟩
  · exact .inl p
  exact .inr ⟨_,q,_,v,_,j,_,s,_,l,u,_,a,_,b,_,c,_,d,t₁.lift e,t₂.lift e,t₃.lift e,t₄.lift e,g⟩

theorem Valid.join (u : Valid M K F H) (v : Valid M K F G) : Valid M K F (H ∪ G) := by
  intro r a i b x c t
  rcases mem_union.mp t with h|h
  · exact (u _ a _ b _ c h).lift (fun _ y => mem_union.mpr (.inl y))
  exact (v _ a _ b _ c h).lift (fun _ y => mem_union.mpr (.inr y))

theorem Valid.add (u : Valid M K F H) (m : ModelsZF M) (h : H ∈ M) (a : r ∈ M)
    (b : i ∈ M) (c : x ∈ M) (w : Instruction M K F H r i x) : Computes M K F i x := by
  refine ⟨_,m.adjoin (m.ordered (m.ordered a b) c) h,?_,r,a,mem_insert _ _⟩
  intro j t k s y l e
  rcases mem_insert_iff.mp e with p|p
  · obtain ⟨d,rfl⟩ := pair_inj.mp p
    obtain ⟨rfl,rfl⟩ := pair_inj.mp d
    exact w.lift (fun _ y => mem_insert_of_mem _ y)
  exact (u _ t _ s _ l p).lift (fun _ y => mem_insert_of_mem _ y)

def Reached (M K F x : Z) := ∃ i ∈ K, Computes M K F i x

theorem combine (m : ModelsZF M) (l : K ∈ M) (w : omegaZ ⊆ K) (f : Full K F)
    (pa : Reached M K F a) (pb : Reached M K F b) (pc : Reached M K F c) (pd : Reached M K F d)
    (v : x ∈ M) (h : rules M a b c d x) : Reached M K F x := by
  obtain ⟨i₁,h₁,H₁,u₁,v₁,r₁,t₁,e₁⟩ := pa
  obtain ⟨i₂,h₂,H₂,u₂,v₂,r₂,t₂,e₂⟩ := pb
  obtain ⟨i₃,h₃,H₃,u₃,v₃,r₃,t₃,e₃⟩ := pc
  obtain ⟨i₄,h₄,H₄,u₄,v₄,r₄,t₄,e₄⟩ := pd
  obtain ⟨n,k⟩ := named_total h
  have g := w (natZ_in_omega n)
  obtain ⟨i,p,z⟩ := f.node g h₁ h₂ h₃ h₄
  have r := m.adjoin t₁ (m.adjoin t₂ (m.pair _ t₃ _ t₄))
  refine ⟨i,p,((v₁.join v₂).join (v₃.join v₄)).add m
    (m.un (m.un u₁ u₂) (m.un u₃ u₄)) r (m.trans _ l p) v ?_⟩
  exact .inr ⟨_,g,_,h₁,_,h₂,_,h₃,_,h₄,z,
    _,snd_in m.trans (m.trans _ u₁ e₁),_,snd_in m.trans (m.trans _ u₂ e₂),
    _,snd_in m.trans (m.trans _ u₃ e₃),_,snd_in m.trans (m.trans _ u₄ e₄),
    ⟨r₁,by simp,by simp [e₁]⟩,⟨r₂,by simp,by simp [e₂]⟩,
    ⟨r₃,by simp,by simp [e₃]⟩,⟨r₄,by simp,by simp [e₄]⟩,k⟩

end
end CanonicalContinuum.Referee
