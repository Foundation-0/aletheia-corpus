import Continuum.TaggedRule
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
variable {π : Z → Prop}
local notation "o₀" => natZ 0
local notation "w₀" => omegaZ
local notation "Good" => WinningRule seat M w₀ o₀ X A
local notation "Pool" => Stock seat M X A Y
local notation "Σ₀" => states seat M X A Y
open CanonicalContinuum.Matrix
local notation "H₀" => scripts seat M X A Y
local notation "Req" => Weak.request Σ₀ X H₀

def Link (B h H z r : Z) := (z = o₀ ∧ r = h) ∨ z = tag B h H r

theorem link_unique (a : Link B h H z r) (b : Link B h H z s) : r = s := by
  rcases a with ⟨rfl,rfl⟩|rfl <;> rcases b with ⟨e,rfl⟩|e
  · rfl
  · exact (tag_ne e.symm).elim
  · exact (tag_ne e).elim
  exact (tag_eq.mp e).2.2.2

theorem exit_rule (m : ModelsZF M) (l : Y ∈ M) (k : pair j x ∈ Req P i) :
    ∃ B ∈ Y, ∃ h ∈ B, ∃ H ∈ Y, Good B h H ∧
      ∃ r ∈ B, ∃ s ∈ B, Link B h H i r ∧ j = tag B h H s ∧ Message M H P r s x := by
  obtain ⟨B,b,h,v,H,d,a,r,f,s,g,e,t,u⟩ := entry k
  have y := tagged_iff (B := B) (H := H) m (m.trans _ l b) v (m.trans _ l d)
    (s := s) (z := j)
  refine ⟨B,b,h,v,H,d,a,r,f,s,g,?_,y.mp t,u⟩
  exact e.imp_right (tagged_iff m (m.trans _ l b) v (m.trans _ l d)).mp

theorem total_request (m : ModelsZF M) (v : X ∈ M) (l : Y ∈ M) (a : Pool)
    (p : List (Letter X)) (i : Letter Σ₀) : (Req (posZ p) i.val).Nonempty := by
  have e : ∃ B ∈ Y, ∃ h ∈ B, ∃ H ∈ Y, Good B h H ∧ ∃ r ∈ B, Link B h H i.val r := by
    rcases (state_iff m l).mp i.property with g|⟨B,b,h,y,H,t,u,r,c,k⟩
    · obtain ⟨B,b,h,y,H,t,u⟩ := a
      exact ⟨B,b,h,y,H,t,u,h,y,.inl ⟨g,rfl⟩⟩
    exact ⟨B,b,h,y,H,t,u,r,c,.inr k⟩
  obtain ⟨B,b,h,y,H,t,u,r,c,k⟩ := e
  obtain ⟨s,d,x,w,f⟩ := u.1 _ (natZ_in_omega _) _ (posZ_internal m v p)
    (posZ_isFunc p) r c
  have j : tag B h H s ∈ Σ₀ := (state_iff m l).mpr (.inr ⟨B,b,h,y,H,t,u,s,d,rfl⟩)
  refine ⟨_,enter m v p i.property j w ⟨B,b,h,y,H,t,u,r,c,s,d,?_,?_,f⟩⟩
  · exact k.imp_right (tagged_iff m (m.trans _ l b) y (m.trans _ l t)).mpr
  exact (tagged_iff m (m.trans _ l b) y (m.trans _ l t)).mpr rfl

def Joined (m : ModelsZF M) (v : Def M ZFSet.IsOrdinal X) (a : Def M ZFSet.IsOrdinal A)
    (u : Def M ZFSet.IsOrdinal Y) (e : Pool) : Weak.Program M X :=
  ⟨Σ₀,⟨o₀,(state_iff m u.1).mpr (.inl rfl)⟩,H₀,
    (states_def m (fun _ i => i) v a u seat).1,
    (scripts_def m (fun _ i => i) v a u seat).1,total_request m v.1 u.1 e⟩

theorem pair_def (m : ModelsZF M) (a : Def M π x) (d : Def M π y) :
    Def M π (pair x y) := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      v none = pair (v (some 0)) (v (some 1))) := by firstOrder
  exact Def.by_unique m (m.ordered a.1 d.1) e ![x,y]
    (by intro i; fin_cases i; exact a; exact d) (fun _ _ => Iff.rfl)

theorem joined_od (m : ModelsZF M) (v : Def M ZFSet.IsOrdinal X) (a : Def M ZFSet.IsOrdinal A)
    (u : Def M ZFSet.IsOrdinal Y) (e : Pool) : OD M (Joined m v a u e).code :=
  od_iff.mpr (pair_def m (states_def m (fun _ i => i) v a u seat)
    (pair_def m (zero_def m (fun _ i => i)) (scripts_def m (fun _ i => i) v a u seat)))

end
end CanonicalContinuum.Referee
