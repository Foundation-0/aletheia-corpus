import Continuum.MarkPositive
namespace CanonicalContinuum.Reflection
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
open CanonicalContinuum.Seeds
variable {s : OrdinaryTower M δ} {e G H p q r u v z a b c L₁ J : Z}
local notation "Θ" => β.toZFSet
local notation "V₁" => extension M G

/-- An ω₁-sized hull. At each countable stage intersect all closed
samples containing that initial segment. Each resulting row is countable. -/
theorem hull (m : ModelsZFC M) (n : Next M Ordinal.omega0 α) (w : W ∈ M) (sub : Λ ⊆ W)
    {Z' : Z → Prop} (req : Hull.Require M W Z') :
    ∃ H ∈ M, H ⊆ W ∧ Λ ⊆ H ∧ Lists M Λ H ∧ Z' H := by
  obtain ⟨R,r,c⟩ := req
  let J := Tower.joint M W R
  let F := filterPairs (prod Λ W) fun i x =>
    ∀ A ∈ J, (∀ y ∈ i, y ∈ A) → x ∈ A
  let H := W.sep fun x => ∃ i ∈ Λ, pair i x ∈ F
  have b := joint_club m w r
  have u : F ∈ M := by
    have e : Expressible (fun _ (v : Three (Fin 1) → Z) =>
        ∀ A ∈ v (some (some (some 0))), (∀ y ∈ v (some none), y ∈ A) → v none ∈ A) := by
      firstOrder
    have g : InModel M ![J] := by intro i; fin_cases i; exact b.member
    exact Long.filter_in m.1 (m.1.product n.mem w) e g (fun _ _ _ => Iff.rfl)
  have y : H ∈ M := by
    have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
        ∃ i ∈ v (some 0), pair i (v none) ∈ v (some 1)) := by firstOrder
    exact e.sep m.1 w ![Λ,F] (by intro i; fin_cases i; exact n.mem; exact u)
  have i := n.above m.1 m.1.omega_mem
  have z := (Limit.noLast_iff _).mpr ((n.initial m.1 m.1.omega_mem).limit m.1 i.le)
  have o := isOrdinal_toZFSet α
  have t : F ∈ Width.Thin M Λ Λ W := by
    apply (Width.thin_iff m.1 n.mem n.mem w
      ⟨_,sub (Ordinal.toZFSet_mem_toZFSet_iff.mpr i)⟩).mpr
    refine ⟨⟨by unfold F filterPairs; exact sep_subset,u⟩,?_⟩
    intro a k
    have l := (first_club m n).domain k
    obtain ⟨A,h,e⟩ := b.cofinal a (count_of_lists m.1 (m.1.trans _ n.mem k)
      (fun _ j => sub (o.mem_trans j k)) (lists_of_count m.1 l))
    apply (lists_of_count m.1 (b.domain h)).adjust (Limit.Packing.sub i.le)
    exact fun _ f => (pair_filterPairs.mp (mem_sep.mp f).2).2 A h (fun _ a => e a)
  refine ⟨H,y,sep_subset,?_,Width.compress m n.mem w i.le t y (fun _ e => (mem_sep.mp e).2),
    c H sep_subset ?_⟩
  · intro x h
    obtain ⟨a,k,l⟩ := z.2 _ h
    exact mem_sep.mpr ⟨sub h,a,k,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨k,sub h⟩,
      fun _ _ j => j _ l⟩⟩
  intro G f x h y k z l e
  obtain ⟨_,a,ha,aa⟩ := mem_sep.mp h
  obtain ⟨_,d,hd,dd⟩ := mem_sep.mp k
  have both : ∃ v ∈ Λ, a ⊆ v ∧ d ⊆ v := by
    rcases (o.mem ha).mem_trichotomous (o.mem hd) with s|s|s
    · exact ⟨d,hd,(o.mem hd).isTransitive _ s,fun _ k => k⟩
    · subst d; exact ⟨a,ha,fun _ k => k,fun _ k => k⟩
    exact ⟨a,ha,fun _ k => k,(o.mem ha).isTransitive _ s⟩
  obtain ⟨v,hv,sa,sd⟩ := both
  refine mem_sep.mpr ⟨l,v,hv,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hv,l⟩,?_⟩⟩
  intro A t g
  exact (mem_sep.mp t).2 _ f _ ((pair_filterPairs.mp aa).2 _ t (fun _ h => g _ (sa h)))
    _ ((pair_filterPairs.mp dd).2 _ t (fun _ h => g _ (sd h))) _ l e

end
end CanonicalContinuum.Reflection
