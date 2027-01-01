import Continuum.ArrayProduct
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {E₀ : Expanded} {L₀ : Language}
local notation "J₀" => E₀.carrier
local notation "K₀" => world V J₀ I
open CanonicalContinuum.Definition
variable {π : Z → Prop} {n : ℕ} {C : Z}
variable {C₁ C₂ D₁ D₂ q₁ q₂ c d e f g h w : Z}
local notation "Y₀" => lists V I X

structure LabelSet (M S : Z) : Prop where
  model : ModelsZF M
  carrier : S ∈ M
  square : Lists M S (prod S S)
  two : ∃ a ∈ S, ∃ b ∈ S, a ≠ b

theorem labels (m : ModelsZF M) (h : M ⊆ V) (i : Κ ∈ M) (l : Ω₀ ≤ ρ)
    (x : X ∈ M) (o : omegaZ ⊆ X) (s : lists V Κ X ∈ M) :
    LabelSet M (lists V Κ X) ∧ Lists M (lists V Κ X) X := by
  obtain ⟨F,f,d⟩ := square_map m i l
  have a := sub l (natZ_in_omega 0)
  have b := sub l (natZ_in_omega 1)
  have k := array_values m h i x s a
  refine ⟨⟨m,s,array_product m h i x s a b (fun e =>
    Nat.one_ne_zero (natZ_inj.mp e)) f d,?_⟩,k⟩
  obtain ⟨G,_,v,z⟩ := k
  obtain ⟨p,r,t⟩ := z _ (o (natZ_in_omega 0))
  obtain ⟨q,w,u⟩ := z _ (o (natZ_in_omega 1))
  refine ⟨p,r,q,w,?_⟩
  rintro rfl
  exact Nat.one_ne_zero (natZ_inj.mp (v u t))

namespace LabelSet
variable (r₀ : LabelSet M S)
include r₀

theorem sing (x' : x ∈ M) : Lists M S ({x} : Z) := by
  obtain ⟨i,k,_⟩ := r₀.two
  refine ⟨_,r₀.model.sing (r₀.model.ordered (r₀.model.trans _ r₀.carrier k) x'),?_,?_⟩
  · intro j p q a b
    exact (pair_inj.mp ((mem_singleton.mp a).trans (mem_singleton.mp b).symm)).2
  intro p a
  obtain rfl := mem_singleton.mp a
  exact ⟨_,k,mem_singleton.mpr rfl⟩

theorem join (a : A ∈ M) (b : B ∈ M) (u : Lists M S A) (v : Lists M S B) :
    Lists M S (A ∪ B) := by
  have m := r₀.model
  have s := r₀.carrier
  obtain ⟨p,h,q,k,n⟩ := r₀.two
  obtain ⟨F,f,w,c⟩ := u
  obtain ⟨G,g,z,d⟩ := v
  let R := fun j y => ∃ i ∈ S, (j = pair p i ∧ pair i y ∈ F) ∨ (j = pair q i ∧ pair i y ∈ G)
  let T := filterPairs (prod (prod S S) (A ∪ B)) R
  have t : T ∈ M := by
    let r := fun i : Fin 5 => some (some (some i))
    have e : Expressible (fun _ (v : Three (Fin 5) → Z) =>
      ∃ i ∈ v (r 0), (v (some none) = pair (v (r 1)) i ∧ pair i (v none) ∈ v (r 3)) ∨
        (v (some none) = pair (v (r 2)) i ∧ pair i (v none) ∈ v (r 4))) := by firstOrder
    exact filter_in m (m.product (m.product s s) (m.un a b)) e
      (show InModel M ![S,p,q,F,G] by
        intro i; fin_cases i; exact s; exact m.trans _ s h; exact m.trans _ s k; exact f; exact g)
      (fun _ _ _ => Iff.rfl)
  refine r₀.square.chain ⟨T,t,?_,?_⟩ m s (m.product s s) (m.un a b)
  · intro j x y i l
    obtain ⟨_,_,_,e⟩ := pair_filterPairs.mp i
    obtain ⟨_,_,_,e'⟩ := pair_filterPairs.mp l
    rcases e with ⟨rfl,o⟩|⟨rfl,o⟩ <;> rcases e' with ⟨u,v⟩|⟨u,v⟩
    · obtain ⟨_,rfl⟩ := pair_inj.mp u
      exact w o v
    · exact (n (pair_inj.mp u).1).elim
    · exact (n (pair_inj.mp u).1.symm).elim
    obtain ⟨_,rfl⟩ := pair_inj.mp u
    exact z o v
  intro y l
  rcases mem_union.mp l with i|i
  · obtain ⟨j,d',r⟩ := c _ i
    have y' := pair_mem_prod.mpr ⟨h,d'⟩
    exact ⟨_,y',pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨y',l⟩,j,d',.inl ⟨rfl,r⟩⟩⟩
  obtain ⟨j,d',r⟩ := d _ i
  have y' := pair_mem_prod.mpr ⟨k,d'⟩
  exact ⟨_,y',pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨y',l⟩,j,d',.inr ⟨rfl,r⟩⟩⟩

theorem adjoin (a : A ∈ M) (b : x ∈ M) (u : Lists M S A) : Lists M S (insert x A) := by
  refine (r₀.join (r₀.model.sing b) a (r₀.sing b) u).adjust (fun _ i => i) ?_
  intro y i
  exact mem_union.mpr ((mem_insert_iff.mp i).imp_left mem_singleton.mpr)

theorem constants_list (a : X ∈ M) (b : Y ∈ M) (u : Lists M S X) (v : Lists M S Y) :
    Lists M S (constants X Y) := by
  have m := r₀.model
  have t := m.un a b
  exact r₀.adjoin (m.adjoin a (m.adjoin b t)) (base_mem m a b)
    (r₀.adjoin (m.adjoin b t) a (r₀.adjoin t b (r₀.join a b u v)))

end LabelSet
end
end CanonicalContinuum.Long
