import V3Main.Club
import Foundations.HullRules
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Limit.Packing UniversalDet.MitchellChoice UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Collapse CanonicalContinuum.Definition
variable {D W G M P R B C X A I J F S H K p q r x y z i j t k a b : Z}
variable {α β γ δ κ ε η : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Ω₀" => Ordinal.omega0

open CanonicalContinuum.Arithmetic CanonicalContinuum.Matrix CanonicalContinuum.Labels
open V3Reflection UniversalDet.OrdinalDefinition
variable {T Y c : Z}
open UniversalDet.Search.Code.Small CanonicalContinuum.Long
variable {L E U V q₀ : Z}
local notation "w₀" => omegaZ

open Tracks

open CanonicalContinuum.Gap CanonicalContinuum.Coding UniversalDet.Foundations.Levy

variable {P₁ P₂ : Z → Prop}


open UniversalDet.Foundations UniversalDet.Foundations.Tower
variable {O : Z}

theorem changeTarget (s : L ⊆ K) (h : IsFunc I L F) : IsFunc I K F := by
  refine ⟨?_,h.2⟩
  intro x a
  obtain ⟨i,hi,y,b,rfl⟩ := mem_prod.mp (h.1 a)
  exact pair_mem_prod.mpr ⟨hi,s b⟩

def snoc (w K p a q : Z) :=
  ∃ i ∈ w, IsFunc i K p ∧ pair i a ∈ q ∧ (∀ t ∈ p, t ∈ q) ∧
    ∀ t ∈ q, t = pair i a ∨ t ∈ p

theorem snoc_iff : snoc w₀ K p a q ↔
    ∃ n : ℕ, IsFunc (natZ n) K p ∧ q = insert (pair (natZ n) a) p := by
  constructor
  · rintro ⟨i,b,t,h,l,u⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases b
    refine ⟨n,t,?_⟩
    ext x
    rw [mem_insert_iff]
    exact ⟨u _,by rintro (rfl|d); exact h; exact l _ d⟩
  rintro ⟨n,t,rfl⟩
  exact ⟨_,natZ_in_omega _,t,mem_insert _ _,fun _ b => mem_insert_of_mem _ b,
    fun _ j => mem_insert_iff.mp j⟩

theorem snoc_single (h : snoc w₀ K p a q) (l : snoc w₀ K p a r) : q = r := by
  obtain ⟨i,c,rfl⟩ := snoc_iff.mp h
  obtain ⟨j,d,rfl⟩ := snoc_iff.mp l
  rw [equal_length c d]

theorem end_entry {n : ℕ} (h : IsFunc (natZ (n+1)) K p) :
    ∃ q a, IsFunc (natZ n) K q ∧ a ∈ K ∧ p = insert (pair (natZ n) a) q := by
  obtain ⟨a,v,_⟩ := h.2 _ (natZ_lt.mpr (Nat.lt_succ_self n))
  have i : natZ n ⊆ natZ (n+1) := sub (Nat.cast_le.mpr (Nat.le_succ n))
  refine ⟨_,a,take_function h i,(pair_mem_prod.mp (h.1 v)).2,?_⟩
  ext z
  rw [mem_insert_iff]
  constructor
  · intro l
    obtain ⟨_,b,_,_,rfl⟩ := mem_prod.mp (h.1 l)
    obtain ⟨j,r,rfl⟩ := natZ_cases b
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ r) with rfl|w
    · exact .inl (pair_inj.mpr ⟨rfl,isFunc_unique h l v⟩)
    exact .inr (take_pair.mpr ⟨l,natZ_lt.mpr w⟩)
  rintro (rfl|t)
  · exact v
  obtain ⟨_,_,_,_,rfl⟩ := mem_prod.mp ((take_function h i).1 t)
  exact (take_pair.mp t).1

theorem all_positions (m : ModelsZF M) (k : K ∈ M) (s : L ⊆ K) (l : L ⊆ H)
    (o : w₀ ⊆ H) (c : ∀ p ∈ H, ∀ a ∈ H,
       (∃ q ∈ K ∪ Positions M K, snoc w₀ K p a q) → ∃ q ∈ H, snoc w₀ K p a q) :
    Positions M L ⊆ H := by
  intro p a
  obtain ⟨v,i,b,f⟩ := mem_sep.mp a
  obtain ⟨n,rfl⟩ := omegaZ_cases b
  clear a v b
  induction n generalizing p with
  | zero =>
    have e : p = ∅ := by
      ext y
      constructor
      · intro t
        obtain ⟨_,u,_⟩ := mem_prod.mp (f.1 t)
        obtain ⟨_,q,_⟩ := natZ_cases u
        omega
      exact fun h => (notMem_empty _ h).elim
    rw [e]
    exact o (by simpa [natZ] using natZ_in_omega 0)
  | succ n ih =>
    obtain ⟨q,x,g,xl,eq⟩ := end_entry f
    have y := mem_union.mpr (.inr (mem_sep.mp (Referee.fixed_of m k (changeTarget s f))).1 :
      p ∈ K ∨ p ∈ Positions M K)
    have t := (snoc_iff (K := K)).mpr ⟨n,changeTarget s g,eq⟩
    obtain ⟨z,u,w⟩ := c q (ih g) _ (l xl) ⟨_,y,t⟩
    exact snoc_single w t ▸ u

theorem Club.find (c : Club M K P₁) (m : ModelsZFC M) (k : K ∈ M) (s : w₀ ⊆ K)
    (x : X ∈ M) (b : X ⊆ K) (v : Lists M w₀ X) :
    ∃ L, Small M K L ∧ X ⊆ L ∧ P₁ L := by
  obtain ⟨F,f,h,g⟩ := c
  let W := K ∪ Positions M K
  have y : W ∈ M := m.1.un k (positions_in m.1 k)
  have q : K ⊆ W := fun _ z => mem_union.mpr (.inl z)
  let T : Rule3 (Fin 2) := fun _ r => snoc (r 0) (r 1)
  have ct : Described3 T := by
    intro ι a i j z
    unfold T snoc
    firstOrder
  let E : Rule3 (Fin 1) := fun _ r x y z => pair (pair x y) z ∈ r 0
  have ce : Described3 E := by intro ι a i j z; exact Limit.pair_link _ _ _ _
  have t := Hull.Require.witnesses m y ct
    (v' := ![w₀,K]) (by intro i; fin_cases i; exact m.1.omega_mem; exact k)
  have e := Hull.Require.witnesses m y ce (v' := fun _ => F) (fun _ => f)
  have i := count_of_lists m.1 x (show X ⊆ W from fun _ z => q (b z)) v
  have a := count_of_lists m.1 m.1.omega_mem (show w₀ ⊆ W from fun _ z => q (s z))
    (Lists.idle m.1 m.1.omega_mem)
  obtain ⟨H,r,l,z,u⟩ := Hull.Require.sample m y (Hull.Require.and m t e) (count_binary m i a)
  have wh : w₀ ⊆ H := fun _ d => l (mem_union.mpr (.inr d))
  have sub : H ∩ K ⊆ K := fun _ d => (mem_inter.mp d).2
  have sub' : H ∩ K ⊆ H := fun _ d => (mem_inter.mp d).1
  have d : Small M K (H ∩ K) := ⟨m.1.intersection (countable_parts r).1 k,sub,
    fun _ j => mem_inter.mpr ⟨wh j,s j⟩,(lists_of_count m.1 r).adjust (fun _ t => t) sub'⟩
  refine ⟨_,d,fun _ t => mem_inter.mpr ⟨l (mem_union.mpr (.inl t)),b t⟩,g _ d ?_⟩
  intro n j p a x rx e
  obtain ⟨o,ho,ep⟩ := u _ (wh j) p (all_positions m.1 k sub sub' wh z a) ⟨x,q rx,e⟩
  exact mem_inter.mpr ⟨isFunc_unique h ep e ▸ ho,rx⟩

theorem Club.exists (c : Club M K P₁) (m : ModelsZFC M) (k : K ∈ M) (s : w₀ ⊆ K) :
    ∃ L, Small M K L ∧ P₁ L := by
  obtain ⟨L,b,_,h⟩ := c.find m k s m.1.omega_mem s (Lists.idle m.1 m.1.omega_mem)
  exact ⟨L,b,h⟩

end
end V3Main
