import SmallRange.Agreement

namespace VerificationMaster.SmallRange
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
variable {M D N I K A B S R X Y F G U u v s t a b z x y i j : Z} {κ α β : Ord} {ι : Type}
open Classical
set_option maxHeartbeats 1000000

open Limit.Packing
namespace Test

def List (M b X : Z) :=
  ¬ (∃ x ∈ X, x = x) ∨ ∃ G ∈ M, IsFunc b X G ∧ ∀ x ∈ X, ∃ i ∈ b, pair i x ∈ G

theorem list_iff (m : ModelsZF M) (a : b ∈ M) (h : X ∈ M) :
    List M b X ↔ Lists M b X := by
  constructor
  · rintro (e|⟨G,g,t,s⟩)
    · exact ⟨_,m.empty,fun _ _ _ k => (notMem_empty _ k).elim,fun x t => (e ⟨x,t,rfl⟩).elim⟩
    exact ⟨G,g,(isFunc_iff.mp t).2.1,s⟩
  intro l
  by_cases n : X.Nonempty
  · obtain ⟨x,t⟩ := n
    obtain ⟨G,k,p,u⟩ := l
    refine .inr ⟨_,TA.pad_mem m a h k t,TA.pad_func p t,?_⟩
    intro y w
    obtain ⟨i,r,s⟩ := u y w
    exact ⟨_,r,TA.pad_keeps r w s⟩
  exact .inl fun ⟨x,t,_⟩ => n ⟨x,t⟩

def Sub (I X : Z) := ∀ i ∈ X, i ∈ I

theorem sub_iff : Sub I X ↔ X ⊆ I :=
  ⟨fun t _ => t _,fun h _ t => h t⟩

def Max (M I U : Z) := (∀ A ∈ U, Sub I A) ∧
  ∀ A ∈ M, Sub I A → A ∈ U ∨ ∃ B ∈ U, Opposite I A B

theorem max_iff (m : ModelsZF M) (u : U ∈ M) : Max M I U ↔
    U ⊆ powers M I ∧ Total M I U := by
  unfold Max
  simp only [sub_iff,opposite_iff,exists_eq_right]
  exact ⟨fun ⟨a,b⟩ => ⟨fun _ e => mem_powers.mpr ⟨m.trans _ u e,a _ e⟩,
    fun _ e => b _ (mem_powers.mp e).1 (mem_powers.mp e).2⟩,
    fun ⟨a,b⟩ => ⟨fun _ e => (mem_powers.mp (a e)).2,
      fun _ h s => b _ (mem_powers.mpr ⟨h,s⟩)⟩⟩

def Law (M I U : Z) := Max M I U ∧ ∃ w ∈ M, Seed.Omega w ∧
  ∀ s ∈ M, (∀ A ∈ s, Sub I A) → List M w s → ∃ i ∈ I, Hits U s i

theorem law_iff (m : ModelsZF M) (a : I ∈ M) (u : U ∈ M) : Law M I U ↔ IsMeasure M I U := by
  rw [Law,max_iff m u]
  constructor
  · rintro ⟨⟨s,d⟩,w,_,e,t⟩
    obtain rfl := Seed.omega_iff.mp e
    apply from_tests m a u s d
    intro x h
    have k := countable_parts h
    exact t x k.1 (fun _ l => sub_iff.mpr (mem_powers.mp (k.2 l)).2)
      ((list_iff m m.omega_mem k.1).mpr (lists_of_count h m))
  intro f
  refine ⟨⟨f.onAlgebra,f.decides⟩,_,m.omega_mem,Seed.omega_iff.mpr rfl,?_⟩
  intro s h _ t
  have p := count_of_lists m h (show s ⊆ s from fun _ u => u)
    ((list_iff m m.omega_mem h).mp t)
  obtain ⟨X,k,w⟩ := f.common m p
  obtain ⟨i,l⟩ := f.nonempty k
  exact ⟨i,(f.parts k).2 l,fun _ e a => w _ e a l⟩

def Reg (M K : Z) := Listing.OrdinalTest K ∧ Limit.NoLast K ∧ Rows.Initial M K ∧ Rows.Regular M K

theorem reg_iff (m : ModelsZF M) (k : K ∈ M) : Reg M K ↔ Regular M K := by
  constructor
  · rintro ⟨o,l,i,r⟩
    have e := (Listing.ordinal_iff.mp o).toZFSet_rank_eq
    let κ := K.rank
    have y : κ.toZFSet = K := e
    refine ⟨κ,e.symm,(Rows.initial_iff (y.symm ▸ k)).mp ?_,?_,Rows.regular_iff.mp ?_⟩
    · rwa [y]
    · exact Ordinal.omega0_le_of_isSuccLimit ((Limit.noLast_iff _).mp (y.symm ▸ l))
    rwa [y]
  rintro ⟨κ,rfl,c,b,r⟩
  exact ⟨Listing.ordinal_iff.mpr (isOrdinal_toZFSet _),(Limit.noLast_iff _).mpr (c.limit m b),
    (Rows.initial_iff c.1).mpr c,Rows.regular_iff.mpr r⟩

theorem law_code (i u : ι) : Expressible fun M v => Law M (v i) (v u) := by
  unfold Law Max Sub List TA.Hits Opposite
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  firstOrder

theorem reg_code (k : ι) : Expressible fun M v => Reg M (v k) := by
  unfold Reg Listing.OrdinalTest Limit.NoLast
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj
  · firstOrder
  exact (Rows.initial_code _).conj (Rows.regular_code _)
end Test

end
end VerificationMaster.SmallRange
