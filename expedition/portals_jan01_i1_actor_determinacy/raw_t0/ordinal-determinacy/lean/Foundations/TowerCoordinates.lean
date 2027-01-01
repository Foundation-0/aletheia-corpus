import Foundations.TowerMaintain

/-! Conditions on the larger sample. Constant functions retain its
old elements, the identity includes the new coordinates, and the
restriction of every sampled graph to K is sampled as well. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}

def ambient (M K : Z) := K.powerset ∩ M

theorem lower (m : ModelsZF M) (hk : K ∈ M) (k : K.IsTransitive) : K ⊆ ambient M K :=
  fun _ r => mem_inter.mpr ⟨mem_powerset.mpr (fun _ t => k _ r t),m.trans _ hk r⟩

theorem Stage.level (s : Stage M K W) : ambient M K ∈ W := by
  have e : ambient M K = K.powerset ∩ W := by
    ext x
    rw [ambient,mem_inter,mem_inter]
    exact ⟨fun ⟨l,r⟩ => ⟨l,s.subsets _ s.cut _ r (mem_powerset.mp l)⟩,
      fun ⟨l,r⟩ => ⟨l,s.old r⟩⟩
  rw [e]
  exact s.large.power _ s.cut

def unitMap (K : Z) := filterPairs (prod K K) fun x y => x = y

theorem Stage.identity (s : Stage M K W) : unitMap K ∈ book M K W := by
  have h := s.old s.cut
  have p : unitMap K ∈ M := s.model.1.filter (s.model.1.product h h) _ (fun _ : Fin 1 => K)
    (fun _ => h) (.eq (some none) none) (fun _ _ _ _ _ _ => Iff.rfl)
  refine book_iff.mpr ⟨p,?_,?_⟩
  · intro z e
    have t : z ∈ prod K K := by unfold unitMap filterPairs at e; exact (mem_sep.mp e).1
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp t
    exact pair_mem_prod.mpr ⟨hx,s.sub hy⟩
  intro x hx
  exact ⟨_,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hx,hx⟩,rfl⟩,
    fun _ k => (pair_filterPairs.mp k).2.symm⟩

def Prepared (M K W a : Z) :=
  unitMap K ∈ a ∧
  (∀ y ∈ a, ∃ f ∈ a, f ∈ book M K W ∧ ∀ x ∈ K, pair x y ∈ f) ∧
  ∀ f ∈ a, f ∈ book M K W → f ∩ prod K K ∈ a

theorem Stage.prepare (s : Stage M K W) : Sustains M K W (Prepared M K W) := by
  have m := s.model
  have k := s.old s.cut
  let T : Rule3 (Fin 2) := fun _ v y _ f => f ∈ v 0 ∧ ∀ x ∈ v 1, pair x y ∈ f
  have t : Described3 T := by
    intro β v y x f
    unfold T
    firstOrder
  have e : InModel M ![book M K W,K] := by
    intro i; fin_cases i; exact book_mem m.1 k s.member; exact k
  have u := s.answers t e (by
    intro y hy _ _
    have h : prod K {y} ∈ book M K W := by
      refine book_iff.mpr ⟨m.1.product k (m.1.sing (s.old hy)),?_,?_⟩
      · intro p hp
        obtain ⟨x,hx,z,hz,rfl⟩ := mem_prod.mp hp
        obtain rfl := mem_singleton.mp hz
        exact pair_mem_prod.mpr ⟨hx,hy⟩
      intro x hx
      exact ⟨_,pair_mem_prod.mpr ⟨hx,mem_singleton.mpr rfl⟩,fun _ g =>
        mem_singleton.mp (pair_mem_prod.mp g).2⟩
    exact ⟨_,s.functions h,h,fun _ hx => pair_mem_prod.mpr ⟨hx,mem_singleton.mpr rfl⟩⟩)
  let L : Rule3 (Fin 2) := fun _ v f _ b => f ∈ v 0 →
    (∀ p ∈ b, p ∈ f ∧ p ∈ v 1) ∧ ∀ p ∈ f, p ∈ v 1 → p ∈ b
  have l : Described3 L := by
    intro β v f x b
    unfold L
    firstOrder
  have z : InModel M ![book M K W,prod K K] := by
    intro i; fin_cases i; exact book_mem m.1 k s.member; exact m.1.product k k
  have r := s.answers l z (by
    intro f hf _ _
    exact ⟨_,s.large.intersection hf (s.large.product s.cut s.cut),fun _ =>
      ⟨fun _ p => mem_inter.mp p,fun _ a b => mem_inter.mpr ⟨a,b⟩⟩⟩)
  refine ((s.includes (s.functions s.identity)).and s (u.and s r)).mono ?_
  rintro a _ ⟨i,c,d⟩
  refine ⟨i,fun _ h => c _ h _ h,?_⟩
  intro f hf g
  obtain ⟨b,hb,v⟩ := d _ hf _ hf
  have p := v g
  have eq : b = f ∩ prod K K :=
    ZFSet.ext fun _ => Iff.trans ⟨p.1 _,fun h => p.2 _ h.1 h.2⟩ mem_inter.symm
  rwa [← eq]

end
end UniversalDet.Foundations.Tower
