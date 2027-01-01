import Foundations.TowerFineness

/-! The seed really is j''X. For internally countable X this is j(X)
itself, giving the required action on ω and each natural number. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
variable {f h l : Rep M κ}

namespace Founded
variable (w : Founded M κ g)

theorem seed (hx : X ∈ rankIn M κ) :
    w.value (Rep.seed w.model.1 hx) = imageSupport w.map X := by
  ext z
  constructor
  · intro hz
    obtain ⟨f,t,rfl⟩ := w.value_iff.mp hz
    obtain ⟨x,r,k⟩ := w.toRun.regressive hx f (Event.mono t (fun _ h q => by
      rwa [Rep.get_seed _ _ h] at q))
    refine mem_range.mpr ⟨⟨_,r⟩,?_⟩
    change w.map x = w.value f
    rw [w.map_eq (w.model.1.trans _ (low hx) r),w.eq_value]
    exact Event.mono k (fun _ h l => (Rep.get_const _ _ _ h).trans l.symm)
  intro hz
  obtain ⟨x,rfl⟩ := mem_range.mp hz
  rw [w.map_eq (w.model.1.trans _ (low hx) x.property),w.mem_value]
  refine Event.mono (w.toRun.fine hx x.property) ?_
  intro a ha l
  rwa [Rep.get_const _ _ _ ha,Rep.get_seed _ _ ha]

theorem test (hx : X ∈ rankIn M κ) (ha : A ∈ M) (d : A ⊆ CountableIn M X) :
    imageSupport w.map X ∈ w.map A ↔ pair X A ∈ g := by
  rw [← w.seed hx,w.seed_test hx ha d]

theorem domain (hx : X ∈ rankIn M κ) :
    imageSupport w.map X ∈ w.map (CountableIn M X) :=
  (w.test hx (countable_in w.model.1 (low hx)) (fun _ e => e)).mpr (w.toRun.full hx)

theorem countable (hx : X ∈ rankIn M κ) (k : X ∈ CountableIn M X) :
    w.map X = imageSupport w.map X := by
  rw [← w.seed hx,w.map_eq (low hx),w.eq_value]
  refine ⟨_,_,w.toRun.club hx (singleton_club w.model.1 k),?_⟩
  intro a ha r
  rw [Rep.get_const _ _ _ ha,Rep.get_seed _ _ ha]
  exact (mem_singleton.mp r).symm

include w in
theorem low_omega : omegaZ ∈ rankIn M κ := (Magidor.cut w.model.1 w.card).omega_mem

theorem nat (n : ℕ) : w.map (natZ n) = natZ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have r := (Magidor.cut w.model.1 w.card).trans _ w.low_omega (natZ_in_omega n)
    have l : natZ n ⊆ omegaZ := fun _ k =>
      (isOrdinal_toZFSet _).mem_trans k (natZ_in_omega n)
    have t := (Limit.Packing.Lists.idle w.model.1 w.model.1.omega_mem).adjust (fun _ z => z) l
    rw [w.countable r (count_of_lists w.model.1 (low r) (fun _ e => e) t)]
    ext x
    constructor
    · intro k
      obtain ⟨⟨y,hy⟩,rfl⟩ := mem_range.mp k
      obtain ⟨j,hj,rfl⟩ := index_lt hy
      change w.map (natZ j) ∈ natZ n
      rwa [ih _ hj]
    intro k
    obtain ⟨j,hj,rfl⟩ := index_lt k
    exact mem_range.mpr ⟨⟨_,k⟩,ih _ hj⟩

theorem omega : w.map omegaZ = omegaZ := by
  have h := w.model.1.omega_mem
  rw [w.countable w.low_omega (count_of_lists w.model.1 h (fun _ e => e)
    (Limit.Packing.Lists.idle w.model.1 h))]
  ext x
  constructor
  · intro k
    obtain ⟨⟨y,hy⟩,rfl⟩ := mem_range.mp k
    obtain ⟨j,rfl⟩ := omegaZ_cases hy
    change w.map (natZ j) ∈ omegaZ
    rwa [w.nat]
  intro k
  obtain ⟨j,rfl⟩ := omegaZ_cases k
  exact mem_range.mpr ⟨⟨_,k⟩,w.nat _⟩

def image : Image M where
  target := w.target
  trans := w.trans
  map := w.map
  elem := w.elem
  nat := w.nat
  omega := w.omega

end Founded
end
end UniversalDet.Foundations.Tower
