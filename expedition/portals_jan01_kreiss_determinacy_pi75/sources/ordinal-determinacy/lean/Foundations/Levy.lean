import Foundations.RankCollection
import UniversalDet.SearchLift

/-! Formula-by-formula reflection to arbitrarily high internal ranks,
including formulas on a uniformly described expanded inner class.
The predicate on the small domain is the original predicate. -/
namespace UniversalDet.Foundations.Levy
noncomputable section
open ZFSet Search.Code
variable {M : Z} {ι : Type} {D : Expanded} {L : Language}

def witness (p : Form (Option ι)) : Block.Predicate (Fin 0) ι :=
  fun M _ v y => Holds M p (bindVar y v)

theorem witness_code (p : Form (Option ι)) : Block.Described (witness p) := by
  intro β f g y
  refine Block.change (Forcing.pure_expr p (fun i => Option.elim i y g)) ?_
  intro W v
  rw [show v ∘ (fun i => Option.elim i y g) = bindVar (v y) (v ∘ g)
    from funext fun i => by cases i <;> rfl]
  rfl

def Correct (M : Z) (φ : Form ι) (δ : Ord) :=
  ∀ v, InModel (rankIn M δ) v → (Holds (rankIn M δ) φ v ↔ Holds M φ v)

theorem reflects [fi : Fintype ι] (m : ModelsZF M) (φ : Form ι) :
    Often M (Correct M φ) := by
  induction φ generalizing fi with
  | eq | mem | pred => exact (often_true m).imp fun _ _ _ _ _ _ => Iff.rfl
  | neg p ih => exact ih.imp fun _ _ _ h v hv => not_congr (h v hv)
  | conj p q i j =>
    exact (i.and j m).imp fun _ _ _ h v hv => and_congr (h.1 v hv) (h.2 v hv)
  | ex p ih =>
    apply (ih.and (often_collects m (witness_code p)) m).imp
    intro δ _ _ t v hv
    have k (a : Z) (ha : a ∈ rankIn M δ) : InModel (rankIn M δ) (bindVar a v) := by
      rintro (_|i); exact ha; exact hv i
    constructor
    · rintro ⟨a,h,u⟩
      exact ⟨a,(rankIn_iff.mp h).1,(t.1 _ (k a h)).mp u⟩
    intro h
    obtain ⟨a,l,u⟩ := t.2 v hv h
    exact ⟨a,l,(t.1 _ (k a l)).mpr u⟩

def cut (D : Expanded) (δ : Ord) : Expanded := ⟨rankIn D.carrier δ,D.predicate⟩

theorem describes (m : ModelsZF M) (h : Describes L M D) :
    Often M (fun δ => Describes L (rankIn M δ) (cut D δ)) := by
  apply ((reflects m L.inside).and (reflects m L.flagged) m).imp
  intro δ _ _ t
  constructor
  · intro a k
    obtain ⟨l,u⟩ := rankIn_iff.mp k
    exact rankIn_iff.mpr ⟨h.sub l,u⟩
  · intro a k
    obtain ⟨l,u⟩ := rankIn_iff.mp k
    refine (t.1 (fun _ => a) (fun _ => k)).trans ((h.inside a l).trans ?_)
    exact ⟨fun b => rankIn_iff.mpr ⟨b,u⟩,fun b => (rankIn_iff.mp b).1⟩
  intro a k
  exact (t.2 (fun _ => a) (fun _ => k)).trans (h.flagged a (rankIn_iff.mp k).1)

theorem inner [Fintype ι] (m : ModelsZF M) (h : Describes L M D) (φ : Form ι) :
    Often M (fun δ => ∀ v, InModel (rankIn D.carrier δ) v →
      (φ.sat (rankIn D.carrier δ) D.predicate v ↔ φ.sat D.carrier D.predicate v)) := by
  apply ((describes m h).and (reflects m (L.restrict φ)) m).imp
  intro δ _ _ t v hv
  have k : InModel (rankIn M δ) v := fun i => t.1.sub (hv i)
  exact (Language.holds_restrict t.1 φ v k).symm.trans
    ((t.2 v k).trans (Language.holds_restrict h φ v (fun i => (rankIn_iff.mp (k i)).1)))

theorem pure [Fintype ι] (m : ModelsZF M) (h : Describes L M D) (φ : Form ι) :
    Often M (Correct D.carrier φ) :=
  (inner m h (Forcing.erase φ)).imp fun _ _ _ t v hv =>
    (Forcing.erase_eq _ _ _ v).symm.trans ((t v hv).trans (Forcing.erase_eq _ _ _ v))

end
end UniversalDet.Foundations.Levy
