import Foundations.CrossHeight

/-! The single formula and its generic interpretation at any specified
supercompact height. The chosen tower at that height need only represent
ordinals. At other heights the proof uses hereditary representatives. -/
namespace UniversalDet.Foundations.Cross
noncomputable section
open ZFSet Search.Code Search.Code.Small Search.Code.Listing Successor
variable {M S : Z} {κ δ : Ord}

def Supply (M : Z) :=
  ∀ δ, SupercompactIn M δ → ∃ s : OrdinaryTower M δ, AllHereditary s

variable (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
  (unb : UnboundedSupercompacts M) (supply : Supply M)
include m cnt unb supply

theorem across (small : SupercompactIn M κ) (big : SupercompactIn M δ)
    (hs : OrdSet M S) : GHCode.AtHeight M κ.toZFSet S ↔ GHCode.AtHeight M δ.toZFSet S := by
  suffices sorted : ∀ {a b : Ord}, a ≤ b → SupercompactIn M a → SupercompactIn M b →
      (GHCode.AtHeight M a.toZFSet S ↔ GHCode.AtHeight M b.toZFSet S) by
    rcases le_total κ δ with le|le
    · exact sorted le small big
    exact (sorted le big small).symm
  intro a b le ca cb
  obtain ⟨s,us⟩ := supply _ ca
  obtain ⟨t,ut⟩ := supply _ cb
  let u : Level M a := ⟨s,m,cnt,ca.2.1.limit m.1 ca.1.le⟩
  let v : Level M b := ⟨t,m,cnt,cb.2.1.limit m.1 cb.1.le⟩
  exact (u.height_iff v le ca unb us.reps ut hs).trans
    (GHCode.fixed_iff t m cnt v.lim cb.2.1.1 ut.reps hs).symm

theorem canonical_at (sc : SupercompactIn M δ) (hs : OrdSet M S) :
    GHCode.Canonical M S ↔ GHCode.AtHeight M δ.toZFSet S := by
  constructor
  · rintro ⟨_,a,ha,c,h⟩
    have o := ordinal_iff.mp c.1
    rw [← o.toZFSet_rank_eq] at ha c h
    exact (across m cnt unb supply (CardinalCode.sound m.1 ha c) sc hs).mp h
  exact fun h => ⟨fun z k => ordinal_iff.mpr (hs.2 z k),_,sc.2.1.1,
    CardinalCode.complete m.1 unb sc,h⟩

theorem canonical_iff (sc : SupercompactIn M δ) (s : OrdinaryTower M δ)
    (r : RepresentsAll s) (hs : OrdSet M S) : GHCode.Canonical M S ↔ Fixed s S :=
  (canonical_at m cnt unb supply sc hs).trans
    (GHCode.fixed_iff s m cnt (sc.2.1.limit m.1 sc.1.le) sc.2.1.1 r hs)

omit m cnt unb supply in
theorem formula : ∃ p : Form (Fin 1), ∀ M : Z, ModelsZFC M → (M : Set Z).Countable →
    UnboundedSupercompacts M → Supply M → ∀ δ, SupercompactIn M δ →
    ∀ s : OrdinaryTower M δ, RepresentsAll s →
      ∀ S, OrdSet M S → (Holds M p (fun _ => S) ↔ Fixed s S) := by
  obtain ⟨p,h⟩ := GHCode.canonical_code (0 : Fin 1)
  exact ⟨p,fun M m cnt unb supply _ sc s r _ hs => (h M m.1.trans (fun _ => False) (fun _ => _) (fun _ => hs.1)).trans
    (canonical_iff m cnt unb supply sc s r hs)⟩

end
end UniversalDet.Foundations.Cross
