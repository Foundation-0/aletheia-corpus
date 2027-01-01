import UniversalDet.SearchRename

/-!
# Enumerations on finite stems in a transitive universe

A stem is a pair of functions on the same finite ordinal. We give a
membership-language test for the enumeration at a shorter stem.
-/
namespace UniversalDet.Search.Code
noncomputable section
open ZFSet
variable {M X Ω D : Z}
abbrev Stems (X Ω : Z) := List (El X × El Ω)
abbrev Enums (X Ω D : Z) := Stems X Ω → Play (El D)

def enumGraph (e : Enums X Ω D) : Z :=
  ZFSet.range (fun l => ZFSet.pair (nodeZ l) (playZ (e l)))

theorem enumGraph_iff (e : Enums X Ω D) (l : Stems X Ω) (z : Z) :
    ZFSet.pair (nodeZ l) z ∈ enumGraph e ↔ playZ (e l) = z := by
  rw [enumGraph,mem_range]
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨u,rfl⟩ := pair_inj.mp h
    rw [nodeZ_inj u]
  · exact fun h => ⟨l,by rw [h]⟩

theorem enum_old (m : ModelsZF M) {e : Enums X Ω D} (he : enumGraph e ∈ M)
    (l : Stems X Ω) : playZ (e l) ∈ M :=
  snd_in m.trans (m.trans _ he ((enumGraph_iff e l _).mpr rfl))

def Cut (X n s a : Z) := IsFunc n X a ∧ ∀ z ∈ a, z ∈ s

theorem cut_take (l : List (El X)) {n : ℕ} (h : n ≤ l.length) :
    Cut X (natZ n) (posZ l) (posZ (l.take n)) := by
  constructor
  · simpa only [List.length_take,min_eq_left h] using posZ_isFunc (l.take n)
  · intro z hz
    obtain ⟨k,hk,rfl⟩ := (posZ_mem_iff _ _).mp hz
    rw [List.getElem_take]
    exact posZ_at _ _ _

theorem cut_eq (l : List (El X)) {n : ℕ} (h : n ≤ l.length)
    {z : Z} (hz : Cut X (natZ n) (posZ l) z) : z = posZ (l.take n) := by
  obtain ⟨a,len,rfl⟩ := posZ_onto hz.1
  apply congrArg posZ
  apply List.ext_getElem
  · simp [h,len]
  · intro i hi _
    obtain ⟨_,eq⟩ := (posZ_iff _ _ _).mp (hz.2 _ (posZ_at a i hi))
    rw [List.getElem_take]
    exact Subtype.ext eq

def Lookup (M X Ω E s u i L : Z) :=
  ∃ a ∈ M, ∃ b ∈ M, ∃ p ∈ M, Cut X i s a ∧ Cut Ω i u b ∧
    p = ZFSet.pair a b ∧ ZFSet.pair p L ∈ E

theorem lookup_iff (m : ModelsZF M) (hx : X ∈ M) (ho : Ω ∈ M)
    (e : Enums X Ω D) (l : Stems X Ω) {i : ℕ} (hi : i ≤ l.length) (L : Z) :
    Lookup M X Ω (enumGraph e) (posZ (l.map Prod.fst)) (posZ (l.map Prod.snd))
      (natZ i) L ↔ playZ (e (l.take i)) = L := by
  let a := l.map Prod.fst
  let b := l.map Prod.snd
  have ha : i ≤ a.length := by simpa [a] using hi
  have hb : i ≤ b.length := by simpa [b] using hi
  have eq : nodeZ (l.take i) = ZFSet.pair (posZ (a.take i)) (posZ (b.take i)) := by
    simp only [nodeZ,a,b,List.map_take]
  rw [← enumGraph_iff,eq]
  constructor
  · rintro ⟨s,_,u,_,p,_,hs,hu,rfl,h⟩
    rw [cut_eq a ha hs,cut_eq b hb hu] at h
    exact h
  · intro h
    have sa := posZ_internal m hx (a.take i)
    have sb := posZ_internal m ho (b.take i)
    exact ⟨_,sa,_,sb,_,m.ordered sa sb,cut_take a ha,cut_take b hb,rfl,h⟩

/-- Uniform lookup of the three decoded coordinates at a specified place. -/
def TripleAt (Ω R T P u i r t p : Z) :=
  ∃ b ∈ Ω, ZFSet.pair i b ∈ u ∧ ZFSet.pair b r ∈ R ∧
    ZFSet.pair b t ∈ T ∧ ZFSet.pair b p ∈ P

def RCode (f : Decoder Ω D) := letterZ (fun b => (f b).1)
def TCode (f : Decoder Ω D) := letterZ (fun b => (f b).2.1)
def PCode (f : Decoder Ω D) := letterZ (fun b => (f b).2.2)

theorem tripleAt_iff (f : Decoder Ω D) (l : Stems X Ω) {i : ℕ} (hi : i < l.length)
    (r t p : Z) :
    TripleAt Ω (RCode f) (TCode f) (PCode f) (posZ (l.map Prod.snd)) (natZ i) r t p ↔
    (f l[i].2).1.val = r ∧ (f l[i].2).2.1.val = t ∧ (f l[i].2).2.2.val = p := by
  have h : i < (l.map Prod.snd).length := by simpa
  constructor
  · rintro ⟨b,_,hb,hr,ht,hp⟩
    obtain ⟨_,rfl⟩ := (posZ_iff _ _ _).mp hb
    rw [List.getElem_map] at hr ht hp
    exact ⟨(letterZ_at _ l[i].2 _).mp hr,(letterZ_at _ l[i].2 _).mp ht,
      (letterZ_at _ l[i].2 _).mp hp⟩
  · rintro ⟨hr,ht,hp⟩
    have atb := posZ_at (l.map Prod.snd) i h
    rw [List.getElem_map] at atb
    exact ⟨_,l[i].2.property,atb,(letterZ_at _ _ _).mpr hr,(letterZ_at _ _ _).mpr ht,
      (letterZ_at _ _ _).mpr hp⟩

theorem leftAt_iff (l : Stems X Ω) {i : ℕ} (hi : i < l.length) (x : Z) :
    ZFSet.pair (natZ i) x ∈ posZ (l.map Prod.fst) ↔ l[i].1.val = x := by
  rw [posZ_iff]
  exact ⟨fun ⟨_,h⟩ => by simpa using h.symm,fun h => ⟨by simpa,by simpa using h.symm⟩⟩

end
end UniversalDet.Search.Code
