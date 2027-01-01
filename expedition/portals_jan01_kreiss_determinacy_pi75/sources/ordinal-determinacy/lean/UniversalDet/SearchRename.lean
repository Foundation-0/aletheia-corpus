import UniversalDet.SearchPair
import UniversalDet.InternalPull
import UniversalDet.SearchLists

/-!
# Changing to an ordinal witness alphabet

Only the witness coordinate changes. The explicit equivalence lets each
scope use exactly its own plays, even if it is countable externally.
-/
namespace UniversalDet.Search
open Descriptive
universe u v w
variable {X : Type u} {U : Type v} {B : Type w}

def renameTree (f : B ≃ Letter U) (T : tree (X × Letter U)) : tree (X × B) :=
  ⟨{l | l.map (Prod.map id f) ∈ T}, by
    intro l b h
    change (l ++ [b]).map (Prod.map id f) ∈ T at h
    rw [List.map_append,List.map_singleton] at h
    exact T.prop h⟩

def renamePair (f : B ≃ Letter U) (t : PairTrees X (Letter U) (Letter U)) :
    PairTrees X B B :=
  ⟨renameTree f t.positive,renameTree f t.negative⟩

def witnessScope (f : B ≃ Letter U) (H : Play B → Prop) (w : Play (Letter U)) :=
  H (f.symm ∘ w)

theorem rename_branch (f : B ≃ Letter U) (T : tree (X × Letter U))
    (x : Play X) (w : Play B) :
    Branch (renameTree f T) x w ↔ Branch T x (f ∘ w) := by
  apply forall_congr'
  intro n
  change (prefixAt (fun i => (x i, w i)) n).map (Prod.map id f) ∈ T ↔ _
  simp [prefixAt,List.map_ofFn,Function.comp_def]

theorem rename_projects (f : B ≃ Letter U) (T : tree (X × Letter U))
    (H : Play B → Prop) (x : Play X) :
    Projects (renameTree f T) H x ↔ Projects T (witnessScope f H) x := by
  constructor
  · rintro ⟨w,hw,h⟩
    exact ⟨_,by simpa [witnessScope,Function.comp_def] using hw,(rename_branch f T x w).mp h⟩
  · rintro ⟨w,hw,h⟩
    exact ⟨_,hw,(rename_branch f T x (f.symm ∘ w)).mpr (by simpa [Function.comp_def] using h)⟩

theorem rename_represents (f : B ≃ Letter U) (t : PairTrees X (Letter U) (Letter U))
    (I : Play X → Prop) (H : Play B → Prop) (A : Play X → Prop) :
    (renamePair f t).Represents I H H A ↔
    t.Represents I (witnessScope f H) (witnessScope f H) A := by
  simp only [PairTrees.Represents,renamePair,rename_projects]

theorem rename_covers (f : B ≃ Letter U) (t : PairTrees X (Letter U) (Letter U))
    (I : Play X → Prop) (H : Play B → Prop) :
    (renamePair f t).Covers I H H ↔
    t.Covers I (witnessScope f H) (witnessScope f H) := by
  simp only [PairTrees.Covers,renamePair,rename_projects]

/-- The schedule takes the finite coded stem, even in outer universes. -/
def unname (f : B ≃ Letter U) (e : List (X × B) → Play U) (t : Stage X U) :=
  e (t.map (Prod.map id f.symm))

theorem unname_map (f : B ≃ Letter U) (e : List (X × B) → Play U) (t : List (X × B)) :
    unname f e (t.map (Prod.map id f)) = e t := by
  simp [unname,List.map_map,Function.comp_def,Prod.map_def]

theorem mem_at (T : Tables X U) (e : Stage X U → Play U) (s : Bool) (l : Stage X U) :
    l ∈ searchTree T e s ↔ ∀ n, ∀ h : n < l.length, Check T e s (l.take n) l[n] := by
  constructor
  · intro h n hn
    exact h _ _ (by rw [← List.take_succ_eq_append_getElem hn]; exact List.take_prefix _ _)
  · intro h t a ht
    have lt : t.length < l.length := by simpa using ht.length_le
    have eq := List.prefix_iff_eq_take.mp ht
    rw [List.length_append,List.length_singleton,List.take_succ_eq_append_getElem lt] at eq
    obtain ⟨r,u⟩ := List.append_inj eq (by simp [lt.le])
    exact (show Check T e s t a by rw [r,List.singleton_inj.mp u]; exact h _ lt)

theorem renamed_at (T : Tables X U) (f : B ≃ Letter U)
    (e : List (X × B) → Play U) (s : Bool) (l : List (X × B)) :
    l ∈ renameTree f (searchTree T (unname f e) s) ↔
      ∀ n, ∀ h : n < l.length, Check T (unname f e) s
        ((l.take n).map (Prod.map id f)) (l[n].1, f l[n].2) := by
  change l.map (Prod.map id f) ∈ searchTree T _ _ ↔ _
  rw [mem_at]
  simp only [List.length_map,List.getElem_map,← List.map_take]
  rfl

namespace Code
noncomputable section
variable {M Ω D : Z}

abbrev Decoder (Ω D : Z) := El Ω ≃ Letter (El D)
def old {A : Z} (M : Z) (x : Play (El A)) := playZ x ∈ M

/-- The coordinate projections of an enumeration of the witness triples. -/
structure InternalDecoder (M : Z) (f : Decoder Ω D) : Prop where
  alphabet : Ω ∈ M
  ordinal : Ω.IsOrdinal
  ordGraph : letterZ (fun i => (f i).1) ∈ M
  nameGraph : letterZ (fun i => (f i).2.1) ∈ M
  conditionGraph : letterZ (fun i => (f i).2.2) ∈ M

theorem coord_old (m : ModelsZF M) (hΩ : Ω ∈ M) (hD : D ∈ M)
    (f : El Ω → El D) (hf : letterZ f ∈ M)
    {x : Play (El Ω)} (hx : old M x) : old M (f ∘ x) := by
  classical
  let g : Z → Z := fun z => if h : z ∈ Ω then (f ⟨z,h⟩).val else ∅
  have eval (z : El Ω) : g z.val = (f z).val := by simp [g,z.property]
  have he : graphOn Ω g = letterZ f := by
    unfold graphOn letterZ
    exact congrArg ZFSet.range (funext (fun i => congrArg (ZFSet.pair i.val) (eval i)))
  have hg : graphOn Ω g ∈ M := he.symm ▸ hf
  have h := map_seq m m.omega_mem hΩ hD hg (fun i => (x i).val) (fun i => (x i).property)
    (fun i => by rw [eval]; exact (f (x i)).property) hx
  change seqZ (fun i => (f (x i)).val) ∈ M
  simpa only [Function.comp_def,eval] using h

theorem InternalDecoder.conditions_old {f : Decoder Ω D}
    (h : InternalDecoder M f) (m : ModelsZF M) (hD : D ∈ M)
    {w : Play (Letter (El D))} (hw : witnessScope f (old M) w) :
    old M (fun n => (w n).2.2) := by
  simpa [Function.comp_def] using coord_old m h.alphabet hD
    (fun i => (f i).2.2) h.conditionGraph (x := f.symm ∘ w) hw

end
end Code
end UniversalDet.Search
