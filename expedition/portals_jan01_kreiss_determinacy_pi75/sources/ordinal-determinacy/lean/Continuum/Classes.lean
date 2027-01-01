import Continuum.Segments
namespace CanonicalContinuum.Coding
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Matrix
noncomputable section
variable {M I R K C D B E F G J H U V X A L x y z t u i j a b c : Z}

variable {κ : UniversalDet.Ord} {p q r s T : Z}
local notation "λ₀" => κ.toZFSet
local notation "P₀" => poset M I R λ₀ I
local notation "S₀" => inclusion P₀

local notation "A₀" => prod I λ₀
local notation "L₀" => order I R λ₀
local notation "F₀" => space M A₀

variable {W Y : Z}
local notation "Q₀" => preserving M I R λ₀ C B H
local notation "U₀" => assignments M I H

/-- The second coordinate is a ground prefix. The first coordinate i
specifies its inclusive last level, so the empty prefix is redundant. -/
def tags (M I K : Z) :=
  (prod K (space M (prod I K))).sep fun z =>
    ∃ i ∈ K, ∃ t ∈ space M (prod I K), z = pair i t ∧ bounded I K i t

def classes (M I K W y : Z) :=
  (tags M I K).sep fun z =>
    ∃ i ∈ K, ∃ t ∈ space M (prod I K), z = pair i t ∧
      ∃ J ∈ W, ∀ j ∈ J, ∀ a ∈ K, (a = i ∨ a ∈ i) → (pair j a ∈ t ↔ pair j a ∈ y)

theorem Matches.symm (w : Matches W H t u) : Matches W H u t := by
  obtain ⟨J,h,v⟩ := w
  exact ⟨J,h,fun _ j _ a => (v _ j _ a).symm⟩

theorem Matches.weaken (w : W ⊆ X) (a : Matches W H t u) : Matches X H t u := by
  obtain ⟨J,k,v⟩ := a
  exact ⟨J,w k,v⟩

theorem Matches.restrict (l : L ⊆ H) (a : Matches W H t u) : Matches W L t u := by
  obtain ⟨J,k,v⟩ := a
  exact ⟨J,k,fun _ j _ h => v _ j _ (l h)⟩

theorem FilterCode.refl (k : FilterCode M I R W) (H t : Z) : Matches W H t t :=
  ⟨I,k.2.top,fun _ _ _ _ => Iff.rfl⟩

theorem FilterCode.agrees (k : FilterCode M I R W) (a : Matrix.Agree (prod I H) t u) :
    Matches W H t u := matches_iff.mpr ⟨I,k.2.top,a⟩

theorem tags_iff (o : K.IsOrdinal) : pair i t ∈ tags M I K ↔ i ∈ K ∧ t ∈ assignments M I (through i) := by
  constructor
  · intro z
    obtain ⟨_,_,k,_,u,e,v⟩ := mem_sep.mp z
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨k,(bounded_iff k o).mpr ⟨u,v⟩⟩
  rintro ⟨k,h⟩
  obtain ⟨u,v⟩ := (bounded_iff k o).mp h
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨k,u⟩,i,k,t,u,rfl,v⟩

theorem classes_iff (o : K.IsOrdinal) : pair i t ∈ classes M I K W y ↔
    i ∈ K ∧ t ∈ assignments M I (through i) ∧ Matches W (through i) t y := by
  constructor
  · intro z
    obtain ⟨p,_,k,_,_,e,J,j,v⟩ := mem_sep.mp z
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    refine ⟨k,((tags_iff o).mp p).2,J,j,?_⟩
    intro b hb a ha
    have l := mem_insert_iff.mp ha
    exact v _ hb _ (l.elim (fun r => r.symm ▸ k) (fun r => o.isTransitive _ k r)) l
  rintro ⟨k,h,J,j,v⟩
  exact mem_sep.mpr ⟨(tags_iff o).mpr ⟨k,h⟩,_,k,_,((bounded_iff k o).mp h).1,rfl,J,j,
    fun _ b _ _ l => v _ b _ (mem_insert_iff.mpr l)⟩

theorem classes_sub : classes M I K W y ⊆ tags M I K := sep_subset

theorem classes_eq {Z' : Z} (o : K.IsOrdinal) (s : Z' ⊆ tags M I K)
    (w : ∀ i ∈ K, ∀ t ∈ assignments M I (through i),
      (pair i t ∈ Z' ↔ Matches W (through i) t y)) : Z' = classes M I K W y := by
  ext z
  by_cases h : z ∈ tags M I K
  · obtain ⟨i,_,t,_,rfl⟩ := mem_prod.mp (mem_sep.mp h).1
    obtain ⟨a,b⟩ := (tags_iff o).mp h
    rw [classes_iff o,and_iff_right a,and_iff_right b]
    exact w i a t b
  exact iff_of_false (fun i => h (s i)) (fun i => h (classes_sub i))

theorem classes_mem {N : Z} (m : ModelsZF N) (a : K ∈ N) (b : space M (prod I K) ∈ N)
    (v : tags M I K ∈ N) (h : W ∈ N) (k : y ∈ N) : classes M I K W y ∈ N := by
  have e : Expressible (fun _ (u : Option (Fin 4) → Z) =>
      ∃ i ∈ u (some 0), ∃ t ∈ u (some 1), u none = pair i t ∧
        ∃ J ∈ u (some 2), ∀ j ∈ J, ∀ a ∈ u (some 0), (a = i ∨ a ∈ i) →
          (pair j a ∈ t ↔ pair j a ∈ u (some 3))) := by firstOrder
  exact e.sep m v ![K,space M (prod I K),W,y] (by
    intro i; fin_cases i; exact a; exact b; exact h; exact k)

namespace Arena
variable (d : Arena M I R κ)
include d

theorem tags_mem : tags M I λ₀ ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ i ∈ v (some 0), ∃ t ∈ v (some 1), v none = pair i t ∧
        bounded (v (some 2)) (v (some 0)) i t) := by
    unfold bounded
    firstOrder
  exact e.sep d.base.model (d.base.model.product d.levels d.frame.matrices) ![λ₀,F₀,I] (by
    intro i; fin_cases i; exact d.levels; exact d.frame.matrices; exact d.toBoard.all.1)

theorem matches_trans (f : FilterCode M I R W) (a : Matches W H t u)
    (b : Matches W H u y) : Matches W H t y := by
  obtain ⟨J,j,p⟩ := a
  obtain ⟨X,h,q⟩ := b
  have g := f.2.meet (d.lattice_iff.mp (f.1 j)) (d.lattice_iff.mp (f.1 h)) j h
  exact ⟨_,g,fun _ k _ r => (p _ (mem_inter.mp k).1 _ r).trans (q _ (mem_inter.mp k).2 _ r)⟩

theorem classes_congr (f : FilterCode M I R W) (v : Matches W λ₀ t u) :
    classes M I λ₀ W t = classes M I λ₀ W u := by
  apply classes_eq d.ordinal classes_sub
  intro i hi y hy
  have s := v.restrict (d.ordinal.subset_of_mem (d.through_level hi).1)
  rw [classes_iff d.ordinal,and_iff_right hi,and_iff_right hy]
  exact ⟨fun p => d.matches_trans f p s,fun p => d.matches_trans f p s.symm⟩

theorem projected_classes (f : FilterCode M I R W) (v : W ∈ M) (g : Generic M P₀ S₀ G)
    (k : J ∈ W) : classes M I λ₀ W (realized I λ₀ G) ∈ intermediateModel M I R λ₀ J G := by
  have j := d.lattice_iff.mp (f.1 k)
  have e := d.restricts j
  have a := e.generic g
  have s := e.target.ground a
  have m := e.target.zf a
  have w := (matches_iff (W := W)).mpr ⟨J,k,d.cut_realized g j⟩
  rw [← d.classes_congr f w]
  exact classes_mem m (s d.levels) (s d.frame.matrices) (s d.tags_mem) (s v)
    (realized_mem m (s d.toBoard.all.1) (s d.levels) (e.target.generic_mem a))

end Arena

end
end CanonicalContinuum.Coding
