import Continuum.Body
namespace CanonicalContinuum.Matrix
open ZFSet UniversalDet UniversalDet.Iteration UniversalDet.Search.Code
noncomputable section
variable {M A L U V B C X Y Z' D E F H J i j k x y z : Z}


def bit (L U B i x : Z) := ∃ y ∈ B, Past L U i x y ∧ i ∈ y

structure Policy (M A L : Z) (a : Z → Z → Prop) : Prop where
  internal : ∃ D ∈ M, ∀ i ∈ A, ∀ x ∈ space M A, pair i x ∈ D ↔ a i x
  local_rule : ∀ i ∈ A, ∀ x ∈ space M A, ∀ y ∈ space M A, Earlier A L i x y → (a i x ↔ a i y)

def followsRule (A U x : Z) (a : Z → Z → Prop) :=
  ∀ i ∈ A, i ∉ U → (i ∈ x ↔ a i x)

def bodyOf (M A U : Z) (a : Z → Z → Prop) :=
  (space M A).sep fun x => followsRule A U x a

variable {a b : Z → Z → Prop}

theorem Policy.make (f : Frame M A L) {n : ℕ} {v : Fin n → Z}
    {p : (Option (Option (Option (Fin n))) → Z) → Prop}
    (hv : InModel M v) (c : Expressible (fun _ w => p w))
    (eq : ∀ i ∈ M, ∀ x ∈ M, ∀ z ∈ M, p (bindVar x (bindVar i (bindVar z v))) ↔ a i x)
    (loc : ∀ i ∈ A, ∀ x ∈ space M A, ∀ y ∈ space M A,
      Earlier A L i x y → (a i x ↔ a i y)) : Policy M A L a := by
  refine ⟨?_,loc⟩
  let D := filterPairs (prod A (space M A)) a
  have hm := f.model
  have mem : D ∈ M := by
    obtain ⟨φ,hφ⟩ := c
    apply hm.filter (hm.product f.cells f.matrices) a v hv φ
    intro i hi x hx z hz
    have zm := hm.trans _ (hm.product f.cells f.matrices) hz
    exact (hφ _ hm.trans (fun _ => False) _ (((hv.cons zm).cons hi).cons hx)).trans
      (eq _ hi _ hx _ zm)
  exact ⟨D,mem,fun _ i _ j => pair_filterPairs.trans
    (and_iff_right (pair_mem_prod.mpr ⟨i,j⟩))⟩

theorem Policy.build (a' : Policy M A L a) (f : Frame M A L) (h : U ∈ M) (s : U ⊆ A) :
    Split M A L U (bodyOf M A U a) := by
  obtain ⟨D,hd,t⟩ := a'.internal
  have l : Local M A L D := by
    intro i hi x hx y hy e
    exact (t _ hi _ hx).trans ((a'.local_rule _ hi _ hx _ hy e).trans (t _ hi _ hy).symm)
  have eq : bodyOf M A U a = rules M A U D := by
    ext x
    rw [bodyOf,rules,mem_sep,mem_sep]
    apply and_congr_right
    intro hx
    exact ⟨fun p i hi k => (p i hi k).trans (t _ hi _ hx).symm,
      fun p i hi k => (p i hi k).trans (t _ hi _ hx)⟩
  rw [eq]
  exact f.build h s hd l

namespace Split
variable (c : Split M A L U B)
include c

theorem policy : Policy M A L (bit L U B) := by
  have f := c.frame
  have v : InModel M ![L,U,B] := by
    intro i; fin_cases i; exact f.order; exact c.free; exact c.body
  have e : Expressible (fun _ (w : Option (Option (Option (Fin 3))) → Z) =>
      bit (w (some (some (some 0)))) (w (some (some (some 1)))) (w (some (some (some 2)))) (w (some none)) (w none)) := by
    unfold bit Past relates
    firstOrder
  apply Policy.make f v e (fun _ _ _ _ _ _ => Iff.rfl)
  intro i _ x _ y _ h
  constructor
  · rintro ⟨z,p,q,t⟩
    exact ⟨z,p,fun _ j k => (h _ (c.cells j) k).symm.trans (q _ j k),t⟩
  · rintro ⟨z,p,q,t⟩
    exact ⟨z,p,fun _ j k => (h _ (c.cells j) k).trans (q _ j k),t⟩

theorem read (hx : x ∈ B) (hi : i ∈ A) (k : i ∉ U) :
    i ∈ x ↔ bit L U B i x :=
  ⟨fun h => ⟨x,hx,fun _ _ _ => Iff.rfl,h⟩,
    fun ⟨_,hy,t,v⟩ => (c.det _ hi k _ hx _ hy t).mpr v⟩

theorem valid (hx : x ∈ space M A) :
    x ∈ B ↔ followsRule A U x (bit L U B) := by
  refine ⟨fun h _ hi k => c.read h hi k,?_⟩
  intro p
  obtain ⟨y,hy,h⟩ := c.total _ hx
  have eq : x = y := by
    ext i
    by_cases j : i ∈ A
    · by_cases k : i ∈ U
      · exact h _ k
      apply (p _ j k).trans
      exact ⟨fun ⟨z,hz,m,w⟩ => (c.det _ j k _ hy _ hz
        (fun _ v l => (h _ v).symm.trans (m _ v l))).mpr w,
        fun w => ⟨_,hy,fun _ v _ => h _ v,w⟩⟩
    exact iff_of_false (fun h => j ((in_space.mp hx).1 h))
      (fun h => j ((in_space.mp (c.matrices hy)).1 h))
  exact eq.symm ▸ hy

end Split

end
end CanonicalContinuum.Matrix
