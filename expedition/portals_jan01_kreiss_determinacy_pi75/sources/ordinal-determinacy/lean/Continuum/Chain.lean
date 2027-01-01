import Continuum.Trace
namespace CanonicalContinuum.Matrix
open ZFSet UniversalDet UniversalDet.Iteration UniversalDet.Search.Code
noncomputable section
variable {M A L U V B C X Y Z' D E F H J i j k x y z : Z}


/-- The family consists of ordered pairs (free cells, body), all in M.
This theorem applies unchanged at a fusion limit. -/
structure Chain (M A L F : Z) : Prop where
  frame : Frame M A L
  family : F ∈ M
  split : ∀ {U B}, pair U B ∈ F → Split M A L U B
  nested : ∀ {U B V C}, pair U B ∈ F → pair V C ∈ F → B ⊆ C ∨ C ⊆ B

def intersection (M A F : Z) :=
  (space M A).sep fun x => ∀ U ∈ M, ∀ B ∈ M, pair U B ∈ F → x ∈ B

def fixedBit (M L F i x : Z) :=
  ∃ U ∈ M, ∃ B ∈ M, pair U B ∈ F ∧ i ∉ U ∧ bit L U B i x

namespace Chain
variable (c : Chain M A L F)
include c

theorem equation : Policy M A L (fixedBit M L F) := by
  have f := c.frame
  have h : Expressible (fun W (v : Option (Option (Option (Fin 2))) → Z) =>
      fixedBit W (v (some (some (some 0)))) (v (some (some (some 1)))) (v (some none))
        (v none)) := by
    unfold fixedBit bit Past relates
    firstOrder
  constructor
  · let a := fixedBit M L F
    have v : InModel M ![L,F] := by intro n; fin_cases n; exact f.order; exact c.family
    obtain ⟨φ,hφ⟩ := h
    have m := f.model
    have i : filterPairs (prod A (space M A)) a ∈ M := by
      apply m.filter (m.product f.cells f.matrices) a _ v φ
      intro i hi x hx z hz
      exact hφ _ m.trans (fun _ => False) _ (((v.cons
        (m.trans _ (m.product f.cells f.matrices) hz)).cons hi).cons hx)
    exact ⟨_,i,fun _ j _ k => pair_filterPairs.trans (and_iff_right (pair_mem_prod.mpr ⟨j,k⟩))⟩
  · intro i hi x hx y hy w
    constructor
    · rintro ⟨U,u,B,b,h,k,v⟩
      exact ⟨U,u,B,b,h,k,((c.split h).policy.local_rule _ hi _ hx _ hy w).mp v⟩
    · rintro ⟨U,u,B,b,h,k,v⟩
      exact ⟨U,u,B,b,h,k,((c.split h).policy.local_rule _ hi _ hx _ hy w).mpr v⟩

theorem bound (h : H ∈ M) (s : H ⊆ A)
    (eq : ∀ i ∈ A, i ∈ H ↔ ∀ U B, pair U B ∈ F → i ∈ U) :
    Split M A L H (intersection M A F) := by
  have f := c.frame
  have te : intersection M A F = bodyOf M A H (fixedBit M L F) := by
    ext x
    rw [intersection,bodyOf,mem_sep,mem_sep]
    apply and_congr_right
    intro hx
    constructor
    · intro all i hi k
      have miss : ¬ ∀ U B, pair U B ∈ F → i ∈ U := fun a => k ((eq _ hi).mpr a)
      push Not at miss
      obtain ⟨U,B,r,z⟩ := miss
      have b := c.split r
      constructor
      · intro w
        exact ⟨U,b.free,B,b.body,r,z,(b.read (all U b.free B b.body r) hi z).mp w⟩
      · rintro ⟨V,v,C,t,n,l,p⟩
        exact ((c.split n).read (all V v C t n) hi l).mpr p
    intro follow
    have step (i : Z) (hi : i ∈ A) :
        ∀ U B, pair U B ∈ F → i ∉ U → (i ∈ x ↔ bit L U B i x) := by
      induction i using f.wf.induction with
      | h i ih =>
        intro U B r z
        have a := c.split r
        have no : i ∉ H := fun y => z ((eq _ hi).mp y U B r)
        apply (follow i hi no).trans
        refine ⟨?_,fun y => ⟨U,a.free,B,a.body,r,z,y⟩⟩
        rintro ⟨V,_,C,_,n,l,p⟩
        have b := c.split n
        rcases c.nested r n with left|right
        · exact (b.compare a left hi l hx (fun j hj e => ih j e hj U B r)).mpr p
        exact (a.compare b right hi z hx (fun j hj e => ih j e hj V C n)).mp p
    intro U _ B _ r
    exact ((c.split r).valid hx).mpr fun i hi => step i hi U B r
  rw [te]
  exact c.equation.build f h s

theorem lower (r : pair U B ∈ F) : intersection M A F ⊆ B :=
  fun _ h => (mem_sep.mp h).2 U (c.split r).free B (c.split r).body r

end Chain

end
end CanonicalContinuum.Matrix
