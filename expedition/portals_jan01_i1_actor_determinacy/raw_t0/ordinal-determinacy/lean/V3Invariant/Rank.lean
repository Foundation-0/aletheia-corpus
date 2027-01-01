import V3Invariant.Decode
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet
open TA
open CanonicalContinuum.Coding
variable {Z' : Z}
local notation "Δ" => δ.toZFSet

abbrev Cut (M A : Z) (δ : UniversalDet.Ord) := rankIn (Hod M A) δ

theorem fixed_map (e : Elem X Y j) (a : ∀ x ∈ X, j x = x) : Elem X Y id := by
  refine ⟨fun _ i=>by rw [id,← a _ i]; exact e.maps i,?_⟩
  intro n p v h
  have r : id ∘ v = j ∘ v := funext fun _=>(a _ (h _)).symm
  rw [r]
  exact e.2 n p v h

theorem surjects_image (m : ModelsZF M) (v : ModelsZF V) (e : Elem M V j)
    (x : X ∈ M) (y : Y ∈ M) (f : F ∈ M) (t : Onto X Y F)
    (g : ∀ x ∈ X, j x = x) (k : j X = X) : ∀ z ∈ j Y, ∃ a ∈ Y, j a = z := by
  have c : Expressible (fun _ (r : Fin 3 → Z)=>Onto (r 0) (r 1) (r 2)) := by unfold Onto; firstOrder
  have b : Onto (j X) (j Y) (j F) :=
    (c.transfer e m.trans v.trans ![X,Y,F] (by intro i; fin_cases i; exact x; exact y; exact f)).mp t
  rw [k] at b
  intro z p
  obtain ⟨i,q,a⟩ := b.2 _ p
  have l := e.entry m.trans v.trans f (entry t.1 q)
  rw [g _ q] at l
  exact ⟨_,value t.1 q,isFunc_unique b.1 l a⟩

variable (r : Step M V A B δ.toZFSet κ j)
include r

theorem Step.fix_set (p : TA.Application.Inaccessible (Hod M A) δ) :
    ∀ x ∈ Cut M A δ, j x = x := by
  have m := (r.d.hod r.a).1
  have v := (r.v.hod r.b).1
  intro x
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro h
    obtain ⟨i,l⟩ := rankIn_iff.mp h
    have u := m.rank_mem (m.rankOrdinal i)
    have t : x ⊆ rankIn (Hod M A) x.rank :=
      fun _ a=>rankIn_iff.mpr ⟨m.trans _ i a,rank_lt_of_mem a⟩
    obtain ⟨β,b,F,f,z⟩ := p.ranks _ l
    have w := Ordinal.toZFSet_mem_toZFSet_iff.mpr b
    have c := surjects_image m v r.jH (m.trans _ p.cardinal.1 w) u f z
      (fun _ a=>r.fix _ (r.l.ord.mem_trans a w)) (r.fix _ w)
    have low : x ⊆ Cut M A δ := rankIn_trans m.trans _ _ h
    ext y
    constructor
    · intro q
      obtain ⟨a,g,rfl⟩ := c y (subset_map r.jH m.trans v.trans i u t q)
      have j' := (r.jH.mem (rankIn_iff.mp g).1 i).mpr q
      rwa [ih _ j' (low j')]
    intro q
    rw [← ih _ q (low q)]
    exact (r.jH.mem (m.trans _ i q) i).mp q

theorem Step.rank : j (Cut M A δ) = Cut V B κ := by
  have m := (r.d.hod r.a).1
  have v := (r.v.hod r.b).1
  have l : Δ ∈ Hod M A := r.d.ord r.l.old r.l.ord
  rw [Cut,map_rankIn r.jH m v.trans l,r.top,Ordinal.rank_toZFSet]

theorem Step.elementary (p : TA.Application.Inaccessible (Hod M A) δ) :
    Elem (Cut M A δ) (Cut V B κ) id := by
  apply fixed_map _ (r.fix_set p)
  rw [← r.rank]
  exact restriction r.jH (r.d.hod r.a).1.trans (r.v.hod r.b).1.trans
    ((r.d.hod r.a).1.rank_mem (r.d.ord r.l.old r.l.ord))

theorem Step.decode (h : R ∈ Hod M A) (z : R ⊆ prod Δ Δ) (t : Presentation Δ R (Cut M A δ) F) :
    ∃ Y ∈ Hod M A, Presentation Λ (lifted (J M) Λ R) (Cut V B κ) Y ∧ Cut V B κ ∈ Hod M A := by
  have m := (r.d.hod r.a).1
  have v := (r.v.hod r.b).1
  have l : Δ ∈ Hod M A := r.d.ord r.l.old r.l.ord
  have g := t.maps m v r.jH l h
  rw [r.rank,r.top] at g
  obtain ⟨i,f⟩ := g.recover m (r.d.ord r.k.2.1.1 (isOrdinal_toZFSet _)) (r.moved_relation h z)
  exact ⟨_,f,by rw [r.reads (Parameters.sub h) z]; exact g,i⟩

theorem Step.small_image (p : TA.Application.Inaccessible (Hod M A) δ) (l : δ < κ)
    (x : X ∈ Cut M A δ) (y : Y ∈ Hod M A) (s : Y ⊆ Cut M A δ) (f : F ∈ Hod M A)
    (t : Onto X Y F) : Y ∈ Cut M A δ := by
  have m := (r.d.hod r.a).1
  have v := (r.v.hod r.b).1
  have z := r.fix_set p
  have a := surjects_image m v r.jH (rankIn_iff.mp x).1 y f t
    (fun _ b=>z _ (rankIn_trans m.trans _ _ x b)) (z _ x)
  have u : j Y = Y := by
    ext i
    constructor
    · intro b
      obtain ⟨q,k,rfl⟩ := a _ b
      rwa [z _ (s k)]
    intro b
    rw [← z _ (s b)]
    exact (r.jH.mem (m.trans _ y b) y).mp b
  have d : Y.rank ≤ δ := rank_le_iff.mpr fun _ b=>(rankIn_iff.mp (s b)).2
  have e := map_rank r.jH m v y
  rw [u] at e
  refine rankIn_iff.mpr ⟨y,d.lt_of_ne ?_⟩
  intro b
  rw [b,r.top] at e
  exact mem_irrefl _ (e ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr l)

theorem Step.replaces (p : TA.Application.Inaccessible (Hod M A) δ) (l : δ < κ) :
    Replaces (Cut M A δ) := by
  intro n q v h X a u
  let W := Cut M A δ
  let T := fun x y=> Holds W q (bindVar y (bindVar x v))
  let Y := W.sep (fun y=>∃ x ∈ X, T x y)
  let F := filterPairs (prod X W) T
  have m := (r.d.hod r.a).1
  have d := m.rank_mem p.cardinal.1
  have b : InModel (Hod M A) v := fun i=>(rankIn_iff.mp (h i)).1
  have i := (rankIn_iff.mp a).1
  have y : Y ∈ Hod M A := Limit.image_rank m d i q v b
  have f : F ∈ Hod M A := Limit.relation_mem m d i q v b
  refine ⟨Y,r.small_image p l a y sep_subset f ?_,fun _=>mem_sep⟩
  constructor
  · constructor
    · intro z e
      obtain ⟨b,x,y,rfl,c⟩ := mem_sep.mp e
      have t := pair_mem_prod.mp b
      exact pair_mem_prod.mpr ⟨t.1,mem_sep.mpr ⟨t.2,_,t.1,c⟩⟩
    intro x e
    obtain ⟨y,j,w⟩ := u x e
    refine ⟨_,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨e,j.1⟩,j.2⟩,?_⟩
    intro z t
    have k := pair_filterPairs.mp t
    exact w _ ⟨(pair_mem_prod.mp k.1).2,k.2⟩
  intro y h
  obtain ⟨s,x,a,b⟩ := mem_sep.mp h
  exact ⟨_,a,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨a,s⟩,b⟩⟩

end
end V3Invariant
