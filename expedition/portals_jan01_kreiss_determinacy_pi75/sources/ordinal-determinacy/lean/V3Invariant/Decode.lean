import V3Invariant.Sizes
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

/-- An enumeration suffices. The backward membership relation need not be extensional. -/
def Presentation (K R X F : Z) :=
  (∀ x ∈ X, ∀ y ∈ x, y ∈ X) ∧ Onto K X F ∧
  ∀ i ∈ K, ∀ j ∈ K, ∀ x ∈ X, ∀ y ∈ X, pair i x ∈ F → pair j y ∈ F →
    (pair i j ∈ R ↔ y ∈ x)

theorem presentation_code (k r x f : ι) :
    Expressible (fun _ v=> Presentation (v k) (v r) (v x) (v f)) := by
  unfold Presentation Onto
  firstOrder

theorem present (m : ModelsZF M) (k : K ∈ M) (t : X.IsTransitive) (f : F ∈ M)
    (a : Onto K X F) : ∃ R ∈ M, R ⊆ prod K K ∧ Presentation K R X F := by
  let R := (prod K K).sep fun q=>∃ i ∈ K, ∃ l ∈ K, q = pair i l ∧ ev F l ∈ ev F i
  have r : R ∈ M := Rel.sep m (m.product k k) (by model)
  refine ⟨_,r,sep_subset,fun _ j _ b=>t _ j b,a,?_⟩
  intro i u j v x _ y _ c b
  rw [← ev_eq (isFunc_unique a.1) c,← ev_eq (isFunc_unique a.1) b]
  constructor
  · intro h
    obtain ⟨_,_,_,_,e,p⟩ := (mem_sep.mp h).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact p
  exact fun h=>mem_sep.mpr ⟨pair_mem_prod.mpr ⟨u,v⟩,_,u,_,v,rfl,h⟩

theorem Presentation.total (p : Presentation K R X F) (m : ModelsZF M)
    (k : K ∈ M) (r : R ∈ M) (h : i ∈ K) : i ∈ Good M K R := by
  have t (x : Z) (u : x ∈ X) (j : Z) (v : j ∈ K) (e : pair j x ∈ F) :
      j ∈ Good M K R := by
    induction x using ZFSet.inductionOn generalizing j with
    | _ x ih =>
      apply good_of_children m k r v
      intro z a g
      have b := value p.2.1.1 a
      have f := entry p.2.1.1 a
      exact ih _ ((p.2.2 _ v _ a _ u _ b e f).mp g) b _ a f
  exact t _ (value p.2.1.1 h) _ h (entry p.2.1.1 h)

theorem Presentation.label (p : Presentation K R X F) (m : ModelsZF M)
    (h : i ∈ K) (a : y ∈ M) (q : Foundation.Label M K R i y) : pair i y ∈ F := by
  induction y using ZFSet.inductionOn generalizing i with
  | _ y ih =>
    have b := value p.2.1.1 h
    have f := entry p.2.1.1 h
    have r : y = ev F i := by
      ext z
      constructor
      · intro l
        obtain ⟨j,k,t,u⟩ := q.prev h a l
        have c := ih _ l k (m.trans _ a l) u
        exact (p.2.2 _ h _ k _ b _ (pair_mem_prod.mp (p.2.1.1.1 c)).2 f c).mp t
      intro l
      have s := p.1 _ b _ l
      obtain ⟨j,k,c⟩ := p.2.1.2 _ s
      obtain ⟨u,g,n⟩ := q.next h a k ((p.2.2 _ h _ k _ b _ s f c).mpr l)
      have d := ih _ g k (m.trans _ a g) n
      rwa [isFunc_unique p.2.1.1 c d]
    rwa [r]

theorem Presentation.recover (p : Presentation K R X F) (m : ModelsZF M)
    (k : K ∈ M) (r : R ∈ M) : X ∈ M ∧ F ∈ M := by
  have rep (i : Z) (h : i ∈ K) (y : Z) (c : pair i y ∈ F) :
      y ∈ M ∧ Foundation.Label M K R i y := by
    obtain ⟨_,b,a⟩ := (good_iff.mp (p.total m k r h)).2
    rw [isFunc_unique p.2.1.1 c (p.label m h b a)]
    exact ⟨b,a⟩
  obtain ⟨Z',z,t⟩ := allLabels m k r
  have u : X = Z' := by
    ext x
    rw [t]
    constructor
    · intro a
      obtain ⟨i,h,c⟩ := p.2.1.2 _ a
      exact ⟨(rep i h x c).1,i,p.total m k r h,(rep i h x c).2⟩
    rintro ⟨b,i,h,c⟩
    exact (pair_mem_prod.mp (p.2.1.1.1 (p.label m (good_iff.mp h).1 b c))).2
  subst Z'
  refine ⟨z,?_⟩
  have eq : F = filterPairs (prod K X) (Foundation.Label M K R) := by
    ext y
    constructor
    · intro h
      obtain ⟨i,s,x,b,rfl⟩ := mem_prod.mp (p.2.1.1.1 h)
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨s,b⟩,(rep _ s _ h).2⟩
    intro h
    obtain ⟨b,i,x,rfl,c⟩ := mem_sep.mp h
    have j := pair_mem_prod.mp b
    exact p.label m j.1 (m.trans _ z j.2) c
  have c : Forcing.Definable (fun M (v : Env (Fin 2)) x y=>Foundation.Label M (v 0) (v 1) x y) := by
    intro ι g i j
    unfold Foundation.Label Labels
    firstOrder
  rw [eq]
  exact internal_pairs m (m.product k z) (@c) (v:=![K,R]) (by intro i; fin_cases i; exact k; exact r)

theorem Presentation.maps (p : Presentation K R X F) (m : ModelsZF M) (v : ModelsZF V)
    (e : Elem M V j) (k : K ∈ M) (r : R ∈ M) : Presentation (j K) (j R) (j X) (j F) := by
  obtain ⟨x,f⟩ := p.recover m k r
  exact ((presentation_code 0 1 2 3).transfer e m.trans v.trans (![K,R,X,F] : Fin 4 → Z)
    (by intro i; fin_cases i; exact k; exact r; exact x; exact f)).mp p

end
end V3Invariant
