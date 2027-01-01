import V3Invariant.Trees
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

/-- A genuine code for a tree on two alphabets, with ordinal labels. -/
def Legal (M X T : Z) :=
  T ∈ M ∧ ∃ γ : UniversalDet.Ord, γ.toZFSet ∈ M ∧
    ∃ t : tree (El X × El γ.toZFSet), T = treeZ t

theorem Legal.up (h : Legal M X T) (s : M ⊆ V) : Legal V X T := by
  obtain ⟨t,γ,g,q⟩ := h
  exact ⟨s t,γ,s g,q⟩

theorem Legal.path (h : Legal M X T) (v : ModelsZF V) (s : M ⊆ V)
    (k : X ∈ M) {x : Play (El X)} (a : Prj V X T (playZ x)) :
    ∃ Ω ∈ M, ∃ u : Play (El Ω), Path T x u := by
  obtain ⟨_,γ,g,t,rfl⟩ := h
  obtain ⟨u,_,b⟩ := (prj_iff v (s k) (s g) t x).mp a
  exact ⟨_,g,u,fun n=>by rw [← initial_pair,mem_treeZ]; exact b n⟩

def Covers (M X T U : Z) :=
  ∀ x : Play (El X), old M x → (Prj M X T (playZ x) ↔ ¬ Prj M X U (playZ x))

def Shown (M X T A : Z) := ∀ x ∈ M, x ∈ A ↔ Prj M X T x

def Negative (M X U A : Z) :=
  ∃ w ∈ M, Seed.Omega w ∧ ∀ x ∈ M, IsFunc w X x → (x ∉ A ↔ Prj M X U x)

theorem shown_code {ι : Type} (X T A : ι) :
    Expressible (fun M (v : ι → Z) => Shown M (v X) (v T) (v A)) := by
  unfold Shown
  apply Expressible.univ
  apply Expressible.iff
  · firstOrder
  apply prj_code

theorem negative_code {ι : Type} (X T A : ι) :
    Expressible (fun M (v : ι → Z) => Negative M (v X) (v T) (v A)) := by
  unfold Negative
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.univ
  apply Expressible.impl
  · firstOrder
  apply Expressible.iff
  · firstOrder
  apply prj_code

def projection (M X T : Z) := ((prod omegaZ X).powerset ∩ M).sep (Prj M X T)

theorem Prj.play (h : Prj M X T x) : ∃ p : Play (El X), playZ p = x := by
  obtain ⟨_,_,e,k,_⟩ := h
  obtain rfl := Seed.omega_iff.mp e
  exact isFunc_iff_play.mp k

theorem projection_mem (m : ModelsZF M) (k : X ∈ M) (t : T ∈ M) : projection M X T ∈ M :=
  (prj_code (some 0) (some 1) none).sep m (m.power _ (m.product m.omega_mem k))
    (![X,T] : Fin 2 → Z) (by intro i; fin_cases i; exact k; exact t)

theorem mem_projection : x ∈ projection M X T ↔ x ∈ M ∧ Prj M X T x := by
  rw [projection,mem_sep,mem_inter,mem_powerset]
  refine ⟨fun h=>⟨h.1.2,h.2⟩,fun h=>⟨⟨?_,h.1⟩,h.2⟩⟩
  obtain ⟨p,rfl⟩ := h.2.play
  exact (play_isFunc p).1

theorem shown_projection : Shown M X T (projection M X T) :=
  fun _ h=>mem_projection.trans (and_iff_right h)

theorem Shown.eq (h : Shown M X T A) (m : ModelsZF M) (a : A ∈ M) :
    A = projection M X T := by
  ext y
  rw [mem_projection]
  exact ⟨fun j=>⟨m.trans _ a j,(h _ (m.trans _ a j)).mp j⟩,fun j=>(h _ j.1).mpr j.2⟩

theorem Shown.negative (h : Shown M X T A) (m : ModelsZF M) (c : Covers M X T U) :
    Negative M X U A := by
  refine ⟨_,m.omega_mem,Seed.omega_iff.mpr rfl,?_⟩
  intro x i p
  obtain ⟨y,rfl⟩ := isFunc_iff_play.mp p
  rw [h _ i,c _ i,not_not]

structure Signs (M X T U A : Z) : Prop where
  pos : Legal M X T
  neg : Legal M X U
  a : A ∈ M
  yes : Shown M X T A
  no : Negative M X U A

theorem Signs.covers (s : Signs M X T U A) : Covers M X T U := by
  intro x h
  obtain ⟨_,_,e,n⟩ := s.no
  obtain rfl := Seed.omega_iff.mp e
  rw [← s.yes _ h,← n _ h (play_isFunc x),not_not]

theorem Signs.next (s : Signs M X T U A) (v : ModelsZF V) (g : M ⊆ V) (k : X ∈ M)
    (c : Covers V X T U) : Signs V X T U (projection V X T) :=
  ⟨s.pos.up g,s.neg.up g,projection_mem v (g k) (g s.pos.1),shown_projection,
    shown_projection.negative v c⟩

theorem Signs.unique (s : Signs M X T U A) {S R : Z} (p : Signs M X S R A)
    (m : ModelsZFC M) (g : M ⊆ V) (v : ModelsZF V) (k : X ∈ M)
    (c : Covers V X T U) (d : Covers V X S R) : projection V X T = projection V X S := by
  have one {T U S R : Z} (s : Signs M X T U A) (p : Signs M X S R A) (d : Covers V X S R) :
      projection V X T ⊆ projection V X S := by
    intro y h
    obtain ⟨i,j⟩ := mem_projection.mp h
    obtain ⟨z,rfl⟩ := j.play
    refine mem_projection.mpr ⟨i,(d _ i).mpr ?_⟩
    intro a
    obtain ⟨_,l,u,b⟩ := s.pos.path v g k j
    obtain ⟨_,r,w,e⟩ := p.neg.path v g k a
    obtain ⟨x,t,f,n⟩ := reflect_product m k l r s.pos.1 p.neg.1 b e
    exact ((p.covers x t).mp ((p.yes _ t).mp ((s.yes _ t).mpr f))) n
  exact ZFSet.ext fun _=>⟨fun h=>one s p d h,fun h=>one p s c h⟩

theorem signs_of_pair {E : Z → Prop} (m : ModelsZF M) (k : X ∈ M)
    (h : IsPayoff M X A) (b : AbsolutePair M X A E) :
    ∃ T U, Signs M X T U A ∧ ∀ V, E V → M ⊆ V → ModelsZF V → Covers V X T U := by
  obtain ⟨γ,ν,hγ,hν,t,ht,r,j⟩ := b
  have y : Shown M X (treeZ t.positive) A := by
    intro x i
    constructor
    · intro a
      obtain ⟨p,rfl⟩ := h.2 _ a
      exact (prj_iff m k hγ _ _).mpr ((r _ i).1.mpr a)
    intro a
    obtain ⟨p,rfl⟩ := a.play
    exact (r _ i).1.mp ((prj_iff m k hγ _ _).mp a)
  have c : Covers M X (treeZ t.positive) (treeZ t.negative) := by
    intro x i
    rw [prj_iff m k hγ,prj_iff m k hν,(r _ i).1,(r _ i).2,not_not]
  refine ⟨_,_,⟨⟨ht.1,γ,hγ,_,rfl⟩,⟨ht.2,ν,hν,_,rfl⟩,h.1,y,y.negative m c⟩,?_⟩
  intro V e s v x i
  rw [prj_iff v (s k) (s hγ),prj_iff v (s k) (s hν)]
  exact j _ e x i

end
end V3Invariant
