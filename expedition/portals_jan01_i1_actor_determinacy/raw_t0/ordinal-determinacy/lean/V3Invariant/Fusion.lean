import V3Invariant.Prefixes
namespace V3Invariant.Degrees
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Definition CanonicalContinuum.Rebuild
open UniversalDet.Boundary
noncomputable section
variable {M V W I R F J L B X Y Q A K C D U p q z x y i j k b r t G H T : Z}
variable {κ β α : UniversalDet.Ord}
local notation "Λ" => κ.toZFSet
local notation "P₀" => poset M I R κ.toZFSet I
local notation "S₀" => inclusion P₀
local notation "V₀" => extension M G

local notation "g₀" => realized I κ.toZFSet G
local notation "T₀" => tags M I κ.toZFSet
local notation "Y₀" => space M (prod I κ.toZFSet)
local notation "C₀" => classes M I κ.toZFSet W (realized I κ.toZFSet G)

local notation "R₀" => Rows M I κ.toZFSet W (realized I κ.toZFSet G)

/-- At any stage, the split really gives a unique matrix for each free
assignment, and body inclusion can be tested on proper bounded segments. -/
theorem levels (d : Arena M I R κ) (b : Coding.Stage M I R κ C B) :
    (∀ t ∈ Y₀, ∃! y, y ∈ B ∧ Matrix.Agree (prod I C) t y) ∧
    ∀ E, E ⊆ Y₀ → (E ⊆ B ↔ ∀ i ∈ Λ, ∀ x ∈ E, ∃ y ∈ B, Matrix.Agree (prod I i) x y) := by
  constructor
  · intro t j
    obtain ⟨y,k,u⟩ := b.split.total _ j
    exact ⟨y,⟨k,u⟩,fun _ q=>b.split.unique q.1 k (fun _ h=>(q.2 _ h).symm.trans (u _ h))⟩
  intro E s
  refine ⟨fun v _ _ _ i=>⟨_,v i,fun _ _=>Iff.rfl⟩,?_⟩
  intro h x j
  obtain ⟨y,k,u⟩ := b.split.total _ (s j)
  have e : x = y := by
    ext z
    by_cases q : z ∈ prod I Λ
    · by_cases a : z ∈ prod I C
      · exact u _ a
      obtain ⟨i,v,t,w,rfl⟩ := mem_prod.mp q
      obtain ⟨r,l,m⟩ := h _ (d.through_level w).1 _ j
      refine (m _ (pair_mem_prod.mpr ⟨v,mem_insert _ _⟩)).trans
        (b.split.det _ (pair_mem_prod.mpr ⟨v,w⟩) a _ l _ k ?_)
      intro z b' p
      obtain ⟨p',v',s',y',rfl⟩ := mem_prod.mp b'
      obtain ⟨_,_,_,_,_,_,_,_,a',b',_,t'⟩ := ordered.mp p
      obtain ⟨rfl,rfl⟩ := pair_inj.mp a'
      obtain ⟨rfl,rfl⟩ := pair_inj.mp b'
      exact (m _ (pair_mem_prod.mpr ⟨v',mem_insert_iff.mpr (.inr t')⟩)).symm.trans
        (u _ (pair_mem_prod.mpr ⟨v',y'⟩))
    exact iff_of_false (fun z=>q ((in_space.mp (s j)).1 z))
      (fun z=>q ((in_space.mp (b.split.matrices k)).1 z))
  exact e.symm ▸ k

/-- Exact intersection of both clubs and bodies for every chain whose
common levels contain a club, in particular for length κ. -/
theorem intersection (d : Arena M I R κ) (n : Nested M I R Λ H G)
    (c : Omega.Club M κ C) (u : ∀ i D B, pair i B ∈ G → Coding.Stage M I R κ D B → C ⊆ D) :
    ∃ D E, Coding.Stage M I R κ D E ∧ (∀ i B, pair i B ∈ G → relates S₀ E B) ∧
      (∀ a ∈ Λ, a ∈ D ↔ ∀ i F B, pair i B ∈ G → Coding.Stage M I R κ F B → a ∈ F) ∧
      (∀ x ∈ Y₀, x ∈ E ↔ ∀ i B, pair i B ∈ G → x ∈ B) := by
  have y : Omega.Unbounded Λ (survivors M I R Λ H G) := by
    intro x h
    obtain ⟨a,t,l,p⟩ := ((Omega.closed_iff c.mem).mpr c).2.1 x h
    exact ⟨a,t,l,(d.survive n).mpr ⟨t,fun _ _ _ v w=>u _ _ _ v w p⟩⟩
  exact ⟨_,_,d.bound_stage n y,fun _ _ h=>d.bound_le n y h,
    fun _ h=>(d.survive n).trans (and_iff_right h),fun _ h=>(d.bound_iff n).trans (and_iff_right h)⟩

/-- The checked dense construction decides bit i already at the front
through i, including nonfree levels. It therefore decides bit i through
the i-th free level as in the paper, and separates the entire later front. -/
theorem indexed (d : Arena M I R κ) (b : Coding.Stage M I R κ C B)
    (v : Down Λ S₀ T) (r : Coding.Reads M I R Λ T W C B) :
    ∃ f, Cone.Listing M Λ C f ∧
      (∀ i ∈ Λ, Limit.NoLast i → ∀ x ∈ f i, ∃ j ∈ i, x ∈ f j) ∧
      ∀ i ∈ Λ, Complete M I R Λ Λ T W (Coding.through (f i)) i C B := by
  obtain ⟨f,a⟩ := Cone.listing d.zfc d.big b.club
  refine ⟨f,a,fun _ i h _ y=>a.continuous i h y,?_⟩
  intro i h t j u k
  have l := a.mem h
  have e : Coding.through i ⊆ Coding.through (f i) := by
    intro z y
    rcases mem_insert_iff.mp y with rfl|w
    · rcases (d.ordinal.mem h).mem_trichotomous (d.ordinal.mem l) with s|s|s
      · exact mem_insert_iff.mpr (.inr s)
      · exact mem_insert_iff.mpr (.inl s)
      exact (lt_irrefl _ (rank_lt_of_mem (a.dom_le h s))).elim
    exact mem_insert_iff.mpr (.inr (a.dom_le h w))
  have z := d.assignment (d.through_level l).1 j
  have o := (d.through_level h).1
  have x := segment_mem d.base.model d.toBoard.all.1
    (d.base.model.trans _ d.levels o) ((in_space.mp z).2)
  have p := r _ h _ x _ x
  refine ⟨Coding.Decides.mono (d.forcing d.toBoard.all.1) v h p.1 ?_,(r _ l _ j _ k).2⟩
  refine below_iff.mpr ⟨(d.branch b (d.through_level l).1 z).cond,
    (d.branch b o (d.assignment o x)).cond,?_⟩
  intro y m
  obtain ⟨c,t'⟩ := branchAt_iff.mp m
  apply branchAt_iff.mpr
  refine ⟨c,?_⟩
  intro p h
  obtain ⟨i,s,j,w,rfl⟩ := mem_prod.mp h
  obtain ⟨u,k⟩ := mem_inter.mp w
  exact (t' _ (pair_mem_prod.mpr ⟨s,mem_inter.mpr ⟨u,e k⟩⟩)).trans
    (segment_agrees _ _ _ _ (pair_mem_prod.mpr ⟨s,k⟩)).symm

end
end V3Invariant.Degrees
