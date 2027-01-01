import Mathlib.SetTheory.ZFC.VonNeumann

/-!
Direct limits in §§3–4. Supports are the actual ordinal domains of graphs
of condition names. All maps to which the small-rank bound is applied are
coded by sets in the indicated ground. No external regularity is imposed.
-/

namespace UniversalDet.Iteration

open ZFSet Order
universe u

noncomputable section

/-- Rank cut of the ground. -/
def cut (D : ZFSet.{u}) (β : Ordinal.{u}) : ZFSet.{u} :=
  (ZFSet.vonNeumann β).sep fun x => x ∈ D

theorem mem_cut {D x : ZFSet.{u}} {β : Ordinal.{u}} :
    x ∈ cut D β ↔ x.rank < β ∧ x ∈ D := by
  rw [cut, mem_sep, mem_vonNeumann]

/-- Membership, in forward and reverse order. -/
def ltGraph (X : ZFSet.{u}) := pairSep (· ∈ ·) X X
def incidence (X Y : ZFSet.{u}) := pairSep (fun x y => y ∈ x) X Y
def firstGraph (X Y : ZFSet.{u}) :=
  pairSep (fun z x => ∃ y ∈ Y, z = pair x y) (prod X Y) X
def compose (X Y Z R S : ZFSet.{u}) :=
  pairSep (fun x z => ∃ y ∈ Y, pair x y ∈ R ∧ pair y z ∈ S) X Z

/-- Only elementary set operations in the ground. The last four fields
are bounded instances of separation on a product. -/
structure Rudimentary (D : ZFSet.{u}) : Prop where
  trans : D.IsTransitive
  union : ∀ x ∈ D, ⋃₀ x ∈ D
  product : ∀ x ∈ D, ∀ y ∈ D, prod x y ∈ D
  diff : ∀ x ∈ D, ∀ y ∈ D, x \ y ∈ D
  lt : ∀ x ∈ D, ltGraph x ∈ D
  inc : ∀ x ∈ D, ∀ y ∈ D, incidence x y ∈ D
  fst : ∀ x ∈ D, ∀ y ∈ D, firstGraph x y ∈ D
  comp : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, ∀ r ∈ D, ∀ s ∈ D, compose x y z r s ∈ D

/-- The direct-limit requirement on lower ground ranks. -/
structure Direct (D : ZFSet.{u}) (h : Ordinal.{u}) : Prop where
  limit : IsSuccLimit h
  mem : h.toZFSet ∈ D
  ranks : ∀ β < h, cut D β ∈ D
  noCofinal : ∀ β < h, ∀ f ∈ D, IsFunc (cut D β) h.toZFSet f →
    ∃ a < h, ∀ x ∈ cut D β, ∀ b : Ordinal.{u}, pair x b.toZFSet ∈ f → b ≤ a

/-- A condition is encoded by a set of pairs (coordinate, name).
Empty coordinates are omitted. -/
def Uses (p : ZFSet.{u}) (k : Ordinal.{u}) : Prop :=
  ∃ n, pair k.toZFSet n ∈ p

def Supported (h : Ordinal.{u}) (p : ZFSet.{u}) : Prop :=
  ∃ a < h, ∀ k < h, Uses p k → k < a

/-- A partial table, e.g. forced values on conditions deciding an entry. -/
def PartialTable (I P F : ZFSet.{u}) : Prop :=
  F ⊆ prod I P ∧ ∀ x p q : ZFSet.{u}, pair x p ∈ F → pair x q ∈ F → p = q

variable {D X Y Z P R S H I F p x z w : ZFSet.{u}} {h k : Ordinal.{u}}

theorem pair_mem_sep {r : ZFSet.{u} → ZFSet.{u} → Prop} :
    pair x z ∈ pairSep r X Z ↔ x ∈ X ∧ z ∈ Z ∧ r x z := by
  simp [mem_pairSep]

theorem pair_mem_compose :
    pair x z ∈ compose X Y Z R S ↔
      x ∈ X ∧ z ∈ Z ∧ ∃ y ∈ Y, pair x y ∈ R ∧ pair y z ∈ S := by
  exact pair_mem_sep

/-- All possible name values of an entry of a condition in P. -/
def envelope (P : ZFSet.{u}) : ZFSet.{u} := ⋃₀ (⋃₀ (⋃₀ P))

theorem mem_envelope (hp : p ∈ P) (he : pair x z ∈ p) : z ∈ envelope P :=
  mem_sUnion_of_mem (show z ∈ ({x,z} : ZFSet) by simp)
    (mem_sUnion_of_mem (show ({x,z} : ZFSet) ∈ pair x z by simp [pair])
      (mem_sUnion_of_mem he hp))

/-- Relation between a condition in P and its coordinates in H. -/
def coordinates (P H : ZFSet.{u}) : ZFSet.{u} :=
  compose P (prod H (envelope P)) H
    (incidence P (prod H (envelope P))) (firstGraph H (envelope P))

theorem coordinates_internal (d : Rudimentary D) (hP : P ∈ D) (hH : H ∈ D) :
    coordinates P H ∈ D := by
  have hy : envelope P ∈ D := d.union _ (d.union _ (d.union _ hP))
  have ht := d.product _ hH _ hy
  exact d.comp _ hP _ ht _ hH _ (d.inc _ hP _ ht) _ (d.fst _ hH _ hy)

theorem pair_mem_coordinates :
    pair p z ∈ coordinates P H ↔ p ∈ P ∧ z ∈ H ∧ ∃ n, pair z n ∈ p := by
  rw [coordinates, pair_mem_compose]
  constructor
  · rintro ⟨hp,hz,t,_,hi,hf⟩
    obtain ⟨n,_,rfl⟩ := (pair_mem_sep.mp hf).2.2
    exact ⟨hp,hz,n,(pair_mem_sep.mp hi).2.2⟩
  · rintro ⟨hp,hz,n,he⟩
    have hn := mem_envelope hp he
    have ht := pair_mem_prod.mpr ⟨hz,hn⟩
    exact ⟨hp,hz,_,ht,pair_mem_sep.mpr ⟨hp,ht,he⟩,
      pair_mem_sep.mpr ⟨ht,hz,n,hn,rfl⟩⟩

/-- For a relation R from X to H, retain all strict upper bounds in H. -/
def bounds (X H R : ZFSet.{u}) :=
  prod X H \ compose X H H R (prod H H \ ltGraph H)

/-- Select the least bound, including zero for an empty fibre. -/
def minima (X H B : ZFSet.{u}) :=
  B \ compose X H H B (ltGraph H)

theorem bounds_internal (d : Rudimentary D) (hX : X ∈ D) (hH : H ∈ D) (hR : R ∈ D) :
    bounds X H R ∈ D :=
  d.diff _ (d.product _ hX _ hH) _
    (d.comp _ hX _ hH _ hH _ hR _ (d.diff _ (d.product _ hH _ hH) _ (d.lt _ hH)))

theorem minima_internal (d : Rudimentary D) (hX : X ∈ D) (hH : H ∈ D) (hR : R ∈ D) :
    minima X H R ∈ D :=
  d.diff _ hR _ (d.comp _ hX _ hH _ hH _ hR _ (d.lt _ hH))

theorem pair_mem_bounds :
    pair x z ∈ bounds X H R ↔
      x ∈ X ∧ z ∈ H ∧ ∀ y ∈ H, pair x y ∈ R → y ∈ z := by
  rw [bounds, mem_sdiff, pair_mem_prod, pair_mem_compose]
  constructor
  · rintro ⟨⟨hx,hz⟩,hn⟩
    refine ⟨hx,hz,fun y hy he => ?_⟩
    by_contra hne
    exact hn ⟨hx,hz,y,hy,he,mem_sdiff.mpr ⟨pair_mem_prod.mpr ⟨hy,hz⟩,
      fun ht => hne (pair_mem_sep.mp ht).2.2⟩⟩
  · rintro ⟨hx,hz,ha⟩
    refine ⟨⟨hx,hz⟩,?_⟩
    rintro ⟨_,_,y,hy,hxy,hbad⟩
    exact (mem_sdiff.mp hbad).2 (pair_mem_sep.mpr ⟨hy,hz,ha y hy hxy⟩)

theorem pair_mem_minima (hR : R ⊆ prod X H) :
    pair x z ∈ minima X H R ↔ pair x z ∈ R ∧ ∀ y ∈ H, y ∈ z → pair x y ∉ R := by
  rw [minima, mem_sdiff, pair_mem_compose]
  constructor
  · rintro ⟨he,hn⟩
    obtain ⟨hx,hz⟩ := pair_mem_prod.mp (hR he)
    exact ⟨he,fun y hy hyz hxy => hn ⟨hx,hz,y,hy,hxy,pair_mem_sep.mpr ⟨hy,hz,hyz⟩⟩⟩
  · rintro ⟨he,hn⟩
    refine ⟨he,?_⟩
    rintro ⟨_,_,y,hy,hxy,hyz⟩
    exact hn y hy (pair_mem_sep.mp hyz).2.2 hxy

theorem minima_function (hR : R ⊆ prod X h.toZFSet)
    (ht : ∀ x ∈ X, ∃ z, pair x z ∈ R) :
    IsFunc X h.toZFSet (minima X h.toZFSet R) := by
  refine ⟨fun _ he => hR (mem_sdiff.mp he).1,?_⟩
  intro a ha
  let T : Set ZFSet.{u} := {t | pair a t ∈ R}
  obtain ⟨b,hb,hm⟩ := ZFSet.mem_wf.has_min T (ht a ha)
  refine ⟨b,(pair_mem_minima hR).mpr ⟨hb,fun c _ hcb hc => hm c hc hcb⟩,?_⟩
  intro c hc
  obtain ⟨hc',hn⟩ := (pair_mem_minima hR).mp hc
  have hbH := (pair_mem_prod.mp (hR hb)).2
  have hcH := (pair_mem_prod.mp (hR hc')).2
  obtain ⟨i,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hbH
  obtain ⟨j,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hcH
  rcases lt_trichotomy j i with hji|he|hij
  · exact (hm _ hc' (Ordinal.toZFSet_mem_toZFSet_iff.mpr hji)).elim
  · rw [he]
  · exact (hn _ hbH (Ordinal.toZFSet_mem_toZFSet_iff.mpr hij) hb).elim

theorem horizontal_bound (d : Rudimentary D) (direct : Direct D h)
    {β : Ordinal.{u}} (hβ : β < h)
    (hR : R ∈ D)
    (bounded : ∀ i ∈ cut D β, ∃ a < h, ∀ k : Ordinal.{u}, k < h → pair i k.toZFSet ∈ R → k < a) :
    ∃ a < h, ∀ i ∈ cut D β, ∀ k : Ordinal.{u}, k < h → pair i k.toZFSet ∈ R → k < a := by
  let X := cut D β
  let B := bounds X h.toZFSet R
  have hX := direct.ranks β hβ
  have hB : B ∈ D := bounds_internal d hX direct.mem hR
  have hs : B ⊆ prod X h.toZFSet := fun _ he => (mem_sdiff.mp he).1
  have ht : ∀ i ∈ X, ∃ z, pair i z ∈ B := by
    intro i hi
    obtain ⟨a,ha,hh⟩ := bounded i hi
    refine ⟨a.toZFSet,pair_mem_bounds.mpr ⟨hi,Ordinal.toZFSet_mem_toZFSet_iff.mpr ha,?_⟩⟩
    intro y hy he
    obtain ⟨k,hk,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hh k hk he)
  have hfun := minima_function hs ht
  have hm := minima_internal d hX direct.mem hB
  obtain ⟨a,ha,hu⟩ := direct.noCofinal β hβ _ hm hfun
  refine ⟨a,ha,?_⟩
  intro i hi k hk he
  obtain ⟨z,hz,_⟩ := hfun.2 i hi
  obtain ⟨b,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp (pair_mem_prod.mp (hfun.1 hz)).2
  have hb := pair_mem_bounds.mp ((pair_mem_minima hs).mp hz).1
  have hkb := hb.2.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hk) he
  exact (Ordinal.toZFSet_mem_toZFSet_iff.mp hkb).trans_le (hu i hi b hz)

/-- Bound simultaneously the supports of all possible outputs of a partial
table with small-rank domain. Completion by zero is handled by the minimum
of the bounds on the empty fibre. -/
theorem table_bound (d : Rudimentary D) (direct : Direct D h)
    (hI : I ∈ D) (hsmall : I.rank < h)
    (hP : P ∈ D) (hF : F ∈ D) (table : PartialTable I P F)
    (supp : ∀ p ∈ P, Supported h p) :
    ∃ a < h, ∀ i p : ZFSet.{u}, pair i p ∈ F → ∀ k < h, Uses p k → k < a := by
  let X := cut D I.rank
  let R := compose X P h.toZFSet F (coordinates P h.toZFSet)
  have hX := direct.ranks _ hsmall
  have hR : R ∈ D := d.comp _ hX _ hP _ direct.mem _ hF _
    (coordinates_internal d hP direct.mem)
  have hb : ∀ i ∈ X, ∃ a < h, ∀ k : Ordinal.{u}, k < h → pair i k.toZFSet ∈ R → k < a := by
    intro i _
    by_cases hi : ∃ p, pair i p ∈ F
    · obtain ⟨p,hp⟩ := hi
      obtain ⟨a,ha,hu⟩ := supp p (pair_mem_prod.mp (table.1 hp)).2
      refine ⟨a,ha,?_⟩
      intro k hk he
      obtain ⟨_,_,q,_,hq,hqk⟩ := pair_mem_compose.mp he
      obtain rfl := table.2 _ _ _ hp hq
      exact hu k hk (pair_mem_coordinates.mp hqk).2.2
    · refine ⟨0,direct.limit.pos,?_⟩
      intro k _ he
      obtain ⟨_,_,p,_,hp,_⟩ := pair_mem_compose.mp he
      exact (hi ⟨p,hp⟩).elim
  obtain ⟨a,ha,hu⟩ := horizontal_bound d direct hsmall hR hb
  refine ⟨a,ha,?_⟩
  intro i p he k hk hpk
  obtain ⟨hi,hp⟩ := pair_mem_prod.mp (table.1 he)
  have hix : i ∈ X := mem_cut.mpr ⟨rank_lt_of_mem hi,d.trans.mem_trans hi hI⟩
  have hkh := Ordinal.toZFSet_mem_toZFSet_iff.mpr hk
  exact hu i hix k hk (pair_mem_compose.mpr
    ⟨hix,hkh,p,hp,he,pair_mem_coordinates.mpr ⟨hp,hkh,hpk⟩⟩)

/-- An actual product of ground sets of ranks below a limit has rank
below the limit. -/
theorem rank_prod_lt (lim : IsSuccLimit h) (hx : X.rank < h) (hy : Y.rank < h) :
    (prod X Y).rank < h := by
  have hxy : (X ∪ Y).rank < h := by rw [rank_union]; exact max_lt hx hy
  have hs : prod X Y ⊆ powerset (powerset (X ∪ Y)) := by
    unfold ZFSet.prod ZFSet.pairSep
    exact ZFSet.sep_subset
  apply (rank_mono hs).trans_lt
  rw [rank_powerset,rank_powerset]
  exact lim.succ_lt (lim.succ_lt hxy)

/-- All outcomes of all deciding extensions are bounded at once, including
decisions incompatible with the particular generic in which a list lives.
The input graph is the partial decision relation on (index, prefix). -/
theorem quotient_support (d : Rudimentary D) (direct : Direct D h)
    {τ : Ordinal.{u}} (ht : τ < h) (hX : X ∈ D) (hle : X.rank < h)
    (hP : P ∈ D) (hF : F ∈ D) (table : PartialTable (prod τ.toZFSet X) P F)
    (supp : ∀ p ∈ P, Supported h p) :
    ∃ a < h, ∀ i s p : ZFSet.{u}, pair (pair i s) p ∈ F →
      ∀ k < h, Uses p k → k < a := by
  have hi := d.product _ (d.trans.mem_trans
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr ht) direct.mem) _ hX
  have hs := rank_prod_lt direct.limit ((Ordinal.rank_toZFSet τ).trans_lt ht) hle
  obtain ⟨a,ha,hu⟩ := table_bound d direct hi hs hP hF table supp
  exact ⟨a,ha,fun i s p => hu (pair i s) p⟩

/-- The master condition uses all images, including those currently inactive.
No smallness of the image rank or wellorder of the domain in the ground. -/
theorem master_support (d : Rudimentary D) (direct : Direct D h)
    (hX : X ∈ D) (hle : X.rank < h) (hP : P ∈ D)
    (hF : F ∈ D) (graph : IsFunc X P F) (supp : ∀ p ∈ P, Supported h p) :
    ∃ a < h, ∀ s p : ZFSet.{u}, pair s p ∈ F → ∀ k < h, Uses p k → k < a := by
  apply table_bound d direct hX hle hP hF _ supp
  refine ⟨graph.1,?_⟩
  intro i p q hp hq
  exact (graph.2 i (pair_mem_prod.mp (graph.1 hp)).1).unique hp hq

end

end UniversalDet.Iteration

