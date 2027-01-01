import Transfer.Local

/-! Moving local detection from the actual inner model to two smaller
canonical cuts. Only the source cut has an initial rank hypothesis.
Target closure is a consequence of detection. -/
namespace UniversalDet.Stronger.Transfer
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Foundations Foundations.Berkeley
open Foundations.Transfer
variable {M W J L D V K B A X Y F Q R : Z} {κ δ η α β θ ζ : Ord} {i : Z → Z}


theorem rank_trace (sub : J ⊆ D) (t : J.IsTransitive) (cap : rankIn D θ ∈ J)
    (le : α ≤ θ) : rankIn J α = rankIn D α := by
  ext x
  rw [rankIn_iff,rankIn_iff]
  exact ⟨fun h => ⟨sub h.1,h.2⟩,
    fun h => ⟨t _ cap (rankIn_iff.mpr ⟨h.1,h.2.trans_le le⟩),h.2⟩⟩

theorem power_trace (sub : J ⊆ D) (t : J.IsTransitive) (cap : rankIn D θ ∈ J)
    (lt : B.rank < θ) : B.powerset ∩ J = B.powerset ∩ D := by
  ext x
  simp only [mem_inter,mem_powerset]
  exact ⟨fun h => ⟨h.1,sub h.2⟩,
    fun h => ⟨h.1,t _ cap (rankIn_iff.mpr ⟨h.2,(rank_mono h.1).trans_lt lt⟩)⟩⟩

theorem trace (d : ModelsZF D) (low : M ⊆ W) (ap : Approx.Property W D δ)
    (hd : δ.toZFSet ∈ D) (hb : B ∈ D)
    (sub : J ⊆ D) (t : J.IsTransitive) (cap : rankIn D θ ∈ J)
    (lim : IsSuccLimit θ) (lt : δ < θ) (pad : B.rank < θ) :
    Local M J δ B := by
  change Detect M (rankIn J δ) B ((prod (rankIn J δ) B).powerset ∩ J) (B.powerset ∩ J)
  rw [rank_trace sub t cap lt.le,power_trace sub t cap pad,
    power_trace sub t cap (rank_prod_lt lim ((rankIn_le D δ).trans_lt lt) pad)]
  exact detect d low hd hb ap

/-- Test an arbitrary D-subset by pulling its membership predicate
back to each low-rank domain X. Only the preimage has to cross
from D to L, by the common bound. -/
theorem pull (d : ModelsZF D) (l : ModelsZF L) (sub : L ⊆ D)
    (base : rankIn D δ ⊆ L) (hb : B ∈ L) (ha : A ∈ D) : Test L δ B A := by
  intro X hx f hf fn
  obtain ⟨xl,lt⟩ := rankIn_iff.mp hx
  have fl := (mem_inter.mp hf).2
  let R := X.sep fun x => ∃ y ∈ A, pair x y ∈ f
  have hr : R ∈ D := by
    have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
        ∃ y ∈ v (some 0), pair (v none) y ∈ v (some 1)) := by firstOrder
    exact e.sep d (sub xl) ![A,f] (by intro j; fin_cases j; exact ha; exact sub fl)
  have rl := base (rankIn_iff.mpr ⟨hr,(rank_mono (show R ⊆ X from sep_subset)).trans_lt lt⟩)
  let S := B.sep fun y => ∃ x ∈ R, pair x y ∈ f
  have hs : S ∈ L := by
    have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
        ∃ x ∈ v (some 0), pair x (v none) ∈ v (some 1)) := by firstOrder
    exact e.sep l hb ![R,f] (by intro j; fin_cases j; exact rl; exact fl)
  refine ⟨_,mem_inter.mpr ⟨mem_powerset.mpr (show S ⊆ B from sep_subset),hs⟩,?_⟩
  intro x h y k a
  constructor
  · intro p
    obtain ⟨z,r,e⟩ := (mem_sep.mp p).2
    obtain ⟨u,v,w,t⟩ := mem_sep.mp r
    rwa [(fn.2 z u).unique e t]
  intro p
  exact mem_sep.mpr ⟨k,x,mem_sep.mpr ⟨h,y,p,a⟩,a⟩

/-- This argument establishes agreement at the *whole* target rank.
For x in D of low enough rank the induction first puts every member of x
into the target rank. Detection then puts x itself into L. -/
theorem full (d : ModelsZF D) (l : ModelsZF L) (sub : L ⊆ D) (low : rankIn D δ ⊆ L)
    (hb : rankIn L α ∈ L) (test : Local (rankIn W ζ) L δ (rankIn L α))
    (v : L ⊆ rankIn W ζ) (w : D ⊆ W) : rankIn L α = rankIn D α := by
  ext x
  constructor
  · intro h
    obtain ⟨a,b⟩ := rankIn_iff.mp h
    exact rankIn_iff.mpr ⟨sub a,b⟩
  induction x using WellFounded.induction
      (show WellFounded (fun a b : Z => a.rank < b.rank) from
        InvImage.wf ZFSet.rank (inferInstance : WellFoundedLT Ord)) with
  | h x ih =>
    intro hx
    obtain ⟨xd,lt⟩ := rankIn_iff.mp hx
    have s : x ⊆ rankIn L α := fun _ e =>
      ih _ (rank_lt_of_mem e) (rankIn_iff.mpr ⟨d.trans _ xd e,(rank_lt_of_mem e).trans lt⟩)
    have xv := rankIn_iff.mpr ⟨w xd,(rank_mono s).trans_lt (rankIn_iff.mp (v hb)).2⟩
    exact rankIn_iff.mpr ⟨(mem_inter.mp (test x xv s (pull d l sub low hb xd))).2,lt⟩

end
end UniversalDet.Stronger.Transfer
