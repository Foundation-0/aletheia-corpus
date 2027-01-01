import Coding.PairLaw

namespace VerificationMaster.Coding
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Classical
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000

open Propagation Search.Code.Listing

def SquareBound (D K : Z) := omegaZ ∈ K ∧ ∀ i ∈ K, ¬ Emb D K i

theorem initial (m : ModelsZF D) (t : Theta D K) : SquareBound D K := by
  refine ⟨?_,?_⟩
  · have w : omegaZ.IsOrdinal := isOrdinal_toZFSet _
    by_contra n
    apply t.2.2.2.1
    apply Reduction.image_emb m t.1 (cantor_mem m) t.2.2.1
    apply emb_of_fn m t.1 (q := fun x => x) (by model) _ (fun _ _ _ _ r => r)
    intro i a
    obtain ⟨j,rfl⟩ := omegaZ_cases ((w.notMem_iff_subset t.2.1).mp n a)
    exact tag_real m j
  intro i h emb
  obtain ⟨F,hF,p,b⟩ := emb
  obtain ⟨x,e⟩ := t.2.2.1
  exact t.2.2.2.1 (ImageOf.comp m (cantor_mem m) (t.2.2.2.2 _ h ⟨_,p x e⟩)
    (Reduction.image_emb m t.1 (m.trans _ t.1 h) t.2.2.1 ⟨_,hF,p,b⟩))

theorem next_box (m : ModelsZF D) (t : Theta D K) (h : i ∈ K) :
    ∃ j ∈ K, i ∈ j ∧ ¬ Emb D K (prod j j) := by
  obtain ⟨w,n⟩ := initial m t
  have r : ∃ x ∈ K, i ⊆ x ∧ omegaZ ⊆ x := by
    have o : omegaZ.IsOrdinal := isOrdinal_toZFSet _
    by_cases g : i ∈ omegaZ
    · exact ⟨_,w,fun _ b => o.mem_trans b g,fun _ a => a⟩
    exact ⟨_,h,fun _ a => a,((t.2.1.mem h).notMem_iff_subset o).mp g⟩
  obtain ⟨x,hx,u,v⟩ := r
  have p : ∃ j ∈ K, x ∈ j := by
    by_contra! bad
    apply n x hx
    apply (Propagation.shrink m (m.trans _ t.1 hx) v).down
    intro y a
    rcases (t.2.1.mem a).mem_trichotomous (t.2.1.mem hx) with g|g|g
    · exact mem_insert_of_mem _ g
    · exact mem_insert_iff.mpr (.inl g)
    exact (bad y a g).elim
  obtain ⟨j,b,c⟩ := p
  have d : omegaZ ⊆ j := fun _ e => (t.2.1.mem b).mem_trans (v e) c
  refine ⟨_,b,?_,?_⟩
  · rcases ((t.2.1.mem h).subset_iff_eq_or_mem (t.2.1.mem hx)).mp u with g|g
    · rwa [g]
    exact (t.2.1.mem b).mem_trans g c
  rintro ⟨F,hF,f,l⟩
  obtain ⟨G,hG,q,r⟩ := Propagation.pairing m (m.trans _ t.1 b) (t.2.1.mem b) d
  apply n j b
  exact emb_of_fn m t.1 (q := fun x => ev G (ev F x)) (by model)
    (fun _ e => q _ (f _ e)) fun _ e _ k g => l _ e _ k (r _ (f _ e) _ (f _ k) g)

theorem place_bound (m : ModelsZF D) (t : Theta D K) (a : z ∈ prod K K)
    (l : Place D K (prod K K) i z) : i ∈ K := by
  by_contra e
  obtain ⟨w,u⟩ := prioritize m t.1 t.2.1
  have r := (place_iff t.2.1 w u).mp l
  have sub := (r.ordinal.notMem_iff_subset t.2.1).mp e
  obtain ⟨j,b,c,n⟩ := next_box m t (level_mem t.2.1 a)
  obtain ⟨L,hL,F,hF,p,hi,hz⟩ := r
  have v : K ⊆ L := fun _ hk => (ordinal_iff.mp p.1).mem_trans (sub hk) hi
  have get (y) (k : y ∈ K) : Listing.Index D (prod K K) w.graph y (ev F y) :=
    ⟨_,hL,_,hF,p,v k,entry p.2.1 (v k)⟩
  refine n ⟨_,hF,?_,?_⟩
  · intro y hy
    obtain ⟨A,_,q,r,d⟩ := p.have (v hy) (entry p.2.1 (v hy))
    apply below_box t.2.1 (q.1 _ r) b c
    apply ((u _ _ d).2 z _).1
    apply (q.2 _ a).mpr
    intro k hk h
    have f := (ordinal_iff.mp p.1).mem_trans hk (v hy)
    have eq := Listing.index_unique w
      (show Listing.Index D (prod K K) w.graph k z from ⟨_,hL,_,hF,p,f,h⟩)
      ⟨_,hL,_,hF,p,hi,hz⟩
    exact mem_asymm hk (eq.symm ▸ sub hy)
  intro x hx y hy eq
  exact Listing.index_unique w (eq ▸ get x hx) (get _ hy)

theorem pair_exists (m : ModelsZF D) (t : Theta D K) (h : ModelsZF H)
    (s : H ⊆ D) (k : K ∈ H) : ∃ P ∈ H, pairOp H K K K K P := by
  obtain ⟨w,u⟩ := prioritize h k t.2.1
  have a := h.product k k
  obtain ⟨_,_,_,_,_,_,_,c⟩ := portion h a w
  let f := position H K w.graph (prod K K)
  have g := w.member
  have d : Fn H f := by
    unfold f position Listing.Index Listing.Portion Listing.OrdinalTest Listing.Unused
    zf
  have hit (x : Z) (e : x ∈ prod K K) :
      f x ∈ K ∧ Place H K (prod K K) (f x) x := by
    obtain ⟨i,_,r⟩ := c _ e
    have l := (place_iff t.2.1 w u).mpr r
    have b := place_bound m t e (l.lift s)
    have eq : f x = i := singleton_union b fun _ _ =>
      ⟨fun d => Listing.index_unique w d r,by rintro rfl; exact r⟩
    rwa [eq,and_iff_right b]
  refine ⟨_,graph_mem h a d,_,a,pair_domain.mpr rfl,graph_fn (fun _ e => (hit _ e).1),?_⟩
  intro x hx i _ r
  rw [(pair_graphOn.mp r).2]
  exact (hit _ hx).2

end
end VerificationMaster.Coding
