import Exclusion.Def
import SupportBase.TraceStep
import Coding.PairBound

namespace VerificationMaster.Exclusion
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Classical
variable {W D K L M N N₀ T I J X Y U V F G A B j k x y z a b q r : Z}
set_option maxHeartbeats 1900000

theorem later (m : ModelsZF D) (t : Theta D T) (h : x ∈ T) :
    ∃ y ∈ T, x ∈ y := by
  obtain ⟨y,a,b,_⟩ := Coding.next_box m t h
  exact ⟨_,a,b⟩

theorem box (m : ModelsZF D) (t : Theta D T) (ad : AD D)
    (h : L ∈ T) (k : j ∈ T) (w : omegaZ ∈ L) :
    ImageOf D (Cantor D) (powers D (prod L j)) := by
  have o := t.2.1
  have b : L ∪ j ∈ T := by
    rcases either_union (o.mem h) (o.mem k) with e|e <;> rwa [e]
  have a : omegaZ ∈ L ∪ j := mem_union.mpr (.inl w)
  have s : prod L j ⊆ prod (L ∪ j) (L ∪ j) := by
    intro z e
    obtain ⟨x,c,y,d,rfl⟩ := mem_prod.mp e
    exact pair_mem_prod.mpr ⟨mem_union.mpr (.inl c),mem_union.mpr (.inr d)⟩
  obtain ⟨P,p,f,g⟩ := (pairing m (m.trans _ t.1 b) (o.mem b)
    ((o.mem b).subset_of_mem a)).down s
  have u := m.product (m.trans _ t.1 h) (m.trans _ t.1 k)
  have v := m.power _ (m.trans _ t.1 b)
  let read (Y : Z) := (prod L j).sep fun z => ev P z ∈ Y
  have d : Fn D read := by unfold read; model
  apply ImageOf.comp m (cantor_mem m) (Reduction.below_coding m ad t b ⟨_,a⟩)
  apply image_fn m v d
  · exact fun _ r => mem_powers.mpr ⟨d.val (m.trans _ v r),sep_subset⟩
  intro A r
  obtain ⟨old,sub⟩ := mem_powers.mp r
  refine ⟨im A (ev P),mem_powers.mpr ⟨im_mem m old (by model),?_⟩,?_⟩
  · intro i e
    obtain ⟨x,ex,rfl⟩ := im_iff.mp e
    exact f _ (sub ex)
  ext z
  unfold read
  rw [mem_sep]
  constructor
  · rintro ⟨e,c⟩
    obtain ⟨x,ex,eq⟩ := im_iff.mp c
    exact g _ (sub ex) _ e eq ▸ ex
  exact fun e => ⟨sub e,im_iff.mpr ⟨_,e,rfl⟩⟩

theorem real_bound (m : ModelsZF D) (t : Theta D T) (c : Coding.Covers D)
    (h : X ∈ D) (s : ImageOf D (Cantor D) X) {g : Z → Z} (v : Fn D g) :
    ∃ b ∈ T, ∀ x ∈ X, g x ∈ T → g x ∈ b := by
  obtain ⟨H,hh,_,p⟩ := s
  let G := graphOn X g
  have old : G ∈ D := graph_mem m h v
  by_contra n
  have un (y : Z) (hy : y ∈ T) : ∃ x ∈ X, g x ∈ T ∧ y ∈ g x := by
    obtain ⟨z,hz,e⟩ := later m t hy
    by_contra! l
    refine n ⟨_,hz,fun i a b => ?_⟩
    have sub := ((t.2.1.mem hy).notMem_iff_subset (t.2.1.mem b)).mp (l i a b)
    rcases ((t.2.1.mem b).subset_iff_eq_or_mem (t.2.1.mem hy)).mp sub with k|k
    · rwa [k]
    exact (t.2.1.mem hz).mem_trans k e
  obtain ⟨I,hi,F,hf,w⟩ := Coding.simultaneous m t c
  have emb : Emb D T T :=
    emb_of_fn m t.1 (q := fun x => x) (by model) (fun _ a => a) fun _ _ _ _ j => j
  obtain ⟨J,b,q⟩ := emb
  apply Coding.no_cover m t b q (Coding.read_fn m hi hf old hh)
  intro j k
  obtain ⟨i,l,z,d⟩ := un _ (q.1 _ k)
  obtain ⟨y,o,f⟩ := p i l
  obtain ⟨a,ha,b,hb,d⟩ := w _ z ⟨_,d⟩ _ d
  obtain ⟨p₀,p₁,p₂⟩ := find_cols m o ha hb
  refine ⟨_,triple_old m (mem_powers.mp o).1 (mem_powers.mp ha).1 (mem_powers.mp hb).1,?_⟩
  unfold Coding.candidateRead G
  rwa [p₀,p₁,p₂,f,ev_graph l]

end
end VerificationMaster.Exclusion
