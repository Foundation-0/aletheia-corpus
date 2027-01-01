import Exclusion.Predecessors

namespace VerificationMaster.Exclusion
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Classical
variable {W D K L M N N₀ T I J X Y U V F G A B i j k H P Q f g x y z a b q r : Z}
set_option maxHeartbeats 1900000

/-- Retain just the bounded tests needed to recognize the unique ordinal
assigned to a name. This avoids selecting a presentation for every measure. -/
def Chart (D K N J B : Z) :=
  J.IsOrdinal ∧ IsFunc (names D K) J B ∧
  (∀ a ∈ J, ∃ f ∈ names D K, pair f a ∈ B) ∧
  ∀ f ∈ names D K, ∀ g ∈ names D K, (ev B f ∈ ev B g ↔ Lower N f g)

theorem chart_of_power (h : OrdinalPower D K N J B) : Chart D K N J B :=
  ⟨h.ordinal,h.fn,h.onto,fun _ a _ b => h.lt (entry h.fn a) (entry h.fn b)⟩

theorem Chart.sub (b : Chart D K N J B) (c : Chart D K N I A)
    (a : f ∈ names D K) : ev B f ⊆ ev A f := by
  generalize e : ev B f = x
  induction x using ZFSet.mem_wf.induction generalizing f with
  | h x ih =>
    intro j d
    have u := value b.2.1 a
    rw [e] at u
    have jJ : j ∈ J := b.1.mem_trans d u
    obtain ⟨g,t,w⟩ := b.2.2.1 j jJ
    have eq := ev_eq (isFunc_iff.mp b.2.1).2.1 w
    have r := (b.2.2.2 _ t _ a).mp (by rwa [eq,e])
    have v := (c.2.2.2 _ t _ a).mpr r
    have s := ih j d t eq
    rcases ((b.1.mem jJ).subset_iff_eq_or_mem (c.1.mem (value c.2.1 t))).mp s with l|l
    · rwa [l]
    exact (c.1.mem (value c.2.1 a)).mem_trans l v

def readHeight (D K T N f : Z) :=
  ⋃₀ (T.sep fun x => ∃ J ∈ D, ∃ B ∈ D, Chart D K N J B ∧ ev B f = x)

theorem height_eq (h : OrdinalPower D K N J B) (a : f ∈ names D K)
    (b : ev B f ∈ T) : readHeight D K T N f = ev B f := by
  have p := chart_of_power h
  apply singleton_union b
  intro y _
  constructor
  · rintro ⟨I,_,A,_,q,rfl⟩
    ext z
    exact ⟨fun t => q.sub p a t,fun t => p.sub q a t⟩
  rintro rfl
  exact ⟨_,h.height,_,h.graph,p,rfl⟩

def decodeAt (D K T r P Q x : Z) :=
  readHeight D K T (⋃₀ ((measures D K).sep fun N => ev r N = ev P (col D (natZ 0) x)))
    (ev Q (col D (natZ 1) x))

theorem decode_fn (m : ModelsZF D) (k : K ∈ D) (t : T ∈ D)
    (u : r ∈ D) (v : P ∈ D) (w : Q ∈ D) : Fn D (decodeAt D K T r P Q) := by
  have a := names_old m k
  have b := measures_internal m k
  have c := col_fn m (natZ_mem m 0)
  have d := col_fn m (natZ_mem m 1)
  unfold decodeAt readHeight Chart Lower
  generalize col D (natZ 0) = g at c ⊢
  generalize col D (natZ 1) = f at d ⊢
  zf

theorem lower (m : ModelsZF D) (ad : AD D) (t : Theta D T) (k : K ∈ T)
    (c : Initial D K)
    (tall : ∀ L ∈ T, ∃ N J B, OrdinalPower D K N J B ∧ L ∈ J)
    (hr : r ∈ D) (i : TA.Index (measures D K) I r) : T ⊆ I := by
  apply (i.ord.notMem_iff_subset t.2.1).mp
  intro bad
  obtain ⟨x,h⟩ := t.2.2.1
  obtain ⟨N,_,_,z,_⟩ := tall _ h
  have ne : I.Nonempty := ⟨_,value i.fn (measures_iff.mpr z.base)⟩
  obtain ⟨P,v,_,p⟩ := t.2.2.2.2 _ bad ne
  obtain ⟨Q,w,_,q⟩ := box m t ad k k c.1
  have emb : Emb D T T :=
    emb_of_fn m t.1 (q := fun x => x) (by model) (fun _ x => x) fun _ _ _ _ j => j
  obtain ⟨A,d,rp⟩ := emb
  apply Coding.no_cover m t d rp (decode_fn m (m.trans _ t.1 k) t.1 hr v w)
  intro y b
  have e := rp.1 _ b
  obtain ⟨M,J,B,j,l⟩ := tall _ e
  have hn := measures_iff.mpr j.base
  obtain ⟨g,a,eq⟩ := p _ (value i.fn hn)
  obtain ⟨F,u,qf⟩ := j.onto _ l
  have val := ev_eq (isFunc_iff.mp j.fn).2.1 qf
  obtain ⟨f,c,z⟩ := q F (mem_sep.mp u).1
  obtain ⟨p₀,p₁,_⟩ := find_cols m a c a
  have pick : ⋃₀ ((measures D K).sep fun R => ev r R = ev r M) = M := by
    apply singleton_union hn
    intro Z a
    refine ⟨fun t => ?_,by rintro rfl; rfl⟩
    have g := entry i.fn a
    rw [t] at g
    exact i.inj g (entry i.fn hn)
  refine ⟨_,triple_old m (mem_powers.mp a).1 (mem_powers.mp c).1 (mem_powers.mp a).1,?_⟩
  rw [decodeAt,p₀,p₁,eq,z,pick,height_eq j u (by rwa [val]),val]

theorem length_exact (m : ModelsZF D) (ad : AD D) (t : Theta D T) (k : K ∈ T)
    (c : Initial D K) (s : SmallOrders D K)
    (tall : ∀ L ∈ T, ∃ N J B, OrdinalPower D K N J B ∧ L ∈ J)
    (_hi : I ∈ D) (hr : r ∈ D) (i : TA.Index (measures D K) I r)
    (onto : ∀ j ∈ I, ∃ N ∈ measures D K, ev r N = j)
    (less : ∀ P Q, IsMeasure D K P → IsMeasure D K Q →
      (Ketonen D K P Q ↔ ev r P ∈ ev r Q)) : I = T := by
  ext x
  exact ⟨fun a => upper m ad t k c s hr i onto less a,fun a => lower m ad t k c tall hr i a⟩

end
end VerificationMaster.Exclusion
