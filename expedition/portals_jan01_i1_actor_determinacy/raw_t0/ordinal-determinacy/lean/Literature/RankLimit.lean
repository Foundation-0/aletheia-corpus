import Literature.Observations
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000
open Boundary.ChoiceGame Stronger.Cone Companion Classical
variable {M N T W : Z} {p : ℕ → Z}
namespace Game


def input (D A : Z) (f : Z → Z) :=
  (sequences D omegaZ).sep fun x => ∃ b ∈ A, Codes D (f x) b

theorem limiting (m : ModelsZF D) (k : OmegaOne D K) (ha : A ∈ K) (hx : X ∈ D) (hb : B ∈ D)
    (s : ∀ x ∈ X, ∃ b ∈ A, Codes D (ev B x) b)
    (h : Shrink D X p) (check : Checks D K X B A p)
    (ap : ∀ i ∈ omegaZ, Later p fun x => (i ∈ ev B x ↔ i ∈ z)) :
    ∃ b ∈ A, Codes D z b := by
  let W := RankBound.table D K X B
  have ow : W ∈ D := RankBound.table_in m k hx hb
  obtain ⟨⟨b,e⟩,g,r⟩ := check
  dsimp only at e
  obtain ⟨x,x₀,u⟩ := e.get h
  obtain ⟨c,hc,t⟩ := s x x₀
  have bA : b ∈ A := by rwa [← u,read_eq m k (k.ord.mem_trans hc ha) t]
  have bK := k.ord.mem_trans bA ha
  have old := m.trans _ k.old bK
  have w := m.omega_mem
  have valid : Later p (fun x => x ∈ X ∧ ∃ F ∈ D, Presents D (ev B x) b F) := by
    apply ((all h (P := fun x => x ∈ X) fun _ a => a).and h e).mono
    rintro x ⟨l,y⟩
    obtain ⟨a,t,c⟩ := s x l
    rw [read_eq m k (k.ord.mem_trans t ha) c] at y
    exact ⟨l,y ▸ c.2⟩
  let f := fun a => graphOn X fun x => fwd W x a
  have fo : Fn D f := by unfold f fwd RankBound.Mark; model
  have choice' (a : Z) (l : a ∈ b) : ∃ i ∈ omegaZ,
      Later p (fun x => ev (ev (graphOn b f) a) x = i) := by
    rw [ev_graph l]
    obtain ⟨i,d⟩ := g a ((k.ord.mem ha).mem_trans l bA)
    dsimp only at d
    obtain ⟨x,y,⟨_,F,o,t⟩,eq⟩ := (valid.and h d).get h
    rw [fwd_eq k y bK o t l] at eq
    refine ⟨_,eq ▸ t.1.1 a l,?_⟩
    apply (valid.and h d).mono
    rintro x ⟨v,d⟩
    unfold f
    rwa [ev_graph v.1]
  obtain ⟨G,hg,fn,st⟩ := settle m h old w (graph_mem m old fo) choice'
  have atg (a : Z) (l : a ∈ b) : Later p fun x => fwd W x a = ev G a := by
    have v := st a l
    rw [ev_graph l] at v
    apply (valid.and h v).mono
    rintro x ⟨q,t⟩
    unfold f at t
    rwa [ev_graph q.1] at t
  refine ⟨_,bA,k.ord.mem bK,_,hg,⟨fun _ l => value fn l,?_⟩,?_⟩
  · intro i u j v e
    obtain ⟨x,y,⟨_,F,o,t⟩,a,b⟩ := (valid.and h ((atg i u).and h (atg j v))).get h
    unfold W at a b
    rw [← a,← b,fwd_eq k y bK o t u,fwd_eq k y bK o t v] at e
    exact t.1.2 _ u _ v e
  intro i hi j hj
  have same := ap _ (num_mem m hi hj)
  constructor
  · intro bit
    obtain ⟨a,va⟩ := r i hi
    obtain ⟨d,vd⟩ := r j hj
    dsimp only at va vd
    have later := (valid.and h same).and h (va.and h vd)
    have relation : Later p (fun x => a ∈ b ∧ d ∈ b ∧ fwd W x a = i ∧
        fwd W x d = j ∧ (a ∈ d ∨ a = d)) := by
      apply later.mono
      rintro x ⟨⟨⟨y,F,o,t⟩,eq⟩,ea,ed⟩
      obtain ⟨l,s',q,u',rfl,rfl,v⟩ := (t.2 _ hi _ hj).mp (eq.mpr bit)
      rw [back_eq k y ha bA o t s'] at ea
      rw [back_eq k y ha bA o t u'] at ed
      subst a d
      exact ⟨s',u',fwd_eq k y bK o t s',fwd_eq k y bK o t u',v⟩
    obtain ⟨_,_,l,u,_⟩ := relation.get h
    obtain ⟨_,_,⟨_,_,s,t,v⟩,va,vd⟩ := (relation.and h ((atg a l).and h (atg d u))).get h
    exact ⟨_,l,_,u,va.symm.trans s,vd.symm.trans t,v⟩
  rintro ⟨a,l,d,u,rfl,rfl,v⟩
  obtain ⟨x,y,⟨⟨_,F,o,t⟩,eq⟩,va,vd⟩ := ((valid.and h same).and h
    ((atg a l).and h (atg d u))).get h
  apply eq.mp
  unfold W at va vd
  rw [← va,← vd,fwd_eq k y bK o t l,fwd_eq k y bK o t u]
  exact t.have l u v

theorem input_closed (m : ModelsZF D) (k : OmegaOne D K) (ha : A ∈ K)
    {f : Z → Z} (hf : Fn D f) (cont : Continuous (D := D) (sequences D omegaZ) f) :
    Closed D (input D A f) := by
  have w := m.omega_mem
  have t := table_mem m
  have zero := m.empty
  have a := m.trans _ k.old ha
  have ob := graph_mem m (sequences_in m w) hf
  have ox : input D A f ∈ D := by
    apply Rel.sep m (sequences_in m w)
    unfold Codes Presents Boundary.Injects num
    repeat' first | apply hf.use | modelStep | uniform
  have seq : input D A f ⊆ sequences D omegaZ := sep_subset
  have s (x : Z) (q : x ∈ input D A f) : ∃ b ∈ A, Codes D (ev (graphOn (sequences D omegaZ) f) x) b := by
    rw [ev_graph (seq q)]
    exact (mem_sep.mp q).2
  obtain ⟨M,T,h,u⟩ := observe m k ha ox ob s
  refine ⟨M,T,h,fun p v st y b ap => mem_sep.mpr ⟨b,limiting m k ha ox ob s v (u _ v st) ?_⟩⟩
  intro i hi
  apply ((all v (P := fun x => x ∈ sequences D omegaZ) fun _ e => seq e).and v
    (cont p (Shr v seq) y b ap i hi)).mono
  rintro x ⟨j,l⟩
  rwa [ev_graph j]

end Game

end
end UniversalDet.Literature
