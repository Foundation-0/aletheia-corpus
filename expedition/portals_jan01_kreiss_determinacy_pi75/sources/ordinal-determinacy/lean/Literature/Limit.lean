import Literature.Boundedness
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000
open Boundary.ChoiceGame Stronger.Cone Companion Classical
variable {M N T W : Z} {p : ℕ → Z}
namespace Game

theorem Shr (h : Shrink D X p) (i : X ⊆ Y) : Shrink D Y p :=
  ⟨h.code,h.live,fun n _ a => i (h.sub n a),h.step⟩

theorem all {P : Z → Prop} (h : Shrink D X p) (e : ∀ x ∈ X, P x) : Later p P :=
  ⟨0,fun _ a => e _ (h.sub 0 a)⟩

theorem finite {P : ℕ → Z → Prop} (h : Shrink D X p) (n : ℕ)
    (e : ∀ i < n, Later p (P i)) : Later p (fun x => ∀ i < n, P i x) := by
  induction n with
  | zero => exact all h fun _ _ _ i => by omega
  | succ n ih =>
    apply ((ih fun i a => e i (by omega)).and h (e n (by omega))).mono
    intro x k i hi
    by_cases t : i = n
    · exact t.symm ▸ k.2
    · exact k.1 i (by omega)

theorem settle (m : ModelsZF D) (h : Shrink D X p)
    (hi : I ∈ D) (ht : T ∈ D) (hf : F ∈ D)
    (a : ∀ i ∈ I, ∃ t ∈ T, Later p (fun x => ev (ev F i) x = t)) :
    ∃ f ∈ D, IsFunc I T f ∧ ∀ i ∈ I, Later p (fun x => ev (ev F i) x = ev f i) := by
  obtain ⟨g,hg,eg⟩ := h.code
  let f := (prod I T).sep fun r =>
    ∃ i ∈ I, ∃ t ∈ T, r = pair i t ∧ ∃ n ∈ omegaZ, ∀ x ∈ g n, ev (ev F i) x = t
  have w := m.omega_mem
  have of' : f ∈ D := Rel.sep m (m.product hi ht) (by model)
  have eq {i t : Z} : pair i t ∈ f ↔ i ∈ I ∧ t ∈ T ∧ Later p fun x => ev (ev F i) x = t := by
    constructor
    · intro e
      obtain ⟨_,i',r,t',l,b,j,hj,c⟩ := mem_sep.mp e
      obtain ⟨rfl,rfl⟩ := pair_inj.mp b
      obtain ⟨n,rfl⟩ := omegaZ_cases hj
      rw [eg] at c
      exact ⟨r,l,n,c⟩
    · rintro ⟨r,l,n,c⟩
      exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨r,l⟩,_,r,_,l,rfl,_,natZ_in_omega _,by rwa [eg n]⟩
  have un : UniqueValues f := by
    intro i j k x y
    obtain ⟨_,_,u,v⟩ := (((eq.mp x).2.2.and h (eq.mp y).2.2)).get h
    exact u.symm.trans v
  have tot (i : Z) (e : i ∈ I) : ∃ t ∈ T, pair i t ∈ f := by
    obtain ⟨t,r,u⟩ := a _ e
    exact ⟨_,r,eq.mpr ⟨e,r,u⟩⟩
  refine ⟨_,of',isFunc_iff.mpr ⟨sep_subset,un,tot⟩,fun i e => ?_⟩
  obtain ⟨_,_,u⟩ := tot i e
  rw [ev_eq un u]
  exact (eq.mp u).2.2

def Approaches (p : ℕ → Z) (y : Z) := ∀ i ∈ omegaZ, Later p fun x => ev x i = ev y i

def Closed (D X : Z) :=
  ∃ M T, Watches D X M T ∧ ∀ p, Shrink D X p → Stabilized p M →
    ∀ y ∈ sequences D omegaZ, Approaches p y → y ∈ X

def Complete (D X : Z) :=
  ∃ M T, Watches D X M T ∧ ∀ p, Shrink D X p → Stabilized p M → ∃ y ∈ X, Approaches p y

theorem play_mem (h : x ∈ D) (f : IsFunc omegaZ omegaZ x) : x ∈ sequences D omegaZ :=
  mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr f.1,h⟩,f⟩

theorem play_old (h : x ∈ sequences D omegaZ) : x ∈ D := (mem_inter.mp (mem_sep.mp h).1).2
theorem play_fn (h : x ∈ sequences D omegaZ) : IsFunc omegaZ omegaZ x := (mem_sep.mp h).2

theorem complete (m : ModelsZF D) : Complete D (sequences D omegaZ) := by
  let X := sequences D omegaZ
  let f := fun i => graphOn X fun x => ev x i
  have w := m.omega_mem
  have hx : X ∈ D := sequences_in m w
  have q : Fn D f := by unfold f; model
  have a : small D omegaZ := omega_small m fun _ e => e
  refine ⟨_,_,⟨small.map m a q,a,?_⟩,?_⟩
  · intro t r x e
    obtain ⟨i,h,rfl⟩ := im_iff.mp r
    rw [show ev (f i) x = ev x i from ev_graph e]
    exact value (play_fn e) h
  intro p h st
  have l (i : Z) (b : i ∈ omegaZ) : ∃ t ∈ omegaZ, Later p fun x =>
      ev (ev (graphOn omegaZ f) i) x = t := by
    rw [ev_graph b]
    obtain ⟨t,r⟩ := st _ (im_iff.mpr ⟨_,b,rfl⟩)
    obtain ⟨x,e,j⟩ := r.get h
    rw [show ev (f i) x = ev x i from ev_graph e] at j
    exact ⟨_,j ▸ value (play_fn e) b,r⟩
  obtain ⟨y,hy,v,r⟩ := settle m h w w (graph_mem m w q) l
  refine ⟨_,play_mem hy v,fun i b => ?_⟩
  have t := r _ b
  rw [ev_graph b] at t
  exact ((all h (P := fun x => x ∈ X) fun _ a => a).and h t).mono
    fun x c => (show ev (f i) x = ev x i from ev_graph c.1).symm.trans c.2

theorem restrict (m : ModelsZF D) (c : Complete D X) (e : Closed D Y)
    (sub : A ⊆ X) (sub' : A ⊆ Y) (both : ∀ x ∈ X, x ∈ Y → x ∈ A) (seq : X ⊆ sequences D omegaZ) :
    Complete D A := by
  obtain ⟨M,T,⟨hm,ht,q⟩,f⟩ := c
  obtain ⟨N,W,⟨hn,hw,u⟩,g⟩ := e
  refine ⟨_,_,⟨small.union m hm hn,small.union m ht hw,?_⟩,?_⟩
  · intro z h x a
    exact mem_union.mpr ((mem_union.mp h).imp (fun r => q _ r _ (sub a)) (fun r => u _ r _ (sub' a)))
  intro p h st
  obtain ⟨y,b,r⟩ := f p (Shr h sub) fun _ a => st _ (mem_union.mpr (.inl a))
  exact ⟨_,both _ b (g p (Shr h sub') (fun _ a => st _ (mem_union.mpr (.inr a))) _ (seq b) r),r⟩

def Continuous (X : Z) (f : Z → Z) := ∀ p, Shrink D X p →
  ∀ y ∈ X, Approaches p y → ∀ i ∈ omegaZ, Later p fun x => (i ∈ f x ↔ i ∈ f y)

theorem bound (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) (hx : X ∈ D) (c : Complete D X)
    {f : Z → Z} (hf : Fn D f) (cont : Continuous (D := D) X f)
    (ok : ∀ x ∈ X, ∃ b ∈ K, Codes D (f x) b) :
    ∃ a ∈ K, ∀ x ∈ X, ∀ b ∈ K, Codes D (f x) b → b ∈ a := by
  obtain ⟨M,T,w,g⟩ := c
  have step : ∀ x ∈ X, ∃ b ∈ K, Codes D (ev (graphOn X f) x) b := by
    intro x e
    rw [ev_graph e]
    exact ok _ e
  obtain ⟨a,r,t⟩ := RankBound.bound m ad k hx (graph_mem m hx hf) step w (by
    intro p h st
    obtain ⟨y,b,s⟩ := g p h st
    refine ⟨_,b,fun i hi => ?_⟩
    apply ((all h (P := fun x => x ∈ X) fun _ a => a).and h (cont p h y b s i hi)).mono
    rintro x ⟨j,l⟩
    rwa [ev_graph j,ev_graph b])
  refine ⟨_,r,fun x e => ?_⟩
  have v := t x e
  rwa [ev_graph e] at v

end Game

end
end UniversalDet.Literature
