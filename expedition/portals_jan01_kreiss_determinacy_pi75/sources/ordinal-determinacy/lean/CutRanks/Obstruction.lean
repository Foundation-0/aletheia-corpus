import CutRanks.Canonical

namespace VerificationMaster.CutRanks
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Literature.Pullback Literature.Pullback.CutTree Classical
variable {W D K L M N N₀ T I J X Y U V F G A B i j k H P Q f g x y z a b q r R E S s t : Z}
set_option maxHeartbeats 1900000

def route (D L r X F i : Z) := ev r (pair i (canonical D L X F i))
def graphLaw (D L U r X F : Z) := push D L U (route D L r X F)
def measureAt (D L U r X : Z) :=
  ⋃₀ ((measures D L).sep fun M =>
    ∃ F ∈ D, Boundary.Injects X L F ∧ M = graphLaw D L U r X F)

theorem measure_fn (m : ModelsZF D) (l : L ∈ D) (u : U ∈ D) (b : r ∈ D) :
    Fn D (measureAt D L U r) := by
  have a := measures_internal m l
  unfold measureAt Boundary.Injects graphLaw push route canonical ordValue part Orders
  zf

theorem route_code (m : ModelsZF D) (l : OmegaOne D L)
    (b : r ∈ D) (x : X ∈ D) (f : F ∈ D) :
    Fn D (route D L r X F) := by
  have j := canonical_fn m l.old x f
  unfold route
  generalize canonical D L X F = q at j ⊢
  model

theorem route_valid (m : ModelsZF D) (l : OmegaOne D L) (u : IsMeasure D L U)
    (r' : Boundary.Injects (prod L L) L r) (x : X ∈ D) (o : X.IsOrdinal)
    (f : F ∈ D) (p : Boundary.Injects X L F) :
    AE U fun i => route D L r X F i ∈ L :=
  .of_all u fun _ t => r'.1 _ (pair_mem_prod.mpr ⟨t,(valid m l x o f p t).1⟩)

theorem measure_at (m : ModelsZF D) (ad : AD D) (l : OmegaOne D L)
    (b : r ∈ D) (r' : Boundary.Injects (prod L L) L r)
    (x : X ∈ D) (o : X.IsOrdinal) (f : F ∈ D) (p : Boundary.Injects X L F) :
    measureAt D L (clubFilter D L) r X = graphLaw D L (clubFilter D L) r X F ∧
    graphLaw D L (clubFilter D L) r X F ∈ measures D L := by
  have u := (solovay D m ad L l).1
  have t := measures_iff.mpr (push_measure m u l.old (route_code m l b x f)
    (route_valid m l u r' x o f p))
  refine ⟨?_,t⟩
  apply singleton_union t
  intro M _
  constructor
  · rintro ⟨G,g,q,rfl⟩
    ext A
    simp only [graphLaw,push,mem_sep]
    apply and_congr_right
    intro _
    apply AE.by_agreement u
    exact (fixed_value m ad l x g f q p).mono u fun _ _ e => by simp only [route,e]
  rintro rfl
  exact ⟨_,f,p,rfl⟩

theorem distinct (m : ModelsZF D) (ad : AD D) (l : OmegaOne D L)
    (b : r ∈ D) (r' : Boundary.Injects (prod L L) L r)
    (y : Y ∈ D) (o : Y.IsOrdinal) (x : X ∈ Y) (h : Emb D X L) (a : Emb D Y L) :
    measureAt D L (clubFilter D L) r X ≠ measureAt D L (clubFilter D L) r Y := by
  obtain ⟨F,f,p⟩ := h
  obtain ⟨G,g,q⟩ := a
  have c := m.trans _ y x
  have d := o.mem x
  have u := (solovay D m ad L l).1
  have old := l.old
  have j := route_code m l b c f
  let Test (v : Z) := ∃ i ∈ L, route D L r X F i = v
  have test : Pred D Test := by
    unfold Test
    generalize route D L r X F = z at j ⊢
    model
  have z : AE (graphLaw D L (clubFilter D L) r X F) Test :=
    (push_event m u old j (route_valid m l u r' c d f p) test).mpr
      (.of_all u fun i t => ⟨_,t,rfl⟩)
  rw [(measure_at m ad l b r' c d f p).1,(measure_at m ad l b r' y o g q).1]
  intro eq
  rw [eq] at z
  have hit := (push_event m u old (route_code m l b y g)
    (route_valid m l u r' y o g q) test).mp z
  obtain ⟨i,t,⟨s,w,z⟩,lt⟩ := (hit.and u (increasing m ad l y o f g p q x)).get u
  have a := r'.2 _ (pair_mem_prod.mpr ⟨w,(valid m l c d f p w).1⟩)
    _ (pair_mem_prod.mpr ⟨t,(valid m l y o g q t).1⟩) z
  obtain ⟨rfl,e⟩ := pair_inj.mp a
  rw [e] at lt
  exact mem_irrefl _ lt

theorem omega_in (m : ModelsZF D) (l : OmegaOne D L) : omegaZ ∈ L := by
  by_contra v
  have o : omegaZ.IsOrdinal := isOrdinal_toZFSet _
  have s := (o.notMem_iff_subset l.ord).mp v
  exact l.large (subset_count m (omega_small m (X := omegaZ) (fun _ h => h))
    l.old s (fun _ q => q))

theorem canonical_embedding (m : ModelsZF D) (ad : AD D) (l : OmegaOne D L)
    (k : K ∈ D) (o : K.IsOrdinal) (p : ∀ x ∈ K, Emb D x L) :
    Emb D K (measures D L) := by
  obtain ⟨r,b,r'⟩ := pairing m l.old l.ord (l.ord.subset_of_mem (omega_in m l))
  have u := (solovay D m ad L l).1
  apply emb_of_fn m k (measure_fn m l.old u.internal b)
  · intro X x
    obtain ⟨F,f,g⟩ := p X x
    obtain ⟨e,z⟩ := measure_at m ad l b r' (m.trans _ k x) (o.mem x) f g
    rwa [e]
  intro X x Y y e
  rcases (o.mem x).mem_trichotomous (o.mem y) with h|h|h
  · exact (distinct m ad l b r' (m.trans _ k y) (o.mem y) h (p X x) (p Y y) e).elim
  · exact h
  exact (distinct m ad l b r' (m.trans _ k x) (o.mem x) h (p Y y) (p X x) e.symm).elim

/-- At omega-two there is a strict obstruction even if the order
is total and the cut games hold. No general Suslin fact is used. -/
theorem omega_two (m : ModelsZF D) (ad : AD D) (l : OmegaOne D L)
    (k : K ∈ D) (t : Hart D L K) :
    Initial D K ∧ L ∈ K ∧ Emb D K (measures D L) ∧ ¬ Exclusion.SmallOrders D K := by
  have o := t.1
  have a : L ∈ K := by
    by_contra v
    exact t.2.1 (emb_of_fn m k (q := fun x => x) (by model)
      (fun _ y => (l.ord.notMem_iff_subset o).mp v y) fun _ _ _ _ z => z)
  have c : Initial D K := by
    refine ⟨o.mem_trans (omega_in m l) a,?_⟩
    rintro i w ⟨F,f,p,q⟩
    obtain ⟨G,g,r,s⟩ := t.2.2 i w
    exact t.2.1 (emb_of_fn m k (q := fun x => ev G (ev F x)) (by model)
      (fun _ z => r _ (p _ z)) fun _ u _ v d => q _ u _ v (s _ (p _ u) _ (p _ v) d))
  have e := canonical_embedding m ad l k o t.2.2
  refine ⟨c,a,e,?_⟩
  intro n
  obtain ⟨b,j,F,f,r,s⟩ := thin_index m k o c n a
  obtain ⟨G,g,p,q⟩ := e
  exact c.2 _ j (emb_of_fn m k (q := fun x => ev F (ev G x)) (by model)
    (fun _ z => r _ (p _ z)) fun _ u _ v d => q _ u _ v (s _ (p _ u) _ (p _ v) d))

theorem omega_two_lt (m : ModelsZF D) (ad : AD D) (dc : LocalDC D) (t : Theta D T)
    (l : OmegaOne D L) (k : K ∈ D) (h : Hart D L K) (g : Available D L) : K ∈ T := by
  obtain ⟨c,_,e,_⟩ := omega_two m ad l k h
  apply image_lt m t h.1
  intro _
  exact (real_index m dc l.old ⟨_,omega_in m l⟩ g).comp m (cantor_mem m)
    (Reduction.image_emb m k (measures_internal m l.old) ⟨_,c.1⟩ e)

end
end VerificationMaster.CutRanks
