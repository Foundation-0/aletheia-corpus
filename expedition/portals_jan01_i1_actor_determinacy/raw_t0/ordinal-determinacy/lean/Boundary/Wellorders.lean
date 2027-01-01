import Boundary.NaturalPair

/-! An oracle codes the reflexive graph of a wellorder on a subset
of ω. Diagonal bits give the domain. No quotient or selection of
enumerations of countably many ordinals is needed. -/
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

variable {K a b : Z}

def Presents (D z a F : Z) :=
  Injects a omegaZ F ∧ ∀ i ∈ omegaZ, ∀ j ∈ omegaZ,
    num D i j ∈ z ↔ ∃ x ∈ a, ∃ y ∈ a, ev F x = i ∧ ev F y = j ∧ (x ∈ y ∨ x = y)

def Codes (D z a : Z) := a.IsOrdinal ∧ ∃ F ∈ D, Presents D z a F

theorem Presents.have (p : Presents D z a F) (h : x ∈ a) (k : y ∈ a) (e : x ∈ y ∨ x = y) :
    num D (ev F x) (ev F y) ∈ z :=
  (p.2 _ (p.1.1 _ h) _ (p.1.1 _ k)).mpr ⟨_,h,_,k,rfl,rfl,e⟩

theorem Presents.hit (p : Presents D z a F) (q : Presents D z b G) (h : x ∈ a) :
    ∃ y ∈ b, ev F x = ev G y := by
  obtain ⟨y,k,_,_,e,_⟩ := (q.2 _ (p.1.1 _ h) _ (p.1.1 _ h)).mp (p.have h h (.inr rfl))
  exact ⟨_,k,e.symm⟩

theorem Presents.less (p : Presents D z a F) (q : Presents D z b G)
    {u v : Z} (h : x ∈ a) (k : y ∈ a) (r : u ∈ b) (s : v ∈ b)
    (ex : ev F x = ev G u) (ey : ev F y = ev G v) (l : x ∈ y) : u ∈ v := by
  obtain ⟨i,hi,j,hj,e,t,w⟩ := (q.2 _ (p.1.1 _ h) _ (p.1.1 _ k)).mp (p.have h k (.inl l))
  obtain rfl := q.1.2 _ hi _ r (e.trans ex)
  obtain rfl := q.1.2 _ hj _ s (t.trans ey)
  exact w.resolve_right fun g => mem_irrefl _ ((p.1.2 _ h _ k
    (e.symm.trans ((congrArg (ev G) g).trans t))) ▸ l)

theorem Presents.same (p : Presents D z a F) (q : Presents D z b G)
    (o : a.IsOrdinal) (l : b.IsOrdinal) (h : x ∈ a) (k : y ∈ b)
    (e : ev F x = ev G y) : x = y := by
  induction x using ZFSet.mem_wf.induction generalizing y with
  | h x ih =>
    ext i
    constructor
    · intro t
      have r := o.mem_trans t h
      obtain ⟨j,s,u⟩ := p.hit q r
      rw [ih _ t r s u]
      exact p.less q r h s k u e t
    · intro t
      have r := l.mem_trans t k
      obtain ⟨j,s,u⟩ := q.hit p r
      have b := q.less p r k s h u e.symm t
      rwa [← ih _ b s r u.symm]

theorem Codes.unique (p : Codes D z a) (q : Codes D z b) : a = b := by
  obtain ⟨o,_,_,h⟩ := p
  obtain ⟨l,_,_,k⟩ := q
  ext x
  constructor
  · intro t
    obtain ⟨y,r,v⟩ := h.hit k t
    exact (h.same k o l t r v).symm ▸ r
  · intro t
    obtain ⟨y,r,v⟩ := k.hit h t
    exact (k.same h l o t r v).symm ▸ r

theorem count_emb (m : ModelsZF D) (a : A ∈ CountableIn D X) : Emb D A omegaZ := by
  obtain ⟨F,hf,u,c⟩ := lists_of_count a m
  have hx := (countable_parts a).1
  have w := m.omega_mem
  let f := fun x => firstIn (omegaZ.sep fun i => pair i x ∈ F)
  have t (x : Z) (h : x ∈ A) : f x ∈ omegaZ ∧ pair (f x) x ∈ F := by
    let B := omegaZ.sep fun i => pair i x ∈ F
    have old : B ∈ D := by
      have b := m.trans _ hx h
      apply Rel.sep m w
      model
    obtain ⟨i,b,e⟩ := c _ h
    let s := pick m w (isOrdinal_toZFSet _) (A := omegaZ) (fun _ k => k)
    obtain ⟨y,k,l,_⟩ := s.picks B old sep_subset ⟨i,mem_sep.mpr ⟨b,e⟩⟩
    have eq : y = f x := (pair_graphOn.mp l).2
    rw [← eq]
    exact mem_sep.mp k
  exact emb_of_fn m hx (q := f) (by unfold f firstIn; model) (fun _ h => (t _ h).1)
    fun _ h _ k e => u (e ▸ (t _ h).2) (t _ k).2

theorem has_code (m : ModelsZF D) (o : a.IsOrdinal) (h : a ∈ CountableIn D K) :
    ∃ z ∈ Cantor D, Codes D z a := by
  obtain ⟨F,hf,l⟩ := count_emb m h
  have ha := (countable_parts h).1
  let z := omegaZ.sep fun n =>
    ∃ x ∈ a, ∃ y ∈ a, num D (ev F x) (ev F y) = n ∧ (x ∈ y ∨ x = y)
  have t := table_mem m
  have hz : z ∈ D := by apply Rel.sep m m.omega_mem; unfold num; model
  refine ⟨_,mem_powers.mpr ⟨hz,sep_subset⟩,o,_,hf,l,?_⟩
  intro i b j c
  unfold z
  rw [mem_sep,and_iff_right (num_mem m b c)]
  constructor
  · rintro ⟨x,r,y,s,k,e⟩
    obtain ⟨u,v⟩ := (num_inj m (l.1 _ r) (l.1 _ s) b c).mp k
    exact ⟨_,r,_,s,u,v,e⟩
  · rintro ⟨x,r,y,s,rfl,rfl,e⟩
    exact ⟨_,r,_,s,rfl,e⟩

def readOrd (D K z : Z) := pickValue D (fun a => a ∈ K ∧ Codes D z a)

theorem read_fn (m : ModelsZF D) (hk : K ∈ D) : Fn D (readOrd D K) := by
  have w := m.omega_mem
  have ht := table_mem m
  have z := m.empty
  apply Tm.pickValueOf (p := fun v a => a ∈ K ∧ Codes D (v ()) a) m
  · unfold Codes Presents Injects num
    uniform
  · exact fun _ _ _ _ _ _ t l => t.2.unique l.2

theorem zero_in (m : ModelsZF D) (k : OmegaOne D K) : (∅ : Z) ∈ K := by
  by_contra h
  have e : K = ∅ := ZFSet.ext fun _ => ⟨fun t => ((isOrdinal_empty.notMem_iff_subset k.ord).mp h) t,
    fun t => (notMem_empty _ t).elim⟩
  exact k.large (by rw [e]; exact empty_small m)

theorem read_maps (m : ModelsZF D) (k : OmegaOne D K) (z : Z) : readOrd D K z ∈ K := by
  unfold readOrd pickValue
  split
  · rename_i p
    exact p.choose_spec.2.1
  · exact zero_in m k

theorem read_eq (m : ModelsZF D) (k : OmegaOne D K) (h : a ∈ K) (c : Codes D z a) :
    readOrd D K z = a :=
  pickValue_eq (p := fun b => b ∈ K ∧ Codes D z b)
    (fun _ _ _ _ x y => x.2.unique y.2) (m.trans _ k.old h) ⟨h,c⟩

theorem omega_image (m : ModelsZF D) (k : OmegaOne D K) : ImageOf D (Cantor D) K := by
  apply image_fn m (cantor_mem m) (read_fn m k.old) (fun z _ => read_maps m k z)
  intro a h
  obtain ⟨_,b,t⟩ := has_code m (k.ord.mem h) (k.small _ h)
  exact ⟨_,b,read_eq m k h t⟩


end
end UniversalDet.Boundary

