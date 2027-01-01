import Literature.Drop

/-! Boundedness for codes on closed projections, expressed by
countably many observations of an input. -/
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
open Stronger.Category
variable {M T W B₀ : Z}
namespace RankBound

def Spot (D K z j a : Z) := ∃ b ∈ K, ∃ F ∈ D, Presents D z b F ∧ a ∈ b ∧ ev F a = j

theorem coordinates (k : OmegaOne D K) (hb : b ∈ K) (q : Presents D z b F)
    (e : Spot D K z j a) : a ∈ b ∧ ev F a = j := by
  obtain ⟨c,t,G,_,r,u,rfl⟩ := e
  obtain ⟨w,h,v⟩ := r.hit q u
  have l := r.same q (k.ord.mem t) (k.ord.mem hb) u h v
  exact ⟨l.symm ▸ h,by rw [l] at v ⊢; exact v.symm⟩

def table (D K X B : Z) := (prod (prod X omegaZ) K).sep fun p =>
  ∃ x ∈ X, ∃ i ∈ omegaZ, ∃ a ∈ K, p = pair (pair x i) a ∧ Spot D K (ev B x) i a

theorem table_in (m : ModelsZF D) (k : OmegaOne D K) (hx : X ∈ D) (hb : B ∈ D) :
    table D K X B ∈ D := by
  have e := m.empty
  have w := m.omega_mem
  have hk := k.old
  have tab := table_mem m
  apply Rel.sep m (m.product (m.product hx w) hk)
  unfold Spot Presents Boundary.Injects num
  uniform

theorem lookup : Mark (table D K X B) x i a ↔
    x ∈ X ∧ i ∈ omegaZ ∧ a ∈ K ∧ Spot D K (ev B x) i a := by
  constructor
  · rintro h
    obtain ⟨_,p,r,j,s,b,t,l,e⟩ := mem_sep.mp h
    obtain ⟨q,rfl⟩ := pair_inj.mp l
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q
    exact ⟨r,s,t,e⟩
  · rintro ⟨r,s,t,e⟩
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨r,s⟩,t⟩,_,r,_,s,_,t,rfl,e⟩

theorem link (k : OmegaOne D K)
    (e : Spot D K z i a) (r : Spot D K z j b) (t : a ∈ b) :
    i ≠ j ∧ num D i j ∈ z := by
  obtain ⟨l,s,F,_,f,h,rfl⟩ := r
  obtain ⟨c,rfl⟩ := coordinates k s f e
  exact ⟨fun q => mem_irrefl _ ((f.1.2 _ c _ h q) ▸ t),f.have c h (.inl t)⟩

theorem no_drop
    (code : ∃ b ∈ K, Codes D z b) (q : ℕ → Z) (hq : ∀ n, q n ∈ omegaZ)
    (e : ∀ n, q (n+1) ≠ q n ∧ num D (q (n+1)) (q n) ∈ z) : False := by
  obtain ⟨b,_,_,F,_,f⟩ := code
  have move (n : ℕ) : ∃ a ∈ b, ∃ c ∈ b, ev F a = q (n+1) ∧ ev F c = q n ∧ a ∈ c := by
    obtain ⟨a,r,c,t,l,u,w⟩ := (f.2 _ (hq (n+1)) _ (hq n)).mp (e n).2
    refine ⟨_,r,_,t,l,u,w.resolve_right ?_⟩
    intro h
    exact (e n).1 (l.symm.trans ((congrArg (ev F) h).trans u))
  obtain ⟨_,_,c,t,_,u,_⟩ := move 0
  obtain ⟨y,⟨a,n,s⟩,g⟩ := ZFSet.mem_wf.has_min {y | y ∈ b ∧ ∃ n, ev F y = q n}
    ⟨c,t,0,u⟩
  obtain ⟨x,l,z',j,h,r,v⟩ := move n
  have eq := f.1.2 _ j _ a (r.trans s.symm)
  exact g x ⟨l,n+1,h⟩ (eq ▸ v)

theorem bound (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) (hx : X ∈ D) (hb : B ∈ D)
    (ok : ∀ x ∈ X, ∃ b ∈ K, Codes D (ev B x) b) (w : Watches D X M T)
    (complete : ∀ p : ℕ → Z, Shrink D X p → Stabilized p M →
       ∃ y ∈ X, ∀ i ∈ omegaZ, Later p fun x => (i ∈ ev B x ↔ i ∈ ev B y)) :
    ∃ a ∈ K, ∀ x ∈ X, ∀ b ∈ K, Codes D (ev B x) b → b ∈ a := by
  let A := (prod X K).sep fun v =>
    ∃ x ∈ X, ∃ a ∈ K, v = pair x a ∧ readOrd D K (ev B x) = a
  have hk := k.old
  have fn := read_fn m hk
  have ha : A ∈ D := by
    apply Rel.sep m (m.product hx hk)
    repeat' first | apply fn.use | modelStep
  by_contra no
  have big : Tall X K A := by
    intro i h
    by_contra bad
    apply no
    refine ⟨_,k.next m h,fun x l b t c => ?_⟩
    have r : pair x b ∈ A := mem_sep.mpr ⟨pair_mem_prod.mpr ⟨l,t⟩,_,l,_,t,rfl,read_eq m k t c⟩
    exact mem_insert_iff.mpr (((k.ord.mem t).mem_trichotomous (k.ord.mem h)).elim
      (fun b => .inr b) fun d => .inl (d.resolve_right (fun z => bad ⟨_,l,_,t,r,z⟩)))
  let W := table D K X B
  have start (x : Z) (s : x ∈ X) (a : Z) (t : a ∈ K) (c : pair x a ∈ below X K A) :
      ∃ i ∈ omegaZ, Mark W x i a := by
    obtain ⟨_,_,b,_,r,l⟩ := below_iff.mp c
    obtain ⟨_,_,_,_,_,e,u⟩ := mem_sep.mp r
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨o,j,code⟩ := ok x s
    rw [read_eq m k j code] at u
    obtain rfl := u
    obtain ⟨_,F,hf,f⟩ := code
    exact ⟨_,f.1.1 _ l,lookup.mpr ⟨s,f.1.1 _ l,t,_,j,_,hf,f,l,rfl⟩⟩
  have low (x : Z) (s : x ∈ X) (i : Z) (_ : i ∈ omegaZ) (b : Z) (t : b ∈ K)
      (r : Mark W x i b) (a : Z) (l : a ∈ b) : ∃ j ∈ omegaZ, Mark W x j a := by
    obtain ⟨_,_,_,o,c,F,hf,q,z,_⟩ := lookup.mp r
    have u := (k.ord.mem c).mem_trans l z
    exact ⟨_,q.1.1 _ u,lookup.mpr ⟨s,q.1.1 _ u,k.ord.mem_trans l t,_,c,_,hf,q,u,rfl⟩⟩
  obtain ⟨_,_,h,sees⟩ := arrange m hx (table_in m k hx hb) w low
  obtain ⟨p,q,r,l,t,e⟩ := decreasing m ad k h ha big start sees
  obtain ⟨y,g,u⟩ := complete p r l
  apply no_drop (ok y g) q t
  intro n
  obtain ⟨_,_,⟨_,_,_,_,b,d,v⟩,o⟩ :=
    ((e n).and r (u _ (num_mem m (t (n+1)) (t n)))).get r
  have bnd := link k (lookup.mp d).2.2.2 (lookup.mp v).2.2.2 b
  exact ⟨bnd.1,o.mp bnd.2⟩

end RankBound

end
end UniversalDet.Literature
