import CutRanks.Criterion
import Coding.Selection

namespace VerificationMaster.CutRanks
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Literature.Pullback Literature.Pullback.CutTree Classical
variable {W D K L M N N₀ T I J X Y U V F G A B i j k H P Q f g x y z a b q r R E S s t : Z}
set_option maxHeartbeats 1900000

/-- Fixed parameters of the bounded test. The first six entries are
the smaller ordinal, reals, algebra, naturals, real plays and traces.
The remaining entries are a proposed ordinal and four set witnesses. -/
def checkAt (D i : Z) (p : (Fin 11 → Z) → Prop) (J : Z) :=
  ∃ R ∈ D, ∃ E ∈ D, ∃ A ∈ D, ∃ H ∈ D,
    p ![i,Cantor D,powers D i,omegaZ,sequences D (Cantor D),traces D i,J,R,E,A,H]

/-- A local reflection principle for ordinal witnesses to absolute
existential tests. It mentions neither measures nor comparison. -/
def Reflect (D K : Z) :=
  ∀ i ∈ K, i.Nonempty → ∀ p : (Fin 11 → Z) → Prop,
    Expressible (fun _ v => p v) →
    (∃ J ∈ D, J.IsOrdinal ∧ checkAt D i p J) →
    ∃ J ∈ K, checkAt D i p J

def certificate (i C X O S T J R E A H : Z) :=
  Listing.OrdinalTest J ∧ game S i C X O R E ∧
  (∀ s ∈ C, ∃ U ∈ A, (∀ B ∈ U, B ∈ X) ∧ ∀ B ∈ X, (B ∈ U ↔ answer i C R E s B)) ∧
  (∀ U ∈ A, (∀ B ∈ U, B ∈ X) → Decides i X U → Meets i T U → ∃ j ∈ J, pair U j ∈ H) ∧
  ∀ U ∈ A, ∀ V ∈ A, ∀ j ∈ J, pair U j ∈ H → pair V j ∈ H → U = V

def testAt (v : Fin 11 → Z) :=
  certificate (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)

theorem absolute_test : Expressible (fun _ v => testAt v) := by
  unfold testAt certificate
  apply Expressible.conj
  · unfold Listing.OrdinalTest
    firstOrder
  apply Expressible.conj
  · unfold game
    apply Expressible.conj
    · firstOrder
    apply Expressible.conj
    · unfold moves CutTree.side CutTree.other
      firstOrder
    unfold wins Search.Code.Succ
    firstOrder
  apply Expressible.conj
  · unfold answer CutTree.other
    firstOrder
  apply Expressible.conj
  · unfold Decides Opposite Meets Hits
    firstOrder
  firstOrder

theorem check_graph (m : ModelsZF D) (a : i ∈ D)
    (g : Available D i) (h : H ∈ D) (r : TA.Index (measures D i) J H) :
    checkAt D i testAt J := by
  obtain ⟨R,b,E,e,y,z,w⟩ := g
  have c := cantor_mem m
  have t := m.power _ a
  refine ⟨R,b,E,e,_,m.power _ t,H,h,?_⟩
  change certificate i (Cantor D) (powers D i) omegaZ
    (sequences D (Cantor D)) (traces D i) J R E (powers D (powers D i)) H
  refine ⟨Listing.ordinal_iff.mpr r.ord,⟨y,z,?_⟩,?_,?_,fun _ _ _ _ _ _ u v => r.inj u v⟩
  · exact fun _ l _ p => w _ l _ (mem_powers.mp (mem_sep.mp p).1).1
  · intro s u
    have v := m.trans _ c u
    have j : CutTree.picked D i i R E s ∈ D :=
      Rel.sep m t (by unfold answer CutTree.other; model)
    refine ⟨_,mem_powers.mpr ⟨j,sep_subset⟩,fun _ h => (mem_sep.mp h).1,?_⟩
    exact fun _ h => mem_sep.trans (and_iff_right h)
  intro U t x y z
  have p := (Pullback.measure_table m a (mem_powers.mp t).1).mpr ⟨x,y,z⟩
  exact ⟨_,value r.fn p,entry r.fn p⟩

theorem check_exists (m : ModelsZF D) (dc : DC D) (a : i ∈ D)
    (o : i.IsOrdinal) (g : Available D i) (d : Trichotomy D i) :
    ∃ J ∈ D, J.IsOrdinal ∧ checkAt D i testAt J := by
  obtain ⟨J,l,H,h,r,_,_⟩ := Exclusion.index m dc a o d
  exact ⟨J,l,r.ord,check_graph m a g h r⟩

/-- An externally checked certificate covers every actual internal measure.
Its table of candidates need not be a full powerset. -/
theorem sound (m : ModelsZF D) (dc : LocalDC D)
    (a : i ∈ D) (l : J ∈ D) (q : checkAt D i testAt J) :
    Emb D (measures D i) J := by
  obtain ⟨R,b,E,e,A,_,H,h,t⟩ := q
  change certificate i (Cantor D) (powers D i) omegaZ
    (sequences D (Cantor D)) (traces D i) J R E A H at t
  obtain ⟨o,⟨y,z,w⟩,p,n,r⟩ := t
  have g : game D i (Cantor D) (powers D i) omegaZ R E :=
    ⟨y,z,fun _ l _ t f => w _ l _
      (mem_sep.mpr ⟨mem_powers.mpr ⟨t,f.1⟩,f⟩) f⟩
  let label := fun U => firstIn (J.sep fun j => pair U j ∈ H)
  have q (U) (u : U ∈ measures D i) :
      U ∈ A ∧ label U ∈ J ∧ pair U (label U) ∈ H := by
    have v := measures_iff.mp u
    obtain ⟨s,x,d⟩ := prediction m dc v b e g
    obtain ⟨Q,q,f,law⟩ := p _ x
    have eq : Q = U := by
      rw [← d]
      ext B
      rw [CutTree.picked,mem_sep]
      exact ⟨fun t => ⟨f _ t,(law _ (f _ t)).mp t⟩,fun t => (law _ t.1).mpr t.2⟩
    subst Q
    obtain ⟨_,c,j⟩ := (Pullback.measure_table m a v.internal).mp u
    obtain ⟨i,y,w⟩ := n U q f c j
    exact ⟨q,mem_sep.mp (Coding.minimum (A := J.sep fun j => pair U j ∈ H)
      (Listing.ordinal_iff.mp o) sep_subset ⟨_,mem_sep.mpr ⟨y,w⟩⟩)⟩
  apply emb_of_fn m (measures_internal m a) (q := label) (by unfold label firstIn; model)
    (fun _ u => (q _ u).2.1)
  intro U u V v d
  have t := (q _ u).2.2
  rw [d] at t
  exact r _ (q _ u).1 _ (q _ v).1 _ (q _ v).2.1 t (q _ v).2.2

def Certified (D K : Z) := ∀ i ∈ K, i.Nonempty → ∃ J ∈ K, checkAt D i testAt J

theorem certified_iff (m : ModelsZF D) (dc : DC D) (k : K ∈ D) (o : K.IsOrdinal)
    (c : Initial D K) (d : Trichotomy D K) (g : Games D K) :
    Certified D K ↔ Exclusion.SmallOrders D K := by
  constructor
  · intro cert
    apply small_of_thin m dc k o d
    rintro i l ⟨F,f,p,q⟩
    obtain ⟨J,b,t⟩ := cert i l (measures_iff.mp (p _ c.1)).domain
    obtain ⟨G,v,r,s⟩ := sound m (fun _ u _ => dc _ u) (m.trans _ k l) (m.trans _ k b) t
    exact c.2 _ b (emb_of_fn m k (q := fun x => ev G (ev F x)) (by model)
      (fun _ w => r _ (p _ w)) fun _ u _ v d => q _ u _ v (s _ (p _ u) _ (p _ v) d))
  intro b i l n
  obtain ⟨J,t,H,h,p,q⟩ := thin_index m k o c b l
  have a := m.trans _ k l
  have old := graph_mem m (measures_internal m a) (q := ev H) (by model)
  refine ⟨_,t,check_graph m a (g i l n) old ⟨o.mem t,graph_fn p,?_⟩⟩
  intro P Q j x y
  obtain ⟨u,v⟩ := pair_graphOn.mp x
  obtain ⟨s,w⟩ := pair_graphOn.mp y
  exact q _ u _ s (v.symm.trans w)

theorem reflected (m : ModelsZF D) (dc : DC D) (k : K ∈ D) (o : K.IsOrdinal)
    (c : Initial D K) (d : Trichotomy D K) (g : Games D K) (h : Reflect D K) :
    Exclusion.SmallOrders D K := by
  apply (certified_iff m dc k o c d g).mp
  intro i l ne
  exact h i l ne testAt absolute_test
    (check_exists m dc (m.trans _ k l) (o.mem l) (g i l ne) (trichotomy_below m k o d l))

theorem reflected_lr (w : ModelsZFC W) (lr : IsLR W D) (t : Theta D T)
    (k : K ∈ T) (c : Initial D K) (d : Trichotomy D K) (g : Games D K)
    (h : Reflect D K) : Exclusion.SmallOrders D K :=
  reflected lr.1.1 (ComparisonStep.dependent w lr (Support.covers lr))
    (lr.1.1.trans _ t.1 k) (t.2.1.mem k) c d g h

end
end VerificationMaster.CutRanks
