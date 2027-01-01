import Expanded.Strict.Grid
import MLAssign

/-! A single ground-model automorphism for two arbitrary tree names.
Positive and negative forcing tables are computed before the generic
is specified. Undecided pairs cause no exchange of successors. -/
namespace UniversalDet.Expanded.Swap
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Boundary MitchellChoice Tri Reread Relabel
open Indexing
variable {M P R t K F d s g h L N A C D i j X Y z y : Z}

def bit : Form (Option Unit) := .mem none (some ())

/-- Exact forcing table, persistent under strengthening. -/
def ForcingTable (M P R t K z : Z) (φ : Form (Option Unit)) (L : Z) :=
  L ∈ M ∧ L ⊆ prod K P ∧ OpenRight R L ∧
  ∀ i ∈ K, ∀ q ∈ P,
    pair i q ∈ L ↔ forces M P R q φ (bindVar (check t i) (fun _ => z))

theorem forcing_table (b : Base M P R) (top : IsTop P R t)
    (hk : K ∈ M) (n : z ∈ M) (φ : Form (Option Unit)) :
    ∃ L, ForcingTable M P R t K z φ L ∧ ∀ g, Generic M P R g → ∀ i ∈ K,
      i ∈ read K g L ↔ Holds (extension M g) φ (bindVar i (fun _ => val g z)) := by
  let v := fun _ : Unit => z
  let w := bindVar t (bindVar P (bindVar R v))
  have ht := b.point top.1
  have hv : InModel M v := fun _ => n
  have k := b.order.conditions
  have hw : InModel M w := ((hv.cons b.order.order).cons k).cons ht
  let L := filterPairs (prod K P) (Mention φ M w)
  have code : Definable (Mention φ) := mention_code φ
  have hL : L ∈ M := internal b.model (b.model.product hk k) (@code) hw
  have sub : L ⊆ prod K P := by unfold L filterPairs; exact sep_subset
  have hit (i : Z) (hi : i ∈ K) (q : Z) (hq : q ∈ P) :
      pair i q ∈ L ↔ forces M P R q φ (bindVar (check t i) v) := by
    rw [show L = filterPairs (prod K P) (Mention φ M w) from rfl,
      pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨hi,hq⟩)]
    have a := b.model.trans _ hk hi
    constructor
    · rintro ⟨u,hu,h,f⟩
      rw [(check_iff b.model ht a hu).mp h] at f
      exact f
    intro f
    have c := check_mem b.model ht a
    exact ⟨_,c,(check_iff b.model ht a c).mpr rfl,f⟩
  refine ⟨L,⟨hL,sub,?_,hit⟩,?_⟩
  · intro x p q h r
    obtain ⟨hx,hp⟩ := pair_mem_prod.mp (sub h)
    exact (hit _ hx _ (b.left r)).mpr (b.monotone r ((hit _ hx _ hp).mp h))
  intro g gen i hi
  have r := b.truth gen φ _ (hv.cons (check_mem b.model ht (b.model.trans _ hk hi)))
  rw [val_bind,val_check (top.member gen)] at r
  rw [Tri.read,mem_sep,and_iff_right hi]
  refine Iff.trans ?_ r.symm
  exact exists_congr fun q => and_congr_right fun h => hit _ hi _ (gen.cond _ h)

def Tables (M K z L N : Z) :=
  ForcingTable M (nodes M K) (Tri.order M K) (pair ∅ ∅) K z bit L ∧
  ForcingTable M (nodes M K) (Tri.order M K) (pair ∅ ∅) K z (.neg bit) N ∧
  ∀ g, TreeGen M K g → ∀ i ∈ K,
    (i ∈ read K g L ↔ i ∈ val g z) ∧ (i ∈ read K g N ↔ i ∉ val g z)

/-- In M, select both decision tables for an unrestricted name, with
the truth lemma holding simultaneously for every generic. -/
theorem tables (m : ModelsZF M) (o : K.IsOrdinal) (hk : K ∈ M)
    (pos : ∅ ∈ K) (n : z ∈ M) : ∃ L N, Tables M K z L N := by
  have b : Base M (nodes M K) (Tri.order M K) := ⟨m,Tri.ground m hk o⟩
  obtain ⟨L,l,u⟩ := forcing_table b (top_node m o pos) hk n bit
  obtain ⟨N,r,v⟩ := forcing_table b (top_node m o pos) hk n (.neg bit)
  exact ⟨L,N,l,r,fun g t i a => ⟨u g t i a,v g t i a⟩⟩

/-- A node cannot occur on both sides of a decision table, whether
or not there is any generic through the node. -/
theorem Tables.disjoint (tbl : Tables M K z L N)
    (m : ModelsZF M) (o : K.IsOrdinal) (hk : K ∈ M) :
    ∀ i p, pair i p ∈ L → pair i p ∉ N := by
  intro i p a b
  obtain ⟨hi,hp⟩ := pair_mem_prod.mp (tbl.1.2.1 a)
  have c : Base M (nodes M K) (Tri.order M K) := ⟨m,Tri.ground m hk o⟩
  exact (tbl.2.1.2.2.2 _ hi _ hp).mp b p (c.point hp)
    (c.set_le.mpr (c.reflexive hp)) ((tbl.1.2.2.2 _ hi _ hp).mp a)

/-- Reading all predecessors amounts to testing the node itself. -/
theorem current {φ : Form (Option Unit)}
    (m : ModelsZF M) (o : K.IsOrdinal) (hk : K ∈ M)
    (l : ForcingTable M (nodes M K) (Tri.order M K) t K z φ L)
    (n : pair i X ∈ nodes M K) : seen M L j i X ↔ pair j (pair i X) ∈ L := by
  constructor
  · rintro ⟨k,_,Y,_,_,_,rfl,hp,u,v⟩
    have a := (pair_mem_prod.mp (l.2.1 hp)).2
    exact l.2.2.1 _ _ _ hp ((stepOrder o n a).mpr ⟨fun _ h => u _ h,v⟩)
  intro h
  obtain ⟨hi,hx,_⟩ := (node o).mp n
  exact ⟨_,m.trans _ hk hi,_,hx,_,m.trans _ (nodes_mem m hk) n,rfl,h,
    fun _ u => u,fun _ _ => Iff.rfl⟩

def disagree (M L N A C r i X Y : Z) :=
  (seen M L r i X ∧ seen M C r i Y) ∨ (seen M N r i X ∧ seen M A r i Y)

def argsCode (s D L N A C : Z) := key s D (pair L N) (pair A C)

def exchange : Tri.Rule := fun M t i X Y =>
  ∃ a ∈ M, ∃ b ∈ M, ∃ s ∈ M, ∃ D ∈ M, ∃ u ∈ M, ∃ v ∈ M, ∃ r ∈ M,
  ∃ L ∈ M, ∃ N ∈ M, ∃ A ∈ M, ∃ C ∈ M,
    t = pair a b ∧ a = pair s D ∧ b = pair u v ∧ u = pair L N ∧ v = pair A C ∧
    i ∉ s ∧ pair i r ∈ D ∧ disagree M L N A C r i X Y

set_option maxHeartbeats 1600000 in
theorem exchange_code : Coded exchange := by
  intro α t i x y
  unfold exchange disagree Tri.seen Tri.Agree
  firstOrder

theorem exchange_local : LocalRule exchange M t K := by
  intro i _ x _ x' _ y _ y' _ u v
  unfold exchange disagree
  simp only [seen_iff u,seen_iff v]

theorem exchange_iff (m : ModelsZF M) (hs : s ∈ M) (hd : D ∈ M)
    (hl : L ∈ M) (hn : N ∈ M) (ha : A ∈ M) (hc : C ∈ M) :
    exchange M (argsCode s D L N A C) i X Y ↔
      i ∉ s ∧ ∃ r ∈ M, pair i r ∈ D ∧ disagree M L N A C r i X Y := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,r,b,_,_,_,_,_,_,_,_,k,u,v,l,w,n,p,a⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp k
    obtain ⟨rfl,rfl⟩ := pair_inj.mp u
    obtain ⟨rfl,rfl⟩ := pair_inj.mp v
    obtain ⟨rfl,rfl⟩ := pair_inj.mp l
    obtain ⟨rfl,rfl⟩ := pair_inj.mp w
    exact ⟨n,r,b,p,a⟩
  rintro ⟨n,r,b,p,a⟩
  exact ⟨_,m.ordered hs hd,_,m.ordered (m.ordered hl hn) (m.ordered ha hc),s,hs,D,hd,
    _,m.ordered hl hn,_,m.ordered ha hc,r,b,L,hl,N,hn,A,ha,C,hc,rfl,rfl,rfl,rfl,rfl,n,p,a⟩

def mapTree (M K s D L N A C : Z) :=
  action exchange M K (argsCode s D L N A C)

/-- On corresponding prefixes, exchange successors exactly where the
two current decisions disagree and the stem length has been reached. -/
theorem decision (m : ModelsZF M) (o : K.IsOrdinal) (hk : K ∈ M)
    (hs : s ∈ M) (hd : D ∈ M) (fd : IsFunc K K D)
    (l : Tables M K z L N) (a : Tables M K y A C)
    (u : pair i X ∈ nodes M K) (v : pair i Y ∈ nodes M K) (p : pair i j ∈ D) :
    exchange M (argsCode s D L N A C) i X Y ↔
      i ∉ s ∧ ((pair j (pair i X) ∈ L ∧ pair j (pair i Y) ∈ C) ∨
        (pair j (pair i X) ∈ N ∧ pair j (pair i Y) ∈ A)) := by
  rw [exchange_iff m hs hd l.1.1 l.2.1.1 a.1.1 a.2.1.1,
    ← current m o hk l.1 u,← current m o hk a.2.1 v,
    ← current m o hk l.2.1 u,← current m o hk a.1 v]
  obtain ⟨hi,hj⟩ := pair_mem_prod.mp (fd.1 p)
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨r,_,hr,t⟩
    obtain rfl := (fd.2 _ hi).unique hr p
    exact t
  exact fun t => ⟨_,m.trans _ hk hj,p,t⟩

theorem interchanged (m : ModelsZF M) (hs : s ∈ M) (hd : D ∈ M)
    (hl : L ∈ M) (hn : N ∈ M) (ha : A ∈ M) (hc : C ∈ M) :
    exchange M (argsCode s D L N A C) i X Y ↔
    exchange M (argsCode s D A C L N) i Y X := by
  rw [exchange_iff m hs hd hl hn ha hc,exchange_iff m hs hd ha hc hl hn]
  apply and_congr_right
  intro _
  refine exists_congr fun r => and_congr_right fun _ => and_congr_right fun _ => ?_
  unfold disagree
  tauto

theorem backwards {p q : Z} (m : ModelsZF M) (hs : s ∈ M) (hd : D ∈ M)
    (hl : L ∈ M) (hn : N ∈ M) (ha : A ∈ M) (hc : C ∈ M)
    (rel : pair p q ∈ mapTree M K s D L N A C) :
    pair q p ∈ mapTree M K s D A C L N := by
  obtain ⟨a,i,k,x,hx,w,hw,rfl,rfl,r⟩ := pair_filterPairs.mp rel
  refine pair_filterPairs.mpr ⟨pair_mem_prod.mpr (pair_mem_prod.mp a).symm,
    _,k,_,hw,_,hx,rfl,rfl,fun j hj => ?_⟩
  rw [← interchanged m hs hd hl hn ha hc,r _ hj]
  tauto

def LengthPreserving (ρ : Z) :=
  ∀ i x j y, pair (pair i x) (pair j y) ∈ ρ → i = j

def TreeAuto (M K s X ρ : Z) :=
  ρ ∈ M ∧ Permutes (nodes M K) (Tri.order M K) {pair s X} ρ ∧ LengthPreserving ρ ∧
    ∀ i Y, i ⊆ s → pair i Y ∈ nodes M K → pair (pair i Y) (pair i Y) ∈ ρ

theorem auto (m : ModelsZF M) (o : K.IsOrdinal) (hk : K ∈ M)
    (stem : pair s X ∈ nodes M K) (hd : D ∈ M)
    (l : Tables M K z L N) (a : Tables M K y A C) :
    TreeAuto M K s X (mapTree M K s D L N A C) := by
  have hs := m.trans _ hk ((node o).mp stem).1
  have ht : argsCode s D L N A C ∈ M := m.ordered (m.ordered hs hd)
    (m.ordered (m.ordered l.1.1 l.2.1.1) (m.ordered a.1.1 a.2.1.1))
  have fixed (i Y) (u : i ⊆ s) (v : pair i Y ∈ nodes M K) :
      pair (pair i Y) (pair i Y) ∈ mapTree M K s D L N A C := by
    apply (stepAction o v v).mpr
    refine ⟨rfl,fun j hj => ?_⟩
    have early : ¬exchange M (argsCode s D L N A C) j Y Y := fun b =>
      ((exchange_iff m hs hd l.1.1 l.2.1.1 a.1.1 a.2.1.1).mp b).1 (u hj)
    exact ⟨fun q => ⟨fun _ => early,fun _ => q⟩,fun q => q.mpr early⟩
  refine ⟨action_mem m hk ht exchange_code,automatic m o hk ht exchange_code
    exchange_local ?_,?_,fixed⟩
  · intro p hp
    obtain rfl := mem_singleton.mp hp
    exact fixed _ _ (fun _ u => u) stem
  intro i x j w p
  obtain ⟨u,v⟩ := pair_mem_prod.mp (pair_filterPairs.mp p).1
  exact ((stepAction o u v).mp p).1

theorem Tables.settled (tbl : Tables M K z L N) (m : ModelsZF M)
    (o : K.IsOrdinal) (hk : K ∈ M) (gen : TreeGen M K g) (hj : j ∈ K) :
    ∃ b ∈ K, ∀ i ∈ K, b ⊆ i → ∀ I X, pair I X ∈ g → i ∈ I →
      (seen M L j i X ↔ j ∈ val g z) ∧ (seen M N j i X ↔ j ∉ val g z) := by
  obtain ⟨u,hu,pu⟩ := stable m o hk gen hj tbl.1.2.1
  obtain ⟨v,hv,pv⟩ := stable m o hk gen hj tbl.2.1.2.1
  obtain ⟨w,hw,p,q⟩ := combine o hu hv
  obtain ⟨pos,neg⟩ := tbl.2.2 g gen j hj
  exact ⟨w,hw,fun i hi k I X r t =>
    ⟨(pu i hi (fun _ h => k (p h)) I X r t).trans pos,
     (pv i hi (fun _ h => k (q h)) I X r t).trans neg⟩⟩

/-- The second name is evaluated on the image branch. The length
bound is chosen separately for each row. -/
def Law (K d z y g h : Z) :=
  ∀ i ∈ K, ∃ b ∈ K, ∀ j ∈ K, b ⊆ ev d (pair i j) →
    (ev d (pair i j) ∈ word K h ↔
      (ev d (pair i j) ∈ word K g ↔ (i ∈ val g z ↔ i ∈ val h y)))

theorem parity (p q : Prop) : ¬((p ∧ ¬q) ∨ (¬p ∧ q)) ↔ (p ↔ q) := by tauto

theorem law (m : ModelsZF M) (o : K.IsOrdinal) (hk : K ∈ M) (lim : cofinal K)
    (hs : s ∈ K) (hf : F ∈ M) (c : Coordinates K F d)
    (l : Tables M K z L N) (a : Tables M K y A C)
    (gen : TreeGen M K g) (hg : TreeGen M K h)
    (act : ∀ p ∈ g, ∃ q ∈ h, pair p q ∈ mapTree M K s (fstMap K F) L N A C) :
    Law K d z y g h := by
  have w := m.trans _ hk hs
  have hd := fstMap_mem m hk hf
  have fd := fstMap_fn c.1
  intro r hit
  obtain ⟨b,bk,bv⟩ := l.settled m o hk gen hit
  obtain ⟨u,uk,uv⟩ := a.settled m o hk hg hit
  obtain ⟨v,hv,b₁,u₁⟩ := combine o bk uk
  obtain ⟨e,he,v₁,s₁⟩ := combine o hv hs
  refine ⟨_,he,?_⟩
  intro j hj t
  let i := ev d (pair r j)
  have hi : i ∈ K := value c.2.2.1.1 (pair_mem_prod.mpr ⟨hit,hj⟩)
  have p := at_grid c.1 (c.first o hit hj).1
  obtain ⟨I,U,q,ij⟩ := long m o hk lim gen hi
  obtain ⟨_,hy,k⟩ := act _ q
  obtain ⟨J,V,rfl⟩ := parts (hg.cond _ hy)
  obtain ⟨rfl,rel⟩ := (stepAction o (gen.cond _ q) (hg.cond _ hy)).mp k
  obtain ⟨x,x'⟩ := bv i hi (fun _ h => t (v₁ (b₁ h))) _ _ q ij
  obtain ⟨y₁,y₂⟩ := uv i hi (fun _ h => t (v₁ (u₁ h))) _ _ hy ij
  have n : i ∉ s := fun e => mem_irrefl i (t (s₁ e))
  have eq : exchange M (argsCode s (fstMap K F) L N A C) i U V ↔
      disagree M L N A C r i U V := by
    rw [exchange_iff m w hd l.1.1 l.2.1.1 a.1.1 a.2.1.1,and_iff_right n]
    constructor
    · rintro ⟨r₁,_,h₁,t⟩
      obtain rfl := (fd.2 _ hi).unique h₁ p
      exact t
    exact fun d => ⟨_,m.trans _ hk hit,p,d⟩
  rw [read_word o gen q i ij,read_word o hg hy i ij,rel i ij,eq]
  unfold disagree
  rw [x,x',y₁,y₂,parity]

def Swaps (M K s X d z y ρ : Z) :=
  TreeAuto M K s X ρ ∧
    ∀ g, TreeGen M K g → pair s X ∈ g →
      let h := Iteration.push (nodes M K) ρ g
      TreeGen M K h ∧ pair s X ∈ h ∧ extension M h = extension M g ∧ Law K d z y g h

theorem swaps (m : ModelsZF M) (o : K.IsOrdinal) (hk : K ∈ M) (lim : cofinal K)
    (stem : pair s X ∈ nodes M K) (hf : F ∈ M) (c : Coordinates K F d)
    (l : Tables M K z L N) (a : Tables M K y A C) :
    Swaps M K s X d z y (mapTree M K s (fstMap K F) L N A C) := by
  have hs := ((node o).mp stem).1
  have w := m.trans _ hk hs
  have hd := fstMap_mem m hk hf
  let t := argsCode s (fstMap K F) L N A C
  have ht : t ∈ M := m.ordered (m.ordered w hd)
    (m.ordered (m.ordered l.1.1 l.2.1.1) (m.ordered a.1.1 a.2.1.1))
  have f := auto m o hk stem hd l a
  refine ⟨f,?_⟩
  intro g gen through
  obtain ⟨h,hg,eq,front,back⟩ := move_image m o hk ht exchange_code exchange_local gen
  have im : Iteration.push (nodes M K) (action exchange M K t) g = h := by
    ext p
    constructor
    · intro k
      obtain ⟨_,q,hq,r⟩ := mem_sep.mp k
      obtain ⟨p',hp',r'⟩ := front q hq
      exact (f.2.1.func.2 _ (gen.cond _ hq)).unique r' r ▸ hp'
    intro hp
    exact mem_sep.mpr ⟨hg.cond _ hp,back _ hp⟩
  have fixed : pair s X ∈ h := by
    rw [← im]
    exact mem_sep.mpr ⟨stem,_,through,f.2.2.2 _ _ (fun _ u => u) stem⟩
  dsimp only
  unfold mapTree
  rw [im]
  exact ⟨hg,fixed,eq,law m o hk lim hs hf c l a gen hg front⟩

/-- For any two names and any stem, a single length-preserving
automorphism inside M works for *all* tree generics through the stem. -/
theorem branchswap (m : ModelsZF M) (o : K.IsOrdinal) (hk : K ∈ M)
    (pos : ∅ ∈ K) (lim : cofinal K) (hf : F ∈ M) (c : Coordinates K F d)
    (hz : z ∈ M) (hy : y ∈ M) (stem : pair s X ∈ nodes M K) :
    ∃ ρ, Swaps M K s X d z y ρ := by
  obtain ⟨L,N,l⟩ := tables m o hk pos hz
  obtain ⟨A,C,a⟩ := tables m o hk pos hy
  exact ⟨_,swaps m o hk lim stem hf c l a⟩

variable {B W : Z} {κ : Ord}

/-- The genuine inverse grid may be fixed before passing from B to M.
Every such extension, pair of names, and stem is covered. -/
theorem ground_grid (m : ModelsZF B) (c : CardinalIn B κ) (big : Ordinal.omega0 ≤ κ) :
    ∃ F ∈ B, ∃ d ∈ B, Coordinates κ.toZFSet F d ∧
      ∀ M, B ⊆ M → ModelsZF M → ∀ z ∈ M, ∀ y ∈ M,
        ∀ s X, pair s X ∈ nodes M κ.toZFSet →
          ∃ ρ, Swaps M κ.toZFSet s X d z y ρ := by
  obtain ⟨F,hf,d,hd,u⟩ := bijection m c.1 big
  have pos : ∅ ∈ κ.toZFSet := by
    simpa using Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans_le big)
  exact ⟨_,hf,_,hd,u,fun _ bm n _ hz _ hy _ _ stem =>
    branchswap n (isOrdinal_toZFSet _) (bm c.1) pos (limit_tree c m big) (bm hf) u hz hy stem⟩

def errors (K d z y g h i : Z) :=
  K.sep fun j => ¬(ev d (pair i j) ∈ word K h ↔
    (ev d (pair i j) ∈ word K g ↔ (i ∈ val g z ↔ i ∈ val h y)))

def Small (W K E : Z) :=
  E ∈ W ∧ ∃ b ∈ K, ∃ f ∈ W, IsFunc E b f ∧ Bounds.Injects E b f

/-- Every set of actual failures of the bit equation injects in W
into the particular decision bound for that row. -/
theorem Law.small (e : Law K d z y g h)
    (w : ModelsZF W) (o : K.IsOrdinal) (hk : K ∈ W) (hd : d ∈ W)
    (c : Coordinates K F d) (wg : word K g ∈ W) (wh : word K h ∈ W)
    (vz : val g z ∈ W) (vy : val h y ∈ W) (a : i ∈ K) :
    Small W K (errors K d z y g h i) := by
  have wi := w.trans _ hk a
  let E := errors K d z y g h i
  have t : E ∈ W := Rel.sep w hk (by model)
  obtain ⟨b,hb,u⟩ := e i a
  have sub : E ⊆ exceptions K d i b := by
    intro j v
    obtain ⟨q,n⟩ := mem_sep.mp v
    have r := value c.2.2.1.1 (pair_mem_prod.mpr ⟨a,q⟩)
    refine mem_sep.mpr ⟨q,?_⟩
    exact ((o.mem r).mem_or_subset (o.mem hb)).resolve_right fun z => n (u _ q z)
  obtain ⟨_,G,hG,f,inj⟩ := c.small w hk hd a hb
  let H := graphOn E (ev G)
  have fn : IsFunc E b H := graph_fn fun _ p => value f (sub p)
  refine ⟨t,_,hb,H,graph_mem w t (by model),fn,(isFunc_iff.mp fn).2.2,?_⟩
  intro j r k v x _ p q
  have eq : ev G j = ev G k := (pair_graphOn.mp p).2.symm.trans (pair_graphOn.mp q).2
  exact inj.2 _ (sub r) _ (sub v) _ (value f (sub r))
    (entry f (sub r)) (eq.symm ▸ entry f (sub v))

/-- Applied to actual branches in any exterior W containing the
common extension. No additional support or regularity is needed. -/
theorem Swaps.in_exterior {ρ : Z} (f : Swaps M K s X d z y ρ)
    (m : ModelsZF M) (o : K.IsOrdinal) (hk : K ∈ M) (hd : d ∈ M)
    (c : Coordinates K F d) (hz : z ∈ M) (hy : y ∈ M)
    (gen : TreeGen M K g) (p : pair s X ∈ g) (w : ModelsZF W)
    (mw : extension M g ⊆ W) :
    ∀ i ∈ K, Small W K (errors K d z y g (Iteration.push (nodes M K) ρ g) i) := by
  let h := Iteration.push (nodes M K) ρ g
  obtain ⟨hg,_,eq,e⟩ := f.2 g gen p
  have hw : extension M h ⊆ W := eq.symm ▸ mw
  have b : Base M (nodes M K) (Tri.order M K) := ⟨m,Tri.ground m hk o⟩
  have a : val g z ∈ W := mw ((eval_extension M g _).mpr ⟨z,hz,rfl⟩)
  have v : val h y ∈ W := hw ((eval_extension M h _).mpr ⟨y,hy,rfl⟩)
  exact fun _ i => e.small w o (mw (b.ground gen hk)) (mw (b.ground gen hd)) c
    (mw (word_mem m o hk gen)) (hw (word_mem m o hk hg)) a v i

/-- The undecided region is the remaining internal set of entries. -/
theorem Tables.undecided (tbl : Tables M K z L N)
    (m : ModelsZF M) (hk : K ∈ M) :
    ∃ U ∈ M, ∀ i ∈ K, ∀ p ∈ nodes M K, pair i p ∈ U ↔ pair i p ∉ L ∧ pair i p ∉ N := by
  refine ⟨_,m.difference (m.product hk (nodes_mem m hk)) (m.un tbl.1.1 tbl.2.1.1),?_⟩
  intro r hr p hp
  rw [mem_sdiff,and_iff_right (pair_mem_prod.mpr ⟨hr,hp⟩),mem_union,not_or]

/-- Initial segments of an action pair are again action pairs. -/
theorem truncate {I : Z} (m : ModelsZF M) (o : K.IsOrdinal) (hk : K ∈ M)
    (p : pair (pair I X) (pair I Y) ∈ mapTree M K s D L N A C)
    (hi : i ∈ I) :
    pair (pair i (X ∩ i)) (pair i (Y ∩ i)) ∈ mapTree M K s D L N A C := by
  obtain ⟨a,b⟩ := pair_mem_prod.mp (pair_filterPairs.mp p).1
  obtain ⟨hI,hx,_⟩ := (node o).mp a
  have hy := ((node o).mp b).2.1
  have u := o.isTransitive _ hI hi
  have k := m.trans _ hk u
  have x := (node o).mpr ⟨u,m.intersection hx k,fun _ h => (mem_inter.mp h).2⟩
  have y₁ := (node o).mpr ⟨u,m.intersection hy k,fun _ h => (mem_inter.mp h).2⟩
  refine (stepAction o x y₁).mpr ⟨rfl,?_⟩
  intro j hj
  have v := (o.mem u).isTransitive _ hj
  have a₀ : Tri.Agree j (X ∩ i) X := fun _ r => mem_inter.trans (and_iff_left (v r))
  have b₀ : Tri.Agree j (Y ∩ i) Y := fun _ r => mem_inter.trans (and_iff_left (v r))
  have eq := exchange_local (t := argsCode s D L N A C) j (o.isTransitive _ u hj)
    _ (m.intersection hx k) _ hx _ (m.intersection hy k) _ hy a₀ b₀
  rw [eq,mem_inter,mem_inter,and_iff_left hj,and_iff_left hj]
  exact ((stepAction o a b).mp p).2 _ ((o.mem hI).isTransitive _ hi hj)

/-- Each next bit obeys the two current forcing decisions on precisely
its strict prefixes, including when the next position is a limit. -/
theorem next_bit {I : Z} (m : ModelsZF M) (o : K.IsOrdinal) (hk : K ∈ M)
    (hs : s ∈ M) (hd : D ∈ M) (fd : IsFunc K K D)
    (l : Tables M K z L N) (a : Tables M K y A C)
    (p : pair (pair I X) (pair I Y) ∈ mapTree M K s D L N A C)
    (hi : i ∈ I) (ij : pair i j ∈ D) :
    i ∈ Y ↔ (i ∈ X ↔ ¬(i ∉ s ∧
      ((pair j (pair i (X ∩ i)) ∈ L ∧ pair j (pair i (Y ∩ i)) ∈ C) ∨
       (pair j (pair i (X ∩ i)) ∈ N ∧ pair j (pair i (Y ∩ i)) ∈ A)))) := by
  obtain ⟨u,v⟩ := pair_mem_prod.mp (pair_filterPairs.mp p).1
  obtain ⟨x,w⟩ := pair_mem_prod.mp (pair_filterPairs.mp (truncate m o hk p hi)).1
  have eq := exchange_local (t := argsCode s D L N A C) i ((node o).mp x).1
    _ ((node o).mp u).2.1 _ ((node o).mp x).2.1 _ ((node o).mp v).2.1 _ ((node o).mp w).2.1
    (fun _ r => (mem_inter.trans (and_iff_left r)).symm)
    (fun _ r => (mem_inter.trans (and_iff_left r)).symm)
  rw [((stepAction o u v).mp p).2 _ hi,eq,decision m o hk hs hd fd l a x w ij]

/-- At any limit the image is the union of the images of the
strict initial segments. -/
theorem at_limit {I : Z} (m : ModelsZF M) (o : K.IsOrdinal) (hk : K ∈ M)
    (lim : cofinal I) (p : pair (pair I X) (pair I Y) ∈ mapTree M K s D L N A C) :
    ∀ j, j ∈ Y ↔ ∃ i ∈ I, ∃ V, pair (pair i (X ∩ i)) (pair i V) ∈
      mapTree M K s D L N A C ∧ j ∈ V := by
  obtain ⟨u,v⟩ := pair_mem_prod.mp (pair_filterPairs.mp p).1
  have hy := ((node o).mp v).2.2
  intro j
  constructor
  · intro h
    obtain ⟨i,hi,hj⟩ := lim j (hy h)
    exact ⟨i,hi,_,truncate m o hk p hi,mem_inter.mpr ⟨h,hj⟩⟩
  rintro ⟨i,hi,V,f,hit⟩
  have r := truncate m o hk p hi
  obtain ⟨x,w⟩ := pair_mem_prod.mp (pair_filterPairs.mp r).1
  have w' := (pair_mem_prod.mp (pair_filterPairs.mp f).1).2
  have eq := Tri.unique (o.mem ((node o).mp x).1) (o.isTransitive _ ((node o).mp x).1)
    exchange_local ((node o).mp x).2.1 ((node o).mp w').2.1 ((node o).mp w).2.1
    ((node o).mp w').2.2 ((node o).mp w).2.2 ((stepAction o x w').mp f).2
    ((stepAction o x w).mp r).2
  exact (mem_inter.mp (show j ∈ Y ∩ i from eq ▸ hit)).1

/-- For a measure containing the final segments, regularity in W
turns the row-wise equations into signed agreement on measure-one
sets for the actual two sequences of tests. -/
theorem Law.signed {U : Z} (e : Law κ.toZFSet d z y g h)
    (w : ModelsZF W) (hk : κ.toZFSet ∈ W) (reg : RegularBound W κ)
    (hf : F ∈ W) (c : Coordinates κ.toZFSet F d) (tail : Tails κ.toZFSet U) :
    Signed κ.toZFSet (lines W κ.toZFSet F (word κ.toZFSet g))
      (lines W κ.toZFSet F (word κ.toZFSet h)) U (val h y) (val g z) := by
  intro i hi
  obtain ⟨u,hu,t⟩ := e i hi
  obtain ⟨b,hb,v⟩ := c.tail w hk reg hf hu
  refine ⟨_,tail _ hb,?_⟩
  intro j hj X a Y q
  obtain ⟨l,r⟩ := mem_sep.mp hj
  rw [c.tests (isOrdinal_toZFSet _) hi l a,c.tests (isOrdinal_toZFSet _) hi l q]
  have s := t _ l (v _ l r _ hi)
  exact cancel s
where
  cancel {a b u v : Prop} (s : b ↔ (a ↔ (u ↔ v))) : a ↔ (b ↔ (v ↔ u)) := by tauto

/-- Recover precisely the original name's verdict by cancelling the
image-side verdict in the same ultrafilter. -/
theorem Law.verdict {U : Z} (e : Law κ.toZFSet d z y g h)
    (w : ModelsZF W) (hk : κ.toZFSet ∈ W) (reg : RegularBound W κ)
    (hf : F ∈ W) (c : Coordinates κ.toZFSet F d)
    (wg : word κ.toZFSet g ∈ W) (wh : word κ.toZFSet h ∈ W)
    (u : FiniteUltra W κ.toZFSet U) (tail : Tails κ.toZFSet U)
    (p : Verdict κ.toZFSet (lines W κ.toZFSet F (word κ.toZFSet h)) U (val h y)) :
    Verdict κ.toZFSet (lines W κ.toZFSet F (word κ.toZFSet g)) U (val g z) :=
  signed_verdict u (lines_mem w hk hf wg).2 (lines_mem w hk hf wh).2 p
    (e.signed w hk reg hf c tail)

end
end UniversalDet.Expanded.Swap
