import UniversalDet.StageProjection

/-! Formation of the normalized condition of a raw ground plan
by one separation on the bounded set of all row entries. -/
namespace UniversalDet.Stages
noncomputable section
open ZFSet Iteration Forcing
variable {M H I p q j L w : Z} {S : Series} {i b : Ord} {α : Type}

def Data.normal (d : Data) (M L : Z) :=
  Row.normalize M d.P d.R d.γ.toZFSet d.δ.toZFSet d.U L

structure Raw (M : Z) (S : Series) (i : Ord) (p : Z) : Prop where
  mem : p ∈ M
  tidy : Tidy i.toZFSet p
  rows : ∀ j < i, (S j).typed (line j.toZFSet p)
  fits : Fits M S i p

theorem Condition.raw (r : Condition M S i p) : Raw M S i p :=
  ⟨r.mem,r.tidy,fun _ h => (r.rows _ h).1,r.fits⟩

theorem Condition.fixed (r : Condition M S i p) (c : Background M S i) (hb : b < i) :
    (S b).normal M (line b.toZFSet p) = line b.toZFSet p :=
  ((Row.norm_iff c.model (Row.space_mem (c.ctx _ hb) (c.terms _ hb))
    (line_mem c.model (c.ordinal hb.le) r.mem)).mp (r.rows _ hb).2).symm

def Chosen (M H p j w : Z) :=
  Over M H j fun P R K D U => ∃ L ∈ M, Fiber M j p L ∧ w ∈ Row.space P K D U ∧
    Row.Pick M P R K D L w

def normalized (M H I p : Z) := filterPairs (prod I (entries M H)) (Chosen M H p)

theorem chosen_code (h p j w : α) :
    Expressible (fun W v => Chosen W (v h) (v p) (v j) (v w)) := by
  unfold Chosen
  openStage
  apply Expressible.bound
  apply Expressible.conj
  · unfold Fiber; firstOrder
  apply Expressible.conj
  · apply Row.space_code
  · apply Row.pick_code

theorem normalized_mem (c : Background M S i) (t : Table M S i H) (hp : p ∈ M) :
    normalized M H i.toZFSet p ∈ M := by
  let v := ![H,p]
  have hv : InModel M v := by intro a; fin_cases a; exact t.mem; exact hp
  let u := fun j : Fin 2 => some (some (some j))
  obtain ⟨φ,k⟩ := chosen_code (u 0) (u 1) (some none) none
  have h := c.model.product c.height (entries_mem c.model t)
  apply c.model.filter h _ v hv φ
  intro a ha b hb z hz
  exact k M c.model.trans _ _ (((hv.cons (c.model.trans _ h hz)).cons ha).cons hb)

theorem normalized_tidy : Tidy I (normalized M H I p) := by
  intro z hz
  unfold normalized filterPairs at hz
  obtain ⟨u,j,w,rfl,_⟩ := mem_sep.mp hz
  exact ⟨j,(pair_mem_prod.mp u).1,w,rfl⟩

theorem normalized_line (c : Background M S i) (t : Table M S i H) (hp : p ∈ M) (hb : b < i) :
    line b.toZFSet (normalized M H i.toZFSet p) = (S b).normal M (line b.toZFSet p) := by
  ext w
  rw [in_line,normalized,pair_filterPairs,pair_mem_prod,Chosen,over_iff c t hb]
  constructor
  · rintro ⟨_,L,hl,k,a⟩
    obtain rfl := (fiber_iff c.model hp hl).mp k
    exact mem_sep.mpr a
  · intro u
    have a := line_mem c.model (c.ordinal hb.le) hp
    have k : (S b).typed ((S b).normal M (line b.toZFSet p)) := Row.normal_typed
    exact ⟨⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hb,t.contains c.model hb k u⟩,_,a,
      (fiber_iff c.model hp a).mpr rfl,mem_sep.mp u⟩

theorem normal_empty (c : Background M S i) (hb : b < i) : (S b).normal M ∅ = ∅ :=
  ((Row.norm_iff c.model (Row.space_mem (c.ctx _ hb) (c.terms _ hb)) c.model.empty).mp
    (Row.canonical_empty (c.ctx _ hb) (c.terms _ hb)).2).symm

theorem Raw.condition (r : Raw M S i p) (c : Background M S i) (t : Table M S i H) :
    Condition M S i (normalized M H i.toZFSet p) := by
  refine ⟨normalized_mem c t r.mem,normalized_tidy,?_,?_⟩
  · intro j hj
    rw [normalized_line c t r.mem hj]
    exact Row.normal_canonical (c.ctx _ hj) (c.terms _ hj)
      (line_mem c.model (c.ordinal hj.le) r.mem) (r.rows _ hj)
  · intro h le cut
    obtain ⟨a,ha,k⟩ := r.fits h le cut
    refine ⟨a,ha,?_⟩
    rintro j hj ⟨w,e⟩
    apply k _ hj
    by_contra no
    have eq : line j.toZFSet p = ∅ := by
      ext x
      exact ⟨fun y => (no ⟨x,in_line.mp y⟩).elim,fun y => (notMem_empty _ y).elim⟩
    have f := in_line.mpr e
    rw [normalized_line c t r.mem (hj.trans_le le),eq,normal_empty c (hj.trans_le le)] at f
    exact notMem_empty _ f

end
end UniversalDet.Stages
