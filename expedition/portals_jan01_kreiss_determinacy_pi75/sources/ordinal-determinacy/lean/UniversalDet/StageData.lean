import UniversalDet.RowOrder
import UniversalDet.LimitDirect
import UniversalDet.LimitProcess

/-! The five entries of one recursive value. The ordinal indices are
the actual ordinals of the transitive model. -/
namespace UniversalDet.Stages
noncomputable section
open ZFSet Iteration Forcing
variable {M H P R K D U t j : Z} {α : Type} {i b : Ord}

structure Data where
  P : Z
  R : Z
  γ : Ord
  δ : Ord
  U : Z

abbrev Series := Ord → Data

def record (P R K D U : Z) := pair (pair P R) (pair (pair K D) U)
def Data.code (d : Data) := record d.P d.R d.γ.toZFSet d.δ.toZFSet d.U

theorem record_inj {A B C E F : Z} (h : record P R K D U = record A B C E F) :
    P = A ∧ R = B ∧ K = C ∧ D = E ∧ U = F := by
  obtain ⟨a,b⟩ := pair_inj.mp h
  obtain ⟨c,d⟩ := pair_inj.mp b
  exact ⟨(pair_inj.mp a).1,(pair_inj.mp a).2,(pair_inj.mp c).1,(pair_inj.mp c).2,d⟩

theorem record_code (p r k d u t : α) :
    Expressible (fun _ v => v t = record (v p) (v r) (v k) (v d) (v u)) := by
  have h : Expressible (fun W (v : α → Z) => ∃ x ∈ W, ∃ y ∈ W, ∃ z ∈ W,
      v t = pair x z ∧ x = pair (v p) (v r) ∧ y = pair (v k) (v d) ∧ z = pair y (v u)) := by
    firstOrder
  obtain ⟨φ,a⟩ := h
  refine ⟨φ,fun W m S v hv => (a W m S v hv).trans ?_⟩
  dsimp only
  constructor
  · rintro ⟨_,_,_,_,_,_,e,rfl,rfl,rfl⟩; exact e
  · intro e
    have f := hv t
    rw [e] at f
    exact ⟨_,fst_in m f,_,fst_in m (snd_in m f),_,snd_in m f,e,rfl,rfl,rfl⟩

theorem code_inj : Function.Injective Data.code := by
  rintro ⟨P,R,k,d,U⟩ ⟨A,B,c,e,F⟩ h
  obtain ⟨a,b,u,w,f⟩ := record_inj h
  obtain rfl := Ordinal.toZFSet_injective u
  obtain rfl := Ordinal.toZFSet_injective w
  obtain rfl := a
  obtain rfl := b
  obtain rfl := f
  rfl

def At (M H j P R K D U : Z) :=
  ∃ t ∈ M, pair j t ∈ H ∧ t = record P R K D U

theorem at_code (h j p r k d u : α) :
    Expressible (fun W v => At W (v h) (v j) (v p) (v r) (v k) (v d) (v u)) := by
  unfold At
  apply Expressible.bound
  apply Expressible.conj
  · apply Expressible.link
  · apply record_code

variable {S : Series}

structure Table (M : Z) (S : Series) (i : Ord) (H : Z) : Prop where
  mem : H ∈ M
  val : ∀ a < i, ∀ y, pair a.toZFSet y ∈ H ↔ y = (S a).code

structure Background (M : Z) (S : Series) (i : Ord) : Prop where
  model : ModelsZF M
  count : (M : Set Z).Countable
  height : i.toZFSet ∈ M
  ctx : ∀ a < i, Row.Context M (S a).P (S a).R (S a).γ (S a).δ
  terms : ∀ a < i, (S a).U ∈ M

theorem Background.ordinal (c : Background M S i) (hb : b ≤ i) : b.toZFSet ∈ M := by
  rcases hb.eq_or_lt with rfl|h
  · exact c.height
  · exact c.model.trans _ c.height (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)

theorem Background.below (c : Background M S i) (hb : b ≤ i) : Background M S b :=
  ⟨c.model,c.count,c.ordinal hb,fun _ h => c.ctx _ (h.trans_le hb),
    fun _ h => c.terms _ (h.trans_le hb)⟩

theorem Table.below (t : Table M S i H) (hb : b ≤ i) : Table M S b H :=
  ⟨t.mem,fun _ h => t.val _ (h.trans_le hb)⟩

theorem Table.line (t : Table M S i H) (m : ModelsZF M) (hb : b < i) :
    At M H b.toZFSet (S b).P (S b).R (S b).γ.toZFSet (S b).δ.toZFSet (S b).U := by
  have e := (t.val _ hb _).mpr rfl
  exact ⟨_,snd_in m.trans (m.trans _ t.mem e),e,rfl⟩

theorem Table.read (t : Table M S i H) (hb : b < i) (e : At M H b.toZFSet P R K D U) :
    P = (S b).P ∧ R = (S b).R ∧ K = (S b).γ.toZFSet ∧ D = (S b).δ.toZFSet ∧ U = (S b).U := by
  obtain ⟨_,_,f,rfl⟩ := e
  exact record_inj ((t.val _ hb _).mp f)

def Over (M H j : Z) (T : Z → Z → Z → Z → Z → Prop) :=
  ∃ P ∈ M, ∃ R ∈ M, ∃ K ∈ M, ∃ D ∈ M, ∃ U ∈ M, At M H j P R K D U ∧ T P R K D U

theorem over_iff (c : Background M S i) (t : Table M S i H) (hb : b < i)
    (T : Z → Z → Z → Z → Z → Prop) :
    Over M H b.toZFSet T ↔ T (S b).P (S b).R (S b).γ.toZFSet (S b).δ.toZFSet (S b).U := by
  constructor
  · rintro ⟨P,_,R,_,K,_,D,_,U,_,a,k⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := t.read hb a
    exact k
  · intro h
    have a := c.ctx _ hb
    exact ⟨_,a.base.order.conditions,_,a.base.order.order,_,a.row,_,a.high,_,c.terms b hb,
      t.line c.model hb,h⟩

end
end UniversalDet.Stages
