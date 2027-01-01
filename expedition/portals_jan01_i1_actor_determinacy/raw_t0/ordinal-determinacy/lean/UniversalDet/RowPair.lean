import UniversalDet.RowReservoir

/-! From a literal triple to one entry of a forcing name. Its
condition doubles as the check anchor for the ground argument. -/
namespace UniversalDet.Row
noncomputable section
open ZFSet Iteration Forcing
variable {M p x y g w z : Z} {α : Type}

def double (p x y : Z) : Z := {pair x p,pair y p}
def duo (p x y : Z) := double p (double p x x) (double p x y)
def atom (p x y : Z) := pair (duo p (check p x) y) p
def triple (p x y : Z) := pair p (pair x y)

theorem double_code (p x y z : α) :
    Expressible (fun _ v => v z = double (v p) (v x) (v y)) := by
  have h : Expressible (fun _ (v : α → Z) =>
      pair (v x) (v p) ∈ v z ∧ pair (v y) (v p) ∈ v z ∧
        ∀ t ∈ v z, t = pair (v x) (v p) ∨ t = pair (v y) (v p)) := by firstOrder
  obtain ⟨φ,k⟩ := h
  refine ⟨φ,fun W tr S v hv => (k W tr S v hv).trans ?_⟩
  constructor
  · rintro ⟨a,b,d⟩
    ext t
    rw [double,mem_pair]
    exact ⟨d t,fun e => by rcases e with rfl|rfl <;> assumption⟩
  · intro e
    dsimp only at e ⊢
    rw [e]
    exact ⟨mem_pair.mpr (.inl rfl),mem_pair.mpr (.inr rfl),fun _ h => mem_pair.mp h⟩

theorem double_mem (m : ModelsZF M) (hp : p ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
    double p x y ∈ M := m.pair _ (m.ordered hx hp) _ (m.ordered hy hp)

theorem duo_mem (m : ModelsZF M) (hp : p ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
    duo p x y ∈ M := double_mem m hp (double_mem m hp hx hx) (double_mem m hp hx hy)

theorem atom_mem (m : ModelsZF M) (hp : p ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
    atom p x y ∈ M := m.ordered (duo_mem m hp (check_mem m hp hx) hy) hp

theorem val_double (hp : p ∈ g) (x y : Z) :
    val g (double p x y) = ({val g x,val g y} : Z) := by
  ext z
  rw [mem_val,mem_pair]
  constructor
  · rintro ⟨u,q,_,a,rfl⟩
    rcases mem_pair.mp a with e|e
    · exact .inl (congrArg (val g) (pair_inj.mp e).1)
    · exact .inr (congrArg (val g) (pair_inj.mp e).1)
  · rintro (rfl|rfl)
    · exact ⟨x,p,hp,mem_pair.mpr (.inl rfl),rfl⟩
    · exact ⟨y,p,hp,mem_pair.mpr (.inr rfl),rfl⟩

theorem val_duo (hp : p ∈ g) (x y : Z) : val g (duo p x y) = pair (val g x) (val g y) := by
  rw [duo,val_double hp,val_double hp,val_double hp,pair_eq_singleton]
  rfl

def Item (M w z : Z) :=
  ∃ p ∈ M, ∃ u ∈ M, w = pair p u ∧ ∃ x ∈ M, ∃ y ∈ M, u = pair x y ∧
    ∃ a ∈ M, Trace Collects M p x a ∧
    ∃ b ∈ M, b = double p a a ∧ ∃ c ∈ M, c = double p a y ∧
    ∃ d ∈ M, d = double p b c ∧ z = pair d p

theorem item_code (w z : α) :
    Expressible (fun W v => Item W (v w) (v z)) := by
  unfold Item
  repeat' first
    | apply trace_code collects_code
    | apply double_code
    | apply Expressible.ordered
    | apply Expressible.conj
    | apply Expressible.bound

theorem item_iff (m : ModelsZF M) (hp : p ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
    Item M (triple p x y) z ↔ z = atom p x y := by
  constructor
  · rintro ⟨q,_,u,_,e,a,_,b,_,f,v,hv,c,_,_,rfl,_,_,rfl,_,_,rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp f
    rw [(check_iff m hp hx hv).mp c]
    rfl
  · rintro rfl
    have k := check_mem m hp hx
    exact ⟨p,hp,_,m.ordered hx hy,rfl,x,hx,y,hy,rfl,_,k,(check_iff m hp hx k).mpr rfl,
      _,double_mem m hp k k,rfl,_,double_mem m hp k hy,rfl,_,duo_mem m hp k hy,rfl,rfl⟩

end
end UniversalDet.Row
