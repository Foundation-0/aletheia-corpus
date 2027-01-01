import UniversalDet.RowGraph
import UniversalDet.IterationCoordinate

/-! First-order detection of admissibility and a deciding condition
for a literal row code. -/
namespace UniversalDet.Row
noncomputable section
open ZFSet Iteration Forcing
variable {M P R K D U L N p x y g : Z} {α : Type} {γ δ : Ord}

structure Context (M P R : Z) (γ δ : Ord) : Prop where
  base : Base M P R
  count : (M : Set Z).Countable
  row : γ.toZFSet ∈ M
  high : δ.toZFSet ∈ M
  positive : 0 < γ

def slot (γ δ : Ord) := prod γ.toZFSet δ.toZFSet

def active (L g : Z) : Graph Z Z := {e | Active L g e.1 e.2}

def Valid (M : Z) (γ δ : Ord) (L g : Z) : Prop :=
  Single (active L g) ∧ active L g ⊆ Frame.ValuesAt (extension M g) γ δ ∧
    SmallDomain (extension M g) γ (domain (active L g))

def Legal (M K D N : Z) :=
  ∃ ω ∈ M, Seed.Omega ω ∧ Columns.Test M ω K D N

theorem legal_code (k d n : α) :
    Expressible (fun W v => Legal W (v k) (v d) (v n)) := by
  unfold Legal
  apply Expressible.bound
  apply Expressible.conj
  · apply Seed.omega_code
  · apply Columns.test_formula

def legal : Form (Fin 3) := (legal_code (0 : Fin 3) 1 2).choose

def Authorizes (M P R K D N p : Z) :=
  ∃ a ∈ M, ∃ b ∈ M, Trace Collects M p K a ∧ Trace Collects M p D b ∧
    forces M P R p legal ![a,b,N]

theorem authorizes_code (p r k d n a : α) :
    Expressible (fun W v => Authorizes W (v p) (v r) (v k) (v d) (v n) (v a)) := by
  unfold Authorizes
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · apply trace_code collects_code
  apply Expressible.conj
  · apply trace_code collects_code
  let f := fun i : α => some (some i)
  have h := forces_code legal (f p) (f r) (f a) ![some none,none,f n]
  have e (v : Option (Option α) → Z) :
      v ∘ ![some none,none,f n] = ![v (some none),v none,v (f n)] := by
    funext i; fin_cases i <;> rfl
  simp only [e] at h
  exact h

variable (c : Context M P R γ δ) (hl : L ∈ M) (hn : N ∈ M)
  (s : Depicts M L N) (d : Typed P (slot γ δ) U L)
include c hl hn s d

theorem valid_iff (_gen : Generic M P R g) :
    Valid M γ δ L g ↔ Columns.Good (extension M g) γ δ (val g N) := by
  have b := c.base
  have link (x y : Z) := s.link (g := g) (x := x) (y := y) b.model hl hn d
  have dom : domain (active L g) = Columns.args (val g N) :=
    Set.ext fun x => exists_congr fun y => (link x y).symm
  unfold Valid
  rw [dom]
  constructor
  · rintro ⟨one,h,sm⟩
    refine ⟨(eval_extension _ _ _).mpr ⟨_,hn,rfl⟩,
      fun x y z a k => one x y z ((link x y).mp a) ((link x z).mp k),sm,?_⟩
    intro t ht
    obtain ⟨x,y,a,rfl⟩ := (s.read b.model hl hn d).mp ht
    obtain ⟨i,hi,j,hj,e,hy,f⟩ := h (show (x,y) ∈ active L g from a)
    change x = pair i j at e
    exact ⟨i,hi,j,hj,y,hy,by rw [e],f⟩
  · rintro ⟨_,one,sm,h⟩
    refine ⟨fun x y z a k => one ((link x y).mpr a) ((link x z).mpr k),?_,sm⟩
    rintro ⟨x,y⟩ a
    obtain ⟨i,hi,j,hj,z,hz,e,f⟩ := h _ ((link x y).mpr a)
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨i,hi,j,hj,rfl,hz,f⟩

theorem reads (gen : Generic M P R g) (hp : p ∈ g) :
    Holds (extension M g) legal (val g ∘ ![check p γ.toZFSet,check p δ.toZFSet,N]) ↔
      Valid M γ δ L g := by
  have b := c.base
  have w := b.zf gen
  have h := b.ground gen c.row
  have k := b.ground gen c.high
  have n := (eval_extension M g _).mpr ⟨_,hn,rfl⟩
  have eq : val g ∘ ![check p γ.toZFSet,check p δ.toZFSet,N] =
      ![γ.toZFSet,δ.toZFSet,val g N] := by
    funext i; fin_cases i; exact val_check hp _; exact val_check hp _; rfl
  rw [eq,valid_iff c hl hn s d gen,Columns.good_iff w h k n]
  have hv : InModel (extension M g) ![γ.toZFSet,δ.toZFSet,val g N] := by
    intro i; fin_cases i; exact h; exact k; exact n
  refine ((legal_code (0 : Fin 3) 1 2).choose_spec _ w.trans _ _ hv).trans ?_
  constructor
  · rintro ⟨ω,_,o,t⟩
    rwa [Seed.omega_iff.mp o] at t
  · exact fun t => ⟨_,w.omega_mem,Seed.omega_iff.mpr rfl,t⟩

theorem authorizes_iff (hp : p ∈ P) :
    Authorizes M P R γ.toZFSet δ.toZFSet N p ↔
      ∀ g, Generic M P R g → p ∈ g → Valid M γ δ L g := by
  have b := c.base
  have a := b.point hp
  have k := check_mem b.model a c.row
  have h := check_mem b.model a c.high
  have hv : InModel M ![check p γ.toZFSet,check p δ.toZFSet,N] := by
    intro i; fin_cases i; exact k; exact h; exact hn
  have t := b.semantics c.count hp legal _ hv
  constructor
  · rintro ⟨x,hx,y,hy,r,u,f⟩ g gen hg
    rw [(check_iff b.model a c.row hx).mp r,(check_iff b.model a c.high hy).mp u] at f
    exact (reads c hl hn s d gen hg).mp (t.mp f _ gen hg)
  · intro f
    exact ⟨_,k,_,h,(check_iff b.model a c.row k).mpr rfl,(check_iff b.model a c.high h).mpr rfl,
      t.mpr (fun _ gen hg => (reads c hl hn s d gen hg).mpr (f _ gen hg))⟩

end
end UniversalDet.Row
