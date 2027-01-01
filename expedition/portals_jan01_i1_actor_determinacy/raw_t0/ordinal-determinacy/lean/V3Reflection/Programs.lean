import V3Reflection.Reduction
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

open UniversalDet.Stronger.Cone UniversalDet.Boundary UniversalDet.Boundary.Machine
open UniversalDet.Measure


def Rec (z : Stream) (f : ℕ → ℕ) :=
  Nat.RecursiveIn {oracle z} (fun n => Part.some (f n))

namespace Rec
variable {f g h : ℕ → ℕ} {p q z : Stream}

theorem prim (a : Nat.Primrec f) : Rec z f := a.recursiveIn

theorem comp (a : Rec z f) (b : Rec z g) : Rec z (fun n => f (g n)) :=
  Nat.RecursiveIn.of_eq (Nat.RecursiveIn.comp a b) fun _ => Part.bind_some _ _

theorem pair (a : Rec z f) (b : Rec z g) : Rec z (fun n => Nat.pair (f n) (g n)) := by
  apply (Nat.RecursiveIn.pair a b).of_eq
  intro n; simp [Seq.seq]

theorem left (a : Rec z f) : Rec z (fun n => (f n).unpair.1) := (prim .left).comp a
theorem right (a : Rec z f) : Rec z (fun n => (f n).unpair.2) := (prim .right).comp a
theorem inc (a : Rec z f) : Rec z (fun n => f n + 1) := (prim .succ).comp a

theorem minus (a : Rec z f) (b : Rec z g) : Rec z (fun n => f n - g n) := by
  have w : Nat.Primrec (fun n => n.unpair.1 - n.unpair.2) :=
    Primrec.nat_iff.mp (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair))
  simpa using ((prim w).comp (a.pair b))

theorem half (a : Rec z f) : Rec z (fun n => f n / 2) :=
  (prim (Primrec.nat_iff.mp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))).comp a

theorem side (i : Seat) (a : Rec z f) (b : Rec z g) (c : Rec z h) :
    Rec z (fun n => if turn (f n) = i then g n else h n) := by
  let k := match i with
    | .first => 0
    | .second => 1
  have t := (prim (mix_prim k)).comp (a.pair (b.pair c))
  unfold mix at t
  simp only [Nat.unpair_pair] at t
  apply Nat.RecursiveIn.of_eq t
  intro n
  have e : f n % 2 = k ↔ turn (f n) = i := by
    cases i <;> unfold turn <;> split <;> simp [k] <;> omega
  simp only [e]

def iter (f g : ℕ → ℕ) (a : ℕ) : ℕ → ℕ :=
  Nat.rec (f a) fun n t => g (Nat.pair a (Nat.pair n t))

theorem loop (a : Rec z f) (b : Rec z g) :
    Rec z (fun n => iter f g n.unpair.1 n.unpair.2) := by
  apply (Nat.RecursiveIn.prec a b).of_eq
  intro n
  change recurse (fun i => Part.some (f i)) (fun i => Part.some (g i)) n.unpair.1 n.unpair.2 = Part.some (iter f g n.unpair.1 n.unpair.2)
  generalize n.unpair.1 = u
  generalize n.unpair.2 = v
  induction v with
  | zero => rfl
  | succ v ih =>
    change (recurse (fun i => Part.some (f i)) (fun i => Part.some (g i)) u v).bind
      (fun i => Part.some (g (Nat.pair u (Nat.pair v i)))) = _
    rw [ih,Part.bind_some]
    rfl

theorem read (p : Stream) (h : Computes (playZ z) (playZ p)) :
    Rec z (fun i => val (p i)) := (computes z p).mp h

theorem produces (a : Rec z f) :
    Computes (playZ z) (playZ (fun n => digit (f n))) := by
  apply (computes _ _).mpr
  apply Nat.RecursiveIn.of_eq a
  intro n; simp [oracle]

theorem ident : Rec z id := prim .id
theorem const (k : ℕ) : Rec z (fun _ => k) := prim (.const k)
end Rec

variable {p q u v r z : Stream} {i₀ : Seat}

def pops (h : ℕ) : ℕ → ℕ :=
  Rec.iter id (fun a => (a.unpair.2.unpair.2 - 1).unpair.1) h

theorem pops_zero (h : ℕ) : pops h 0 = h := rfl

theorem pops_succ (h k : ℕ) : pops h (k+1) = pops (h-1).unpair.1 k := by
  have e (h k : ℕ) : pops h (k+1) = (pops h k - 1).unpair.1 := by
    change ((Nat.pair h (Nat.pair k (pops h k))).unpair.2.unpair.2 - 1).unpair.1 = _
    simp
  induction k with
  | zero => rw [e,pops_zero,pops_zero]
  | succ k ih => rw [e,ih,← e]

theorem pops_prefix (p : Stream) (i k : ℕ) :
    pops (code (prefixAt p (i+k))) k = code (prefixAt p i) := by
  induction k with
  | zero => exact pops_zero _
  | succ k ih =>
    rw [Nat.add_succ,pops_succ,Search.prefix_succ,code_next]
    simpa using ih

def getAt (e i : ℕ) := (pops e.unpair.2 (e.unpair.1 - (i+1)) - 1).unpair.2

theorem getAt_rec (p : Stream) {f g : ℕ → ℕ} (a : Rec p f) (b : Rec p g) :
    Rec p (fun n => getAt (f n) (g n)) := by
  have c : Rec p (fun n => pops n.unpair.1 n.unpair.2) :=
    Rec.loop Rec.ident ((Rec.ident.right.right.minus (.const 1)).left)
  have r := ((c.comp (a.right.pair (a.left.minus b.inc))).minus (.const 1)).right
  simpa [getAt] using r

def number (l : Pos) := Nat.pair l.length (code l)

theorem number_prefix (p : Stream) (n : ℕ) :
    number (prefixAt p n) = Nat.pair n (code (prefixAt p n)) := by
  simp [number,prefixAt]

theorem getAt_prefix (p : Stream) (n i : ℕ) (h : i < n) :
    getAt (number (prefixAt p n)) i = val (p i) := by
  unfold getAt
  rw [number_prefix,Nat.unpair_pair]
  simp only
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left,pops_prefix,Search.prefix_succ,code_next]
  simp

def policy (p : Stream) : Strategy (Letter W₀) := fun l => p (number l)
def sendPair (p : Stream) : Script W₀ W₀ := fun n a => digit (Nat.pair (val a) (val (p n)))
def ordinary (b : Letter W₀) := digit (val b).unpair.1
def free (b : Letter W₀) := digit (val b).unpair.2

@[simp] theorem ordinary_pair (p : Stream) (n) (a) : ordinary (sendPair p n a) = a := by
  apply val_inj
  simp [ordinary,sendPair]

@[simp] theorem free_pair (p : Stream) (n) (a) : free (sendPair p n a) = p n := by
  apply val_inj
  simp [free,sendPair]

def stepCode (i : Seat) (p q : Stream) (a : ℕ) :=
  let e := a.unpair.1
  let n := a.unpair.2.unpair.1
  let r := a.unpair.2.unpair.2
  Nat.pair r (if turn n = i then val (p (Nat.pair n r))
    else Nat.pair (getAt e n) (val (q (n/2)))) + 1

def history (i : Seat) (p q : Stream) := Rec.iter (fun _ => 0) (stepCode i p q)
def enact (i : Seat) (p q : Stream) : Stream :=
  fun e => ordinary (p (Nat.pair e.unpair.1 (history i p q e e.unpair.1)))

theorem enact_rec (i : Seat) (a : Computes (playZ z) (playZ p))
    (b : Computes (playZ z) (playZ q)) : Computes (playZ z) (playZ (enact i p q)) := by
  have d : Rec z id := Rec.ident
  have s : Rec z (stepCode i p q) := (d.right.right.pair (Rec.side i d.right.left
    ((Rec.read p a).comp (d.right.left.pair d.right.right))
    ((getAt_rec z d.left d.right.left).pair ((Rec.read q b).comp d.right.left.half)))).inc
  have t : Rec z (fun n => history i p q n n.unpair.1) := by
    simpa [history] using ((Rec.loop (.const 0) s).comp (d.pair d.left))
  exact ((Rec.read p a).comp (d.left.pair t)).left.produces

theorem opposite_turn {n : ℕ} (h : ¬ turn n = i₀) : turn n = other i₀ := by
  cases i₀ <;> cases e : turn n <;> simp_all [other]

theorem history_run {x : Stream} (a : Runs i₀ (policy p) (sendPair q) u z)
    (n : ℕ) (h : ∀ j < n, turn j = other i₀ → x j = u (j/2)) :
    ∀ t ≤ n, history i₀ p q (number (prefixAt x n)) t = code (prefixAt z t) := by
  intro t
  induction t with
  | zero => intro; rfl
  | succ t ih =>
    intro e
    let w := number (prefixAt x n)
    change stepCode i₀ p q (Nat.pair w (Nat.pair t (history i₀ p q w t))) = _
    rw [ih (Nat.le_of_succ_le e),Search.prefix_succ,code_next]
    simp only [stepCode,Nat.unpair_pair]
    split
    · rename_i r
      rw [a.1 _ r,policy,number_prefix]
    rename_i r
    have s := opposite_turn r
    have k : z t = sendPair q (t/2) (u (t/2)) := (congrArg z (turn_index s)).trans (a.2 _)
    rw [k,getAt_prefix x n t e,h t e s]
    simp [sendPair]

theorem ordinary_run {x : Stream} (a : Runs i₀ (policy p) (sendPair q) u z)
    (b : Follows i₀ (policy (enact i₀ p q)) x)
    (h : u = track (other i₀) x) : ordinary ∘ z = x := by
  have e (j) (k : turn j = other i₀) : x j = u (j/2) :=
    h.symm ▸ congrArg x (turn_index k)
  funext n
  by_cases t : turn n = i₀
  · rw [Function.comp_apply,a.1 _ t,b n t,policy,policy,enact]
    change ordinary _ = ordinary (p (Nat.pair (number (prefixAt x n)).unpair.1
      (history i₀ p q (number (prefixAt x n)) (number (prefixAt x n)).unpair.1)))
    rw [show (number (prefixAt x n)).unpair.1 = n by rw [number_prefix,Nat.unpair_pair],
      history_run a n (fun j _ => e j) n le_rfl,number_prefix]
  have l := opposite_turn t
  exact (congrArg ordinary ((congrArg z (turn_index l)).trans (a.2 _))).trans
    ((ordinary_pair _ _ _).trans (e n l).symm)

theorem external_run (i : Seat) (p : Stream) (f : Script W₀ W₀) (u : Stream) :
    ∃ z, Runs i (policy p) f u z := by
  have step {z : Play (Letter W₀)} {j : Seat} (h : Follows j (prescribed f u) z) (n : ℕ) :
      z (playerIndex j n) = f n (u n) := by
    rw [h _ (player_turn _ _),prescribed,prefixAt,List.length_ofFn]
    rw [show playerIndex j n / 2 = n by cases j <;> simp [playerIndex]; omega]
  cases i
  · exact ⟨_,against_first _ _,step (against_second _ _)⟩
  exact ⟨_,against_second _ _,step (against_first _ _)⟩

theorem outcome_rec (a : Follows i₀ (policy p) z)
    (h : Computes (playZ r) (playZ p)) (k : Computes (playZ r) (playZ (track (other i₀) z))) :
    Computes (playZ r) (playZ z) := by
  let t := track (other i₀) z
  let f := fun n : ℕ => if turn n.unpair.1 = i₀ then val (p n) else val (t (n.unpair.1/2))
  have u : Rec r f := Rec.side i₀ Rec.ident.left (Rec.read p h)
    ((Rec.read t k).comp Rec.ident.left.half)
  let g := fun n : ℕ => Nat.pair n.unpair.2.unpair.2 (f n.unpair.2) + 1
  have e : Rec r g := (Rec.ident.right.right.pair (u.comp Rec.ident.right)).inc
  have y : Rec r (fun n => Rec.iter (fun _ => 0) g 0 n) := by
    simpa using ((Rec.loop (.const 0) e).comp ((Rec.const 0).pair Rec.ident))
  suffices d : ∀ n, f (Nat.pair n (code (prefixAt z n))) = val (z n) by
    have w (n) : Rec.iter (fun _ => 0) g 0 n = code (prefixAt z n) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change g (Nat.pair 0 (Nat.pair n (Rec.iter (fun _ => 0) g 0 n))) = _
        rw [ih,Search.prefix_succ,code_next]
        simp [g,d]
    apply (computes r z).mpr
    apply Nat.RecursiveIn.of_eq (u.comp (Rec.ident.pair y))
    intro n
    simp [w,d,oracle]
  intro n
  simp only [f,Nat.unpair_pair]
  split
  · rename_i b; rw [a _ b,policy,number_prefix]
  rename_i b
  exact congrArg (fun i => val (z i)) (turn_index (opposite_turn b)).symm

theorem track_le (i : Seat) (z : Stream) : Computes (playZ z) (playZ (track i z)) := by
  have g : Nat.Primrec (playerIndex i) := by
    cases i
    · exact Primrec.nat_iff.mp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
    exact Nat.Primrec.succ.comp
      (Primrec.nat_iff.mp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
  exact (computes z _).mpr ((Rec.read z ⟨_,_,rfl,rfl,TuringReducible.refl _⟩).comp (.prim g))

theorem ordinary_le (z : Stream) : Computes (playZ z) (playZ (ordinary ∘ z)) :=
  (Rec.read z ⟨_,_,rfl,rfl,TuringReducible.refl _⟩).left.produces

theorem free_le (z : Stream) : Computes (playZ z) (playZ (free ∘ z)) :=
  (Rec.read z ⟨_,_,rfl,rfl,TuringReducible.refl _⟩).right.produces

theorem record_base (a : Runs i₀ (policy p) (sendPair q) u z) :
    Computes (playZ z) (playZ q) := by
  have e : free ∘ track (other i₀) z = q := funext fun n =>
    (congrArg free (a.2 n)).trans (free_pair _ _ _)
  exact e ▸ (track_le (other i₀) z).trans (free_le _)

theorem record_upper (a : Runs i₀ (policy p) (sendPair q) u z)
    (h : Computes (playZ r) (playZ p)) (k : Computes (playZ r) (playZ q))
    (l : Computes (playZ r) (playZ u)) : Computes (playZ r) (playZ z) := by
  have e : track (other i₀) z = zipped u q := funext a.2
  exact outcome_rec a.1 h (e.symm ▸ computes_zip l k)

end
end V3Reflection
