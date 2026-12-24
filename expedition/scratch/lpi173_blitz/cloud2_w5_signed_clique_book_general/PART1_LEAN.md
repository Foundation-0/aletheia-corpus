1. **Theorem — Exact frustration of mixed \(K_4\)-spine hyperbooks.**
2. Let \(G_{m,n}=K_4\vee(mK_1\sqcup nK_2)\).
3. Equivalently, glue \(m\) copies of \(K_5\) and \(n\) copies of \(K_6\) along a common \(K_4\).
4. Let \(\ell(G,\sigma)\) denote the minimum negative-edge count under switching.
5. Define \(F(G)=\max_{\sigma}\ell(G,\sigma)\).
6. For every \(m\ge5,\ n\ge1\), the exact extremum is
7. \(\displaystyle \boxed{F(G_{m,n})=\left\lfloor\frac{24+10m+25n}{8}\right\rfloor.}\)
8. Let \(b(\sigma)\) count paired pages with a positive triangle containing their private edge.
9. Every signing satisfies \(\displaystyle 8\ell(G_{m,n},\sigma)+3b(\sigma)\le24+10m+25n.\)
10. Thus \(2m+n\equiv0\pmod8\) forces \(b(\sigma)=0\) for every extremizer.
11. The proof averages optimized private switches over eight normalized spine states.
12. Explicit attainment uses 64 residue certificates and two independent eight-page extensions.
13. The advance beyond the common-triangle benchmark is a four-vertex spine with two independently unbounded page multiplicities.
14. Newly derived here, with worldwide publication priority unverified.
15. Lean 4.36.0 kernel verified both bounds with `import Init` and zero axiom dependencies.

```lean
import Init
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

abbrev X := Fin 8
abbrev P := X × X × Bool
abbrev S := Fin 64

def bit (x i : Nat) := x / 2^i % 2
def core (s : S) (x : X) :=
  let e := fun (i j k : Nat) => (bit x i + bit x j + bit s k) % 2
  e 0 1 0 + e 0 2 1 + e 1 2 2 + e 0 3 3 + e 1 3 4 + e 2 3 5

def d (u x : X) :=
  let h := fun i => (bit u i + bit x i) % 2
  h 0 + h 1 + h 2

def one (u x : X) := min (d u x) (4 - d u x)
def two (p : P) (x : X) :=
  let a := d p.1 x
  let b := d p.2.1 x
  let e := p.2.2.toNat
  min (min (a+b) (8-a-b) + e) (min (a+(4-b)) (4-a+b) + (1-e))

def digit (n : Nat) : X := ⟨n%8, Nat.mod_lt _ (by decide)⟩
abbrev F := X → Nat
def plus (f g : F) : F := fun x => f x + g x
def mass (f : F) :=
  let a := fun i => f (digit i)
  ((a 0+a 1)+(a 2+a 3))+((a 4+a 5)+(a 6+a 7))

theorem linear (f g : F) : mass (plus f g) = mass f + mass g := by
  unfold mass plus
  dsimp only
  have t (a b c d : X) :
      (f a+g a+(f b+g b))+(f c+g c+(f d+g d)) =
      (f a+f b+(f c+f d))+(g a+g b+(g c+g d)) := by
    rw [Nat.add_add_add_comm (f a), Nat.add_add_add_comm (f c),
        Nat.add_add_add_comm (f a+f b)]
  rw [t, t, Nat.add_add_add_comm (_+_+_) ]

theorem spine : ∀ s : S, mass (core s) = 24 := by decide +kernel
theorem single : ∀ u : X, mass (one u) = 10 := by decide +kernel
def fine (p : P) := if p.1 = p.2.1 ∧ p.2.2 = true then 0 else 3
theorem paired : ∀ u v : X, ∀ e : Bool,
    mass (two (u,v,e)) + fine (u,v,e) ≤ 25 := by decide +kernel

def tot {α : Type} (f : α → F) : List α → F
  | [] => fun _ => 0
  | u::l => plus (tot f l) (f u)
def fees : List P → Nat
  | [] => 0
  | u::l => fees l + fine u
def cost (s : S) (a : List X) (b : List P) :=
  plus (plus (core s) (tot one a)) (tot two b)
def cap (m n : Nat) := 24 + 10*m + 25*n

theorem upper (s : S) (a : List X) (b : List P) (k : Nat)
    (h : ∀ x, k ≤ cost s a b x) :
    k*8 + fees b ≤ cap a.length b.length := by
  have A : mass (tot one a) = 10*a.length := by
    clear h
    induction a with
    | nil => rfl
    | cons u l ih =>
      change mass (plus (tot one l) (one u)) = 10*l.length + 10
      rw [linear, ih, single]
  have B : mass (tot two b) + fees b ≤ 25*b.length := by
    clear h
    induction b with
    | nil => exact Nat.le_refl 0
    | cons p l ih =>
      change mass (plus (tot two l) (two p)) + (fees l + fine p) ≤ 25*l.length + 25
      rw [linear, Nat.add_add_add_comm]
      exact Nat.add_le_add ih (paired p.1 p.2.1 p.2.2)
  have H : (k+k+(k+k))+(k+k+(k+k)) ≤ mass (cost s a b) := by
    unfold mass
    dsimp only
    apply Nat.add_le_add <;> apply Nat.add_le_add <;> apply Nat.add_le_add <;> exact h _
  have E : k*8 = (k+k+(k+k))+(k+k+(k+k)) := by
    rw [show 8 = 4+4 from rfl, Nat.mul_add, show 4 = 2+2 from rfl,
        Nat.mul_add, Nat.mul_two]
  rw [← E] at H
  apply Nat.le_trans (Nat.add_le_add_right H _)
  unfold cost cap
  rw [linear, linear, spine, A, Nat.add_assoc (24+_)]
  exact Nat.add_le_add_left B _

def code : List Nat := [
  1821401, 14033624, 131474136, 1020596952, 7343162432, 58744357952, 517785766721, 4181912789568,
  13703896, 113124056, 1051267800, 8090708697, 58745299648, 469948572376, 4318244708928, 33455302844992,
  116464344, 1065937607, 7179672920, 58752833216, 522564705624, 3759632622144, 34545958199872, 280836558099008,
  931715800, 7239953112, 65267882712, 538419174744, 3759648871104, 30077111837248, 276367661404736, 2120878196831936,
  7453760216, 67146930904, 459096497496, 4307387194712, 30077597848256, 279570313599704, 2123618599614144, 17687526337191256,
  56409512664, 537445849816, 3676027002200, 33139468229336, 276368835524288, 2141143777457856, 15399424386178392, 141500213952552280,
  477316307672, 1923680267073, 33187501398744, 240651887490752, 2210976724465344, 17973547232442048, 123195398344449368, 1132001685582159192,
  4159964928728, 33503181495000, 240763286238912, 1925241140197056, 17687605489743552, 143788395056117440, 985562954558905688, 7903162583140841152]

def get : List Nat → Nat → Nat
  | [], _ => 0
  | h::_, 0 => h
  | _::l, n+1 => get l n

def readX : Nat → Nat → List X
  | 0, _ => []
  | k+1, z => digit z :: readX k (z/8)

def twin (u : X) : P := (u,u,true)
def seed (i j : X) :=
  let z := get code (8*i.val+j.val)
  let s : S := ⟨z%8, Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 8)) (by decide)⟩
  (s, readX (5+i.val) (z/8), (readX (1+j.val) (z/8^(6+i.val))).map twin)

theorem seeds : ∀ i j : X,
    let (s,a,b) := seed i j
    a.length = 5+i.val ∧ b.length = 1+j.val ∧
    let c := cap a.length b.length
    c < c/8*8+8 ∧ ∀ x, c/8 ≤ cost s a b x := by decide +kernel

def pad {α : Type} (u : X → α) (l : List α) :=
  u (digit 7)::u (digit 6)::u (digit 5)::u (digit 4)::
  u (digit 3)::u (digit 2)::u (digit 1)::u (digit 0)::l

theorem extra {α : Type} (f : α → F) (u : X → α) (l : List α) (x : X) :
    tot f (pad u l) x = tot f l x + tot f (pad u []) x := by
  dsimp only [pad, tot, plus]
  rw [Nat.zero_add]
  repeat rw [Nat.add_assoc]

theorem rows : ∀ x : X,
    tot one (pad id []) x = 10 ∧ tot two (pad twin []) x = 25 := by decide +kernel

def Wins (m n : Nat) := ∃ (s : S) (a : List X) (b : List P) (k : Nat),
  a.length = m ∧ b.length = n ∧ cap m n < k*8+8 ∧ ∀ x, k ≤ cost s a b x

theorem step (m n : Nat) (h : Wins m n) : Wins (m+8) n ∧ Wins m (n+8) := by
  obtain ⟨s,a,b,k,ha,hb,hc,hx⟩ := h
  constructor
  · refine ⟨s,pad id a,b,k+10,congrArg (·+8) ha,hb,?_,?_⟩
    · unfold cap at *
      rw [Nat.mul_add, ← Nat.add_assoc, Nat.add_right_comm _ (10*8),
          Nat.mul_comm (k+10), Nat.mul_add 8, Nat.mul_comm 8 k, Nat.add_right_comm (k*8)]
      exact Nat.add_lt_add_right hc 80
    · intro x
      unfold cost plus
      rw [extra, (rows x).1, ← Nat.add_assoc, Nat.add_right_comm _ 10]
      exact Nat.add_le_add_right (hx x) 10
  · refine ⟨s,a,pad twin b,k+25,ha,congrArg (·+8) hb,?_,?_⟩
    · unfold cap at *
      rw [Nat.mul_add, ← Nat.add_assoc, Nat.mul_comm (k+25), Nat.mul_add 8, Nat.mul_comm 8 k, Nat.add_right_comm (k*8)]
      exact Nat.add_lt_add_right hc 200
    · intro x
      unfold cost plus
      rw [extra, (rows x).2, ← Nat.add_assoc]
      exact Nat.add_le_add_right (hx x) 25

theorem period (Q : Nat → Prop) (base : ∀ i : X, Q i.val)
    (more : ∀ k, Q k → Q (k+8)) (k : Nat) : Q k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => exact base (digit 0)
    | 1 => exact base (digit 1)
    | 2 => exact base (digit 2)
    | 3 => exact base (digit 3)
    | 4 => exact base (digit 4)
    | 5 => exact base (digit 5)
    | 6 => exact base (digit 6)
    | 7 => exact base (digit 7)
    | r+8 => exact more r (ih r (Nat.succ_le_succ (Nat.le_add_right r 7)))

theorem sharp (m n : Nat) (hm : 5 ≤ m) (hn : 1 ≤ n) : Wins m n := by
  obtain ⟨r,hr⟩ := Nat.le.dest hm
  obtain ⟨t,ht⟩ := Nat.le.dest hn
  rw [← hr, ← ht]
  refine period (fun v => Wins (5+v) (1+t)) ?_ ?_ r
  · intro i
    refine period (fun v => Wins (5+i.val) (1+v)) ?_ ?_ t
    · intro j
      have h := seeds i j
      generalize seed i j = w at h
      obtain ⟨s,a,b⟩ := w
      obtain ⟨ha,hb,hc,hx⟩ := h
      refine ⟨s,a,b,cap a.length b.length/8,ha,hb,?_,hx⟩
      rw [← ha, ← hb]
      exact hc
    · exact fun _ h => (step _ _ h).2
  · exact fun _ h => (step _ _ h).1

#print axioms upper
#print axioms seeds
#print axioms extra
#print axioms rows
#print axioms step
#print axioms period
#print axioms sharp
```