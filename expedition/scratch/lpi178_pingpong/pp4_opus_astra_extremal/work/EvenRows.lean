/- Shared basic lemmas adapted from EightRowBipartiteRamsey.lean (Wave 10). -/
import Init
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
namespace EvenRows
variable {α β : Type}
def B : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | x+1, t+1 => B x (t+1) + B x t
theorem one (x) : B x 1 = x := by induction x <;> simp [B, *]
def S (l : List α) (f : α → Nat) := (l.map f).sum
theorem add (l : List α) (f g : α → Nat) :
    S l (fun i => f i + g i) = S l f + S l g := by
  induction l <;> simp_all [S] <;> omega
theorem mul (l : List α) (f : α → Nat) (k : Nat) :
    S l (fun i => f i * k) = S l f * k := by
  induction l <;> simp_all [S, Nat.add_mul]
theorem con (l : List α) (k : Nat) : S l (fun _ => k) = l.length * k := by
  induction l <;> simp_all [S, Nat.succ_mul, Nat.add_comm]
theorem mono {l : List α} {f g : α → Nat} (h : ∀ i ∈ l, f i ≤ g i) : S l f ≤ S l g := by
  induction l <;> simp_all [S] <;> omega
theorem swap (x : List α) (y : List β) (f : α → β → Nat) :
    S x (fun i => S y (f i)) = S y (fun j => S x (fun i => f i j)) := by
  induction x with
  | nil => simp [show ∀ g : α → Nat, S [] g = 0 by intros; rfl, con]
  | cons a l ih =>
    simp only [show ∀ (b : α) L g, S (b::L) g = g b + S L g by intros; rfl, add, ih]
def P : List α → List (α × α)
  | [] => []
  | i::l => l.map (i, ·) ++ P l
def I (b : Bool) := if b then 1 else 0
theorem two (l : List α) (f : α → Bool) :
    B (S l (fun i => I (f i))) 2 = S (P l) (fun p => I (f p.1 && f p.2)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold S at *
    cases h : f a <;> simp [P, h, I, Function.comp_def, Nat.add_comm 1, B, one, List.sum_append] at *
    all_goals have hz : (l.map (fun _ => 0)).sum = 0 := by simpa [S] using con l 0
    all_goals omega
def W (x : List α) (y : List β) (f : α → β → Bool) :=
  (P y).map fun p => S x fun i => I (f i p.1 && f i p.2)
def L (x : List α) (y : List β) (f : α → β → Bool) :=
  W x y f ++ W x y (fun i j => !(f i j))
theorem smap (x : List α) (f : α → β) (g : β → Nat) :
    S (x.map f) g = S x (fun a => g (f a)) := by simp [S, Function.comp_def]
theorem app (x y : List α) (f : α → Nat) : S (x ++ y) f = S x f + S y f := by
  simp [S, List.sum_append]
theorem dual (x : List α) (y : List β) (f : α → β → Bool) :
    S (W x y f) (B · 2) = S (W y x (fun j i => f i j)) (B · 2) := by
  simp only [W, smap, two]
  rw [swap]
  simp [Bool.and_left_comm, Bool.and_comm]
def splitMin (n : Nat) := B (n/2) 2 + B (n-n/2) 2
theorem up {a b : Nat} (t) (h : a ≤ b) : B a t ≤ B b t := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => cases t <;> simp only [B] at * <;> omega
theorem tangent (a x t) : B a (t+1) + x * B a t ≤ B x (t+1) + a * B a t := by
  rcases Nat.le_total a x with h | h
  · induction h with
    | refl => exact Nat.le_refl _
    | @step b h ih => rw [Nat.succ_mul, B]; have := up t h; omega
  · induction h with
    | refl => exact Nat.le_refl _
    | @step b h ih =>
      rw [B, Nat.succ_mul]
      have w := up t (Nat.le_succ b)
      have u := Nat.mul_le_mul_left (b-x) w
      rw [Nat.sub_mul, Nat.sub_mul] at u
      have v := Nat.mul_le_mul_right (B b t) h
      have v' := Nat.mul_le_mul_right (B b.succ t) h
      omega
def over (c v : Nat) := v - c
def floorCost (a t x : Nat) := B a (t+1+1) + x * B a (t+1) + over (a+1) x * B a t
theorem support (a t x) : floorCost a t x ≤ B x (t+1+1) + a * B a (t+1) := by
  unfold floorCost over
  rcases Nat.le_total x (a+1) with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_mul, Nat.add_zero]; exact tangent a x (t+1)
  have z := tangent (a+1) x (t+1)
  rw [B, B, Nat.mul_add, Nat.mul_add, Nat.succ_mul] at z
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right (B a t) h
  omega
theorem tight {a x : Nat} (t) (h : a ≤ x ∧ x ≤ a+2) :
    floorCost a t x = B x (t+1+1) + a * B a (t+1) := by
  rcases (show x = a ∨ x = a+1 ∨ x = a+2 by omega) with rfl|rfl|rfl <;>
    simp [floorCost, over, B, Nat.succ_mul] <;> omega

theorem sharp_tangent (k a : Nat) :
    B k 2 + a*k + (k-a) ≤ B a 2 + k*k := by
  by_cases h : k ≤ a
  · have t := tangent k a 1
    rw [one, show 1+1 = (2 : Nat) by rfl] at t
    omega
  cases k with
  | zero => omega
  | succ d =>
    have t := tangent d a 1
    rw [one, show 1+1 = (2 : Nat) by rfl] at t
    rw [B, one, Nat.mul_succ, Nat.succ_mul d (d+1), Nat.mul_succ]
    rw [show 1+1 = (2 : Nat) by rfl]
    omega

theorem split_even {a b k : Nat} (h : a+b = k+k) :
    B k 2 + B k 2 ≤ B a 2 + B b 2 ∧ (B k 2 + B k 2 = B a 2 + B b 2 → a = k) := by
  have t := sharp_tangent k a
  have u := sharp_tangent k b
  have e := congrArg (· * k) h
  simp only [Nat.add_mul] at e
  omega

def wt (l : List α) (f : α → Bool) := S l fun i => I (f i)
def same (f : α → Bool) (p : α × α) := I (f p.1 == f p.2)
def massK (k : Nat) := B k 2 + B k 2
def slots (k : Nat) := B (k+k) 2 + B (k+k) 2

theorem wt_sum (l : List α) (f : α → Bool) :
    wt l f + wt l (fun i => !f i) = l.length := by
  unfold wt
  rw [← add]; simp only [show ∀ a, I a + I (!a) = 1 by decide, con, Nat.mul_one]

theorem balance {l : List α} {k : Nat} (h : l.length = k+k) (f : α → Bool) :
    massK k ≤ S (P l) (same f) ∧
      (massK k = S (P l) (same f) → wt l f = k) := by
  have e : ∀ a b, I (a == b) = I (a && b) + I (!a && !b) := by decide
  unfold same
  simp only [massK, e, add, ← two l f, ← two l (fun i => !f i)]
  exact split_even ((wt_sum l f).trans h)

theorem rigid {l : List α} {f g : α → Nat} (h : ∀ i ∈ l, f i ≤ g i)
    (e : S l f = S l g) : ∀ i ∈ l, f i = g i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ i ∈ l, f i ≤ g i := fun i hi => h i (by simp [hi])
    have u := mono hl
    change f a + S l f = g a + S l g at e
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · exact ih hl (by omega) i hi

theorem lenP (l : List α) : (P l).length = B l.length 2 := by
  induction l <;> simp [P, B, one, *] <;> omega

theorem mass (x : List α) (y : List β) (f : α → β → Bool)
    {k : Nat} (h : y.length = k+k) :
    x.length * massK k ≤ S (L x y f) id ∧
    (x.length * massK k = S (L x y f) id → ∀ i ∈ x, wt y (f i) = k) := by
  have e : ∀ a b, I (a == b) = I (a && b) + I (!a && !b) := by decide
  simp only [L, app, W, smap, id_eq]
  rw [← add, ← con]
  simp only [← add, ← e]
  rw [swap]
  have u : ∀ i ∈ x, massK k ≤ S (P y) (same (f i)) :=
    fun i _ => (balance h (f i)).1
  exact ⟨mono u, fun z i hi => (balance h (f i)).2 (rigid u z i hi)⟩

theorem bin_add (a b : Nat) : B (a+b) 2 = B a 2 + B b 2 + a*b := by
  induction b with
  | zero => simp [B]
  | succ b ih =>
    rw [Nat.add_succ, B, one, ih, B, one, Nat.mul_succ]
    rw [show 1+1 = (2 : Nat) by rfl]
    omega

def cross (f : α → Bool) (p : α × α) := I (!(f p.1 == f p.2))

theorem cross_count (l : List α) (f g : α → Bool) :
    S (P l) (fun p => I (f p.1 && f p.2) * cross g p) =
      wt l (fun i => f i && g i) * wt l (fun i => f i && !g i) := by
  let a := fun i => f i && g i
  let b := fun i => f i && !g i
  have e : wt l a + wt l b = wt l f := by
    unfold wt a b
    rw [← add]
    simp only [show ∀ u v, I (u && v) + I (u && !v) = I u by decide]
  have u := bin_add (wt l a) (wt l b)
  rw [e] at u
  have pt : ∀ w x y z, I (w && x) =
      I (w && y && (x && z)) + I (w && !y && (x && !z)) +
      I (w && x) * I (!(y == z)) := by decide
  unfold wt a b at u
  rw [two, two, two] at u
  have eq := congrArg (S (P l)) (funext fun p : α × α => pt (f p.1) (f p.2) (g p.1) (g p.2))
  simp only [add] at eq
  unfold cross wt
  dsimp only at u ⊢
  omega

theorem cut_even (l : List α) (f g : α → Bool) (h : wt l f % 2 = 1) :
    S (P l) (fun p => I (f p.1 && f p.2) * cross g p) % 2 = 0 := by
  rw [cross_count, Nat.mul_mod]
  have e : wt l (fun i => f i && g i) + wt l (fun i => f i && !g i) = wt l f := by
    unfold wt
    rw [← add]
    simp only [show ∀ u v, I (u && v) + I (u && !v) = I u by decide]
  rcases (show wt l (fun i => f i && g i) % 2 = 0 ∨
      wt l (fun i => f i && !g i) % 2 = 0 by omega) with w|w <;> simp [w]

theorem even_sum {l : List α} {f : α → Nat} (h : ∀ i ∈ l, f i % 2 = 0) :
    S l f % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have u := h a (by simp)
    have v := ih (fun i hi => h i (by simp [hi]))
    change (f a + S l f) % 2 = 0
    omega

theorem cut_odd {l : List α} {k : Nat} (g : α → Bool) (h : l.length = k+k)
    (hk : k % 2 = 1) (w : wt l g = k) :
    S (P l) (cross g) % 2 = 1 := by
  have e := cross_count l (fun _ => true) g
  simp only [Bool.true_and, show I true = 1 by decide, Nat.one_mul] at e
  have d := wt_sum l g
  have v : wt l (fun i => !g i) = k := by omega
  unfold cross
  unfold cross at e
  rw [e, v, show wt l (fun i => g i) = k from w, Nat.mul_mod, hk]

theorem incompatible {x : List α} {y : List β} (f : α → β → Bool) (g : β → Bool)
    {k m : Nat} (h : y.length = k+k) (hk : k%2 = 1) (hm : m%2 = 1)
    (c : ∀ i ∈ x, wt y (f i) = k) (w : wt y g = k)
    (e : ∀ p ∈ P y, g p.1 ≠ g p.2 → S x (fun i => I (f i p.1 && f i p.2)) = m) :
    False := by
  have d : S (P y) (fun p => S x (fun i => I (f i p.1 && f i p.2)) * cross g p) =
      S (P y) (cross g) * m := by
    rw [← mul]
    unfold S
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    by_cases u : g p.1 = g p.2
    · simp [cross, u, I]
    · rw [show (x.map (fun i => I (f i p.1 && f i p.2))).sum = m from e p hp u, Nat.mul_comm]
  simp only [← mul x] at d
  rw [swap] at d
  have z := even_sum (l := x) (fun i hi => cut_even y (f i) g (by rw [c i hi, hk]))
  rw [d, Nat.mul_mod, hm, cut_odd g h hk w] at z
  contradiction

def bump (k m : Nat) := if k % 2 = 1 ∧ m % 2 = 1 then 2 else 0

theorem oddBound (x : List α) (y : List β) (f : α → β → Bool)
    {k : Nat} (h : y.length = k+k) (hn : x.length % 2 = 1) (m : Nat) :
    x.length * massK k + massK k + bump k m ≤
      slots k * m + S (L x y f) (over m)*2 := by
  let d := fun j => S x (fun i => I (f i j))
  let g := fun j => decide (2*d j > x.length)
  let r := fun p : β × β => S x (fun i => I (f i p.1 && f i p.2))
  let b := fun p : β × β => S x (fun i => I (!f i p.1 && !f i p.2))
  let left := fun p => r p + b p + same g p
  let right := fun p => m*2 + (over m (r p) + over m (b p))*2
  have pt (p : β × β) (_ : p ∈ P y) : left p ≤ right p := by
    have eq : d p.1 + d p.2 + b p = r p + x.length := by
      have e : ∀ a b, I a + I b + I (!a && !b) = I (a && b) + 1 := by decide
      unfold d r b; simp only [← add, e]; rw [add, con, Nat.mul_one]
    simp only [left, right, same, I, g, beq_iff_eq, decide_eq_decide, over]
    split <;> omega
  have el : S (P y) left = S (L x y f) id + S (P y) (same g) := by
    unfold left r b
    simp only [add, L, app, W, smap, id_eq]
  have er : S (P y) right = slots k * m + S (L x y f) (over m)*2 := by
    unfold right r b
    simp only [add, con, mul, lenP, h, slots, L, app, W, smap, Nat.add_mul, ← Nat.mul_assoc]
    omega
  have u := mono pt
  obtain ⟨v,vc⟩ := balance h g
  obtain ⟨z,zc⟩ := mass x y f h
  unfold bump
  split
  · rename_i par
    have evenK : massK k % 2 = 0 := by unfold massK; omega
    have evenN : slots k % 2 = 0 := by unfold slots; omega
    have e1 : x.length * massK k % 2 = 0 := by rw [Nat.mul_mod, evenK]; simp
    have e2 : slots k * m % 2 = 0 := by rw [Nat.mul_mod, evenN]; simp
    by_cases he : x.length * massK k + massK k = S (P y) right
    · exfalso
      apply incompatible (x := x) f g h par.1 par.2 (zc (by omega)) (vc (by omega))
      intro p hp hg
      have q := rigid pt (by omega) p hp
      have s : same g p = 0 := by simp [same, hg, I]
      unfold left right over at q
      rw [s] at q
      change r p = m
      omega
    · omega
  · omega
#print axioms oddBound

abbrev Grid := List (Nat → Bool)
def rows (k : Nat) := List.range (k+k)
def loads (k : Nat) (x : Grid) := L x (rows k) (fun i j => i j)
def copies (k t : Nat) (x : Grid) := S (loads k x) (B · (t+1+1))

theorem size (k x) : (loads k x).length = slots k := by
  simp only [loads, rows, L, W, List.length_append, List.length_map, lenP, List.length_range, slots]

def value (k n a e t : Nat) :=
  slots k * B a (t+1+1) + (n * massK k - slots k * a)*B a (t+1) + e*B a t

def profile (k n a e : Nat) (x : Grid) := x.length == n &&
    S (loads k x) id == n * massK k && S (loads k x) (over (a+1)) == e &&
    (loads k x).all (fun i => decide (a ≤ i ∧ i ≤ a+2))

/-- At any anchor a with aN ≤ nK, choose e=0 or, for odd n,
    e=((n+1)K + bump(k,a+1) - (a+1)N)/2, with natural subtraction. -/
theorem universal (k n a e t : Nat) (ha : slots k * a ≤ n * massK k)
    (he : e = 0 ∨ (n%2 = 1 ∧ slots k * (a+1) + e*2 ≤ n * massK k + massK k + bump k (a+1)))
    (x : Grid) (hn : x.length = n) :
    value k n a e t ≤ copies k t x ∧ (profile k n a e x → copies k t x = value k n a e t) := by
  have m : x.length * massK k ≤ S (loads k x) id :=
    (mass x (rows k) (fun i j => i j) (List.length_range)).1
  rw [hn] at m
  have ex : e ≤ S (loads k x) (over (a+1)) := by
    rcases he with h|⟨ho,h⟩
    · omega
    have u := oddBound x (rows k) (fun i j => i j) (k := k) List.length_range
      (by omega) (a+1)
    rw [hn] at u
    unfold loads
    omega
  have q := mono (l := loads k x) fun i _ => support a t i
  unfold floorCost at q
  simp only [add, con, mul, size, ← Nat.mul_assoc] at q
  unfold id at m
  have g := Nat.mul_le_mul_right (B a (t+1)) m
  have j := Nat.mul_le_mul_right (B a t) ex
  have v := Nat.mul_le_mul_right (B a (t+1)) ha
  unfold value copies
  simp only [Nat.sub_mul]
  constructor
  · omega
  intro h
  simp only [profile, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  have u := mono (l := loads k x) fun i hi => Nat.le_of_eq (tight t (h.2 i hi)).symm
  unfold floorCost at u
  simp only [add, con, mul, size, ← Nat.mul_assoc] at u
  have r := h.1.1.2
  unfold id at r
  rw [r, h.1.2] at u
  omega

theorem shift {k d : Nat} {y : Grid} (x : Grid) (z : (loads k y).all (fun i => i == d)) :
    loads k (y ++ x) = (loads k x).map (d+·) := by
  simp only [loads, L, W, List.map_append, List.map_map, Function.comp_def, app]
  have cat {a b c d : List Nat} (h : a = c) (g : b = d) : a ++ b = c ++ d := by rw [h,g]
  apply cat
  all_goals
    apply List.map_congr_left
    intro p hp
    apply congrArg (· + _)
    apply eq_of_beq
    apply List.all_eq_true.mp z
    simp only [loads, L, W, List.mem_append, List.mem_map]
  · exact .inl ⟨p,hp,rfl⟩
  · exact .inr ⟨p,hp,rfl⟩

theorem extend {k n a e d r : Nat} {y x : Grid} (h : profile k n a e x)
    (l : y.length = r) (z : (loads k y).all (fun i => i == d))
    (u : slots k * d = r * massK k) :
    profile k (r+n) (d+a) e (y++x) := by
  simp only [profile, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h ⊢
  rw [List.length_append, l, h.1.1.1, shift x z, smap, smap]
  have t : ∀ i, over (d + a + 1) (d+i) = over (a+1) i := by
    intro i; unfold over; omega
  simp only [id_eq, t, h.1.2]
  rw [add (loads k x) (fun _ => d) (fun i => i), con, size, u, Nat.add_mul]
  have m := h.1.1.2
  unfold id at m
  refine ⟨⟨⟨trivial, by omega⟩, trivial⟩, ?_⟩
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  have := h.2 j hj; omega

#print axioms universal
#print axioms extend
end EvenRows
