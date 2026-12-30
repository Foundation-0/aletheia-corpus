import Hubbard.Check

/-!
# Soundness of the elementary checker steps

`Good c X` says: if the continuation `c` accepts an accumulator that represents the number `A`, then `Q (A + X)` holds.
Every program that accounts for a further contribution `V` turns `Good c X` into `Good _ (V + X)`.
-/

namespace Hubbard
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

theorem force_eq {β : Type} (x : Nat) (f : Nat → β) : force x f = f x := by cases x <;> rfl
theorem forceInt_eq {β : Type} (x : Int) (f : Int → β) : forceInt x f = f x := by
  cases x with
  | ofNat m => exact force_eq m fun m => f (Int.ofNat m)
  | negSucc m => exact force_eq m fun m => f (Int.negSucc m)
theorem bif_eq {β : Type} (b : Bool) (x y : β) : bif' b x y = if b = true then x else y := by cases b <;> rfl
theorem bif_and {b x : Bool} (h : bif' b x false = true) : b = true ∧ x = true := by cases b with | false => cases h | true => exact ⟨rfl, h⟩

theorem all'_mem {α : Type} {l : List α} {f : α → Bool} (h : all' l f = true) : ∀ x ∈ l, f x = true := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a l ih =>
    have h' := bif_and (show bif' (f a) (all' l f) false = true from h)
    intro x hx
    cases hx with
    | head => exact h'.1
    | tail _ hx => exact ih h'.2 x hx

theorem revK_eq (l : PL) : revK l = rev l := by
  induction l with
  | nil => rfl
  | cons p l ih => show (p.2, p.1) :: revK l = _; rw [ih]; rfl

theorem ins_perm (p : Nat × Nat) (l : PL) : (ins p l).Perm (p :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons q t ih =>
    show (bif' (le2 p q) (p :: q :: t) (q :: ins p t)).Perm _
    rw [bif_eq]; split
    · exact List.Perm.refl _
    · exact (List.Perm.cons q ih).trans (List.Perm.swap p q t)

theorem mrg_perm (acc D : PL) : (mrg acc D).Perm (acc ++ D) := by
  induction acc with
  | nil => exact List.Perm.refl _
  | cons p acc ih => exact (ins_perm p (mrg acc D)).trans (List.Perm.cons p ih)

theorem rapp_eq (pre t : PL) : rapp pre t = pre.reverse ++ t := by
  induction pre generalizing t with
  | nil => rfl
  | cons a pre ih => show rapp pre (a :: t) = _; rw [ih]; simp

/-! ### Site codes -/

theorem st_beq (a b : Nat) : seq (st a) (st b) = Nat.beq a b := by
  rw [Bool.eq_iff_iff, Nat.beq_eq]
  unfold seq st
  simp only [decide_eq_true_eq, Prod.mk.injEq]
  omega

theorem st_add {a t : Nat} (h : a % 64 + t % 64 < 64) : st (a + t) = shift (((t % 64 : Nat) : Int), ((t / 64 : Nat) : Int)) (st a) := by
  unfold st shift
  simp only [Prod.mk.injEq]
  omega

/-- the `p` pairs stored in `N` -/
def dpl : Nat → Nat → PL
  | 0, _ => []
  | p + 1, N => (N % 4096, (N >>> 12) % 4096) :: dpl p (N >>> 24)

theorem dpl_length (p N : Nat) : (dpl p N).length = p := by
  induction p generalizing N with
  | zero => rfl
  | succ p ih => simp [dpl, ih]

theorem cmp_sound (t : Nat) (d : PL) : ∀ p N, cmp t d p N = true → d = (dpl p N).map (fun q => (q.1 + t, q.2 + t)) := by
  induction d with
  | nil =>
    intro p N h
    have : p = 0 := Nat.eq_of_beq_eq_true h
    subst this; rfl
  | cons q d ih =>
    intro p N h
    cases p with
    | zero => cases h
    | succ p =>
      have h1 := bif_and (show bif' (Nat.beq q.1 (Nat.add (Nat.mod N 4096) t)) (bif' (Nat.beq q.2 (Nat.add (Nat.mod (Nat.shiftRight N 12) 4096) t))
        (force (Nat.shiftRight N 24) (cmp t d p)) false) false = true from h)
      have h2 := bif_and h1.2
      have h3 := h2.2
      rw [force_eq] at h3
      have e1 := Nat.eq_of_beq_eq_true h1.1
      have e2 := Nat.eq_of_beq_eq_true h2.1
      have e3 := ih p _ h3
      show q :: d = (N % 4096 + t, (N >>> 12) % 4096 + t) :: (dpl p (N >>> 24)).map _
      rw [← show d = (dpl p (N >>> 24)).map (fun q => (q.1 + t, q.2 + t)) from e3]
      congr 1
      exact Prod.ext e1 e2

theorem dpl_ok (p : Nat) : ∀ N, (∀ k < 2 * p, (N >>> (12 * k)) % 64 ≤ 48) → ∀ q ∈ dpl p N, q.1 % 64 ≤ 48 ∧ q.2 % 64 ≤ 48 := by
  induction p with
  | zero => intro N _ q hq; cases hq
  | succ p ih =>
    intro N h q hq
    cases hq with
    | head =>
      have h0 := h 0 (by omega)
      have h1 := h 1 (by omega)
      simp at h0 h1 ⊢
      omega
    | tail _ hq =>
      refine ih (N >>> 24) (fun k hk => ?_) q hq
      have := h (k + 2) (by omega)
      rw [← Nat.shiftRight_add]
      rwa [show 24 + 12 * k = 12 * (k + 2) by omega]

/-- pairs of the stored class `i` -/
def cls (tab i : Nat) : PL := dpl (fld tab i % 8) (fld tab i >>> 8)

theorem fld_eq (tab i : Nat) : fld tab i = (tab >>> (128 * i)) % 2 ^ 128 := rfl

theorem tabOk_sound (n : Nat) : ∀ T, tabOk n T = true → ∀ i < n, ∀ q ∈ cls T i, q.1 % 64 ≤ 48 ∧ q.2 % 64 ≤ 48 := by
  induction n with
  | zero => intro T _ i hi; omega
  | succ n ih =>
    intro T h i hi
    have h' : force (Nat.shiftRight (Nat.mod T 0x100000000000000000000000000000000) 8) (fun F =>
      bif' (all' [0, 12, 24, 36, 48, 60, 72, 84, 96, 108, 120, 132, 144, 156] (fun s => Nat.ble (Nat.mod (Nat.shiftRight F s) 64) 48))
        (force (Nat.shiftRight T 128) (tabOk n)) false) = true := h
    rw [force_eq] at h'
    have h1 := bif_and h'
    cases i with
    | zero =>
      have e : fld T 0 = T % 2 ^ 128 := by rw [fld_eq]; simp
      unfold cls
      rw [e]
      refine dpl_ok _ _ (fun k hk => ?_)
      have hk7 : k < 14 := by omega
      have m := all'_mem h1.1 (12 * k) (by
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
      exact Nat.le_of_ble_eq_true m
    | succ i =>
      have h2 := h1.2
      rw [force_eq] at h2
      have := ih _ h2 i (by omega)
      have e : cls T (i + 1) = cls (T >>> 128) i := by
        unfold cls
        have : fld T (i + 1) = fld (T >>> 128) i := by
          rw [fld_eq, fld_eq, ← Nat.shiftRight_add, show 128 + 128 * i = 128 * (i + 1) by omega]
        rw [this]
      rw [e]; exact this

/-! ### Packed accumulators -/

/-- `∑_{i<n} 2^(128 i) p i` -/
def pk : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, p => p 0 + 2 ^ 128 * pk n (fun i => p (i + 1))
def sm : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, p => p 0 + sm n (fun i => p (i + 1))
/-- add `m` to entry `i` -/
def upd (p : Nat → Nat) (i m : Nat) : Nat → Nat := fun j => if j = i then p j + m else p j

theorem upd_zero_succ (p : Nat → Nat) (m : Nat) : (fun i => upd p 0 m (i + 1)) = fun i => p (i + 1) := by funext i; simp [upd]
theorem upd_succ_succ (p : Nat → Nat) (k m : Nat) : (fun i => upd p (k + 1) m (i + 1)) = upd (fun i => p (i + 1)) k m := by funext i; simp [upd]

theorem pk_upd (n : Nat) : ∀ (p : Nat → Nat) (i m : Nat), i < n → pk n (upd p i m) = pk n p + m <<< (128 * i) := by
  induction n with
  | zero => intro p i m h; omega
  | succ n ih =>
    intro p i m h
    cases i with
    | zero => simp only [pk, upd_zero_succ]; simp [upd]; omega
    | succ i =>
      simp only [pk, upd_succ_succ]
      rw [ih _ i m (by omega), show upd p (i + 1) m 0 = p 0 by simp [upd]]
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, show 128 * (i + 1) = 128 + 128 * i by omega, Nat.pow_add, Nat.mul_add]
      rw [Nat.mul_left_comm m]; omega

theorem sm_upd (n : Nat) : ∀ (p : Nat → Nat) (i m : Nat), i < n → sm n (upd p i m) = sm n p + m := by
  induction n with
  | zero => intro p i m h; omega
  | succ n ih =>
    intro p i m h
    cases i with
    | zero => simp only [sm, upd_zero_succ]; simp [upd]; omega
    | succ i =>
      simp only [sm, upd_succ_succ]
      rw [ih _ i m (by omega), show upd p (i + 1) m 0 = p 0 by simp [upd]]; omega

section Good
variable {A : Type} [Ring A] {M : CAR A} {K : Type} [CommRing K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
  [OrderedRing K] (S : State M K)

/-- `∑_{i<n} f i` -/
def ks : Nat → (Nat → K) → K
  | 0, _ => 0
  | n + 1, f => f 0 + ks n (fun i => f (i + 1))

/-- the number represented by a pair of accumulators, for class values `v` -/
def num (v : Nat → K) (nc : Nat) (p n : Nat → Nat) : K := ks nc (fun i => ((p i : K) - (n i : K)) * v i)

theorem num_updP (nc : Nat) : ∀ (v : Nat → K) (p n : Nat → Nat) (i m : Nat), i < nc → num v nc (upd p i m) n = num v nc p n + (m : K) * v i := by
  induction nc with
  | zero => intro v p n i m h; omega
  | succ nc ih =>
    intro v p n i m h
    unfold num at ih ⊢
    cases i with
    | zero =>
      simp only [ks]
      simp only [upd, ite_true, Semiring.natCast_add]
      grind
    | succ i =>
      simp only [ks]
      have := ih (fun i => v (i + 1)) (fun i => p (i + 1)) (fun i => n (i + 1)) i m (by omega)
      rw [← upd_succ_succ] at this
      rw [this, show upd p (i + 1) m 0 = p 0 by simp [upd]]; grind

theorem num_updN (nc : Nat) : ∀ (v : Nat → K) (p n : Nat → Nat) (i m : Nat), i < nc → num v nc p (upd n i m) = num v nc p n - (m : K) * v i := by
  induction nc with
  | zero => intro v p n i m h; omega
  | succ nc ih =>
    intro v p n i m h
    unfold num at ih ⊢
    cases i with
    | zero =>
      simp only [ks]
      simp only [upd, ite_true, Semiring.natCast_add]
      grind
    | succ i =>
      simp only [ks]
      have := ih (fun i => v (i + 1)) (fun i => p (i + 1)) (fun i => n (i + 1)) i m (by omega)
      rw [← upd_succ_succ] at this
      rw [this, show upd n (i + 1) m 0 = n 0 by simp [upd]]; grind

/-- averaged moment of a coded pair list -/
def val (d : PL) : K := S.wb (onP st d)
/-- the value of class `i` -/
def cv (tab i : Nat) : K := val S (cls tab i)

theorem val_perm {d d' : PL} (h : d.Perm d') : val S d = val S d' := S.wb_perm (h.map _)

/-- `(P, N)` represents the number `a` and has weight at most `T` -/
def Acc (tab nc P N T : Nat) (a : K) : Prop :=
  ∃ p n : Nat → Nat, P = pk nc p ∧ N = pk nc n ∧ sm nc p + sm nc n ≤ T ∧ a = num (cv S tab) nc p n

def Good (tab nc : Nat) (Q : K → Prop) (c : Cont) (X : K) : Prop :=
  ∀ h P N T a, Acc S tab nc P N T a → c h P N T = true → Q (a + X)

variable {S} {tab nc : Nat} {Q : K → Prop}

theorem Good.congr {c : Cont} {X Y : K} (h : Good S tab nc Q c X) (e : X = Y) : Good S tab nc Q c Y := e ▸ h

theorem cmp_val (ti : TransInv S) (ht : tabOk nc tab = true) {i t : Nat} (hi : i < nc) (h15 : t % 64 ≤ 15) {d : PL}
    (h : cmp t d (fld tab i % 8) (fld tab i >>> 8) = true) : val S d = cv S tab i := by
  have e := cmp_sound t d _ _ h
  have ok := tabOk_sound nc tab ht i hi
  have e2 : onP st d = onP (shift (((t % 64 : Nat) : Int), ((t / 64 : Nat) : Int))) (onP st (cls tab i)) := by
    rw [e]
    show List.map _ (List.map _ (cls tab i)) = List.map _ (List.map _ (cls tab i))
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro q hq
    have := ok q hq
    simp only [Function.comp]
    rw [st_add (by omega), st_add (by omega)]
  unfold val cv val
  rw [e2, S.wb_shift ti]

theorem step_good (ti : TransInv S) (ht : tabOk nc tab = true) (W : Int) (d : PL) {c : Cont} {X : K} (hc : Good S tab nc Q c X) :
    Good S tab nc Q (step tab nc W d c) ((W : K) * val S d + X) := by
  intro h P N T a hA hr
  unfold step at hr
  simp only [force_eq] at hr
  have h1 := bif_and hr
  have h2 := bif_and h1.2
  have h3 := h2.2
  have hi : Nat.mod h 16384 < nc := Nat.le_of_ble_eq_true h1.1
  have h15 : (Nat.land (Nat.shiftRight h 14) 975) % 64 ≤ 15 := by
    have := Nat.and_mod_two_pow (a := Nat.shiftRight h 14) (b := 975) (n := 6)
    show ((Nat.shiftRight h 14) &&& 975) % 2 ^ 6 ≤ 15
    rw [this]; exact Nat.and_le_right
  have v := cmp_val ti ht hi h15 h2.1
  rw [v]
  obtain ⟨p, n, hP, hN, hS, ha⟩ := hA
  generalize Nat.mod h 16384 = i at *
  cases W with
  | ofNat m =>
    have hA' : Acc S tab nc (Nat.add P (Nat.shiftLeft m (Nat.mul 128 i))) N (Nat.add T m) (a + (m : K) * cv S tab i) := by
      refine ⟨upd p i m, n, ?_, hN, ?_, ?_⟩
      · rw [pk_upd nc p i m hi, hP]; rfl
      · rw [sm_upd nc p i m hi]; show _ ≤ T + m; omega
      · rw [num_updP nc _ p n i m hi, ha]
    have := hc _ _ _ _ _ hA' h3
    rw [show ((Int.ofNat m : Int) : K) = (m : K) from Ring.intCast_natCast m]
    rwa [show a + ((m : K) * cv S tab i + X) = a + (m : K) * cv S tab i + X by grind]
  | negSucc m =>
    have hA' : Acc S tab nc P (Nat.add N (Nat.shiftLeft (Nat.succ m) (Nat.mul 128 i))) (Nat.add T (Nat.succ m)) (a - ((m + 1 : Nat) : K) * cv S tab i) := by
      refine ⟨p, upd n i (m + 1), hP, ?_, ?_, ?_⟩
      · rw [pk_upd nc n i _ hi, hN]; rfl
      · rw [sm_upd nc n i _ hi]; show _ ≤ T + (m + 1); omega
      · rw [num_updN nc _ p n i _ hi, ha]
    have := hc _ _ _ _ _ hA' h3
    rw [show Int.negSucc m = -((m + 1 : Nat) : Int) from rfl, Ring.intCast_neg, Ring.intCast_natCast]
    rwa [show a + (-((m + 1 : Nat) : K) * cv S tab i + X) = a - ((m + 1 : Nat) : K) * cv S tab i + X by grind]

/-! ### Walking over products -/

theorem contrF_good (j : Nat) (g : PL → Nat → Cont → Cont) (G : PL → Nat → K)
    (hg : ∀ r l c X, Good S tab nc Q c X → Good S tab nc Q (g r l c) (G r l + X)) (D : PL) :
    ∀ (pre : PL) (c : Cont) (X : K), Good S tab nc Q c X →
      Good S tab nc Q (contrF j g D pre c) (lsum (contr Nat.beq j D) (fun r => G (pre.reverse ++ r.1) r.2) + X) := by
  induction D with
  | nil => intro pre c X hc; exact hc.congr (by simp [contr]; grind)
  | cons q t ih =>
    intro pre c X hc
    have h := ih (q :: pre) c X hc
    have e : lsum (contr Nat.beq j t) (fun r => G ((q :: pre).reverse ++ r.1) r.2)
        = lsum (contr Nat.beq j t) (fun r => G (pre.reverse ++ (q :: r.1)) r.2) := by
      apply lsum_congr; intro r _; simp
    rw [e] at h
    show Good S tab nc Q (fun h P N T => bif' (Nat.beq j q.1) (g (rapp pre t) q.2 (contrF j g t (q :: pre) c)) (contrF j g t (q :: pre) c) h P N T) _
    simp only [contr, lsum_append, lsum_map]
    by_cases hb : Nat.beq j q.1 = true
    · have h2 := hg (rapp pre t) q.2 _ _ h
      rw [rapp_eq] at h2
      simp only [hb]
      rw [rapp_eq]
      exact h2.congr (by simp; grind)
    · have hb' : Nat.beq j q.1 = false := Bool.eq_false_iff.mpr hb
      simp only [hb']
      exact h.congr (by simp; grind)

theorem mulF_good (s : PL → Cont → Cont) (F : PL → K) (hs : ∀ d c X, Good S tab nc Q c X → Good S tab nc Q (s d c) (F d + X))
    (hF : ∀ d d' : PL, d.Perm d' → F d = F d') (D : PL) :
    ∀ (D' acc : PL) (c : Cont) (X : K), Good S tab nc Q c X →
      Good S tab nc Q (mulF s D D' acc c) (lsum (mul Nat.beq D D') (fun d => F (acc ++ d)) + X) := by
  induction D with
  | nil =>
    intro D' acc c X hc
    exact (hs (mrg acc D') c X hc).congr (by simp only [mul, lsum_cons, lsum_nil]; rw [hF _ _ (mrg_perm acc D')]; grind)
  | cons p D ih =>
    intro D' acc c X hc
    have h1 := contrF_good p.2 (fun r l c' => mulF s D r ((p.1, l) :: acc) c') (fun r l => lsum (mul Nat.beq D r) (fun d => F (((p.1, l) :: acc) ++ d)))
      (fun r l c X hc => ih r ((p.1, l) :: acc) c X hc) D' [] c X hc
    have h2 := ih D' (p :: acc) _ _ h1
    refine Good.congr h2 ?_
    simp only [mul, lsum_append, lsum_map, lsum_flatMap, List.reverse_nil, List.nil_append]
    have sw : ∀ (q : Nat × Nat) (d : PL), F ((q :: acc) ++ d) = F (acc ++ q :: d) := by
      intro q d; exact hF _ _ (List.perm_middle.symm)
    simp only [sw]; grind

/-- moments of a product of two coded operators -/
theorem lsum_mul_val (z B : PL) : lsum (mul Nat.beq z B) (val S)
    = lsum (List.range 8) (fun g => S.w (M.E (onP (act g) (onP st z)) * M.E (onP (act g) (onP st B)))) := by
  have hst : ∀ g x y, seq (act g (st x)) (act g (st y)) = Nat.beq x y := by
    intro g x y; rw [← st_beq]; unfold seq; simp [act_inj]
  have e : ∀ g, S.w (M.E (onP (act g) (onP st z)) * M.E (onP (act g) (onP st B)))
      = lsum (mul Nat.beq z B) (fun d => S.w (M.E (onP (act g) (onP st d)))) := by
    intro g
    rw [State.onP_onP, State.onP_onP, M.E_mul, mul_map Nat.beq seq (fun x => act g (st x)) (hst g), lsum_map, S.lsum]
    apply lsum_congr; intro d _; rw [State.onP_onP]
  simp only [e]
  rw [lsum_swap]; rfl

theorem lsum_mul_perm {z z' : PL} (h : z.Perm z') (B : PL) : lsum (mul Nat.beq z B) (val S) = lsum (mul Nat.beq z' B) (val S) := by
  rw [lsum_mul_val, lsum_mul_val]
  apply lsum_congr; intro g _
  rw [M.E_perm (show (onP (act g) (onP st z)).Perm (onP (act g) (onP st z')) from (h.map _).map _)]

theorem prodF_good (ti : TransInv S) (ht : tabOk nc tab = true) (sec : Bool) (W : Int) (x y : Seed Nat) {c : Cont} {X : K} (hc : Good S tab nc Q c X) :
    Good S tab nc Q (prodF tab nc sec W x y c) ((W : K) * S.Yb sec (onS st x) (onS st y) + X) := by
  have hY : S.Yb sec (onS st x) (onS st y) = lsum (prod Nat.beq sec x y) (fun t => (t.1 : K) * val S t.2) := by
    rw [S.Yb_eq, prod_map Nat.beq seq st st_beq, lsum_map]; rfl
  rw [hY]
  have hstep : ∀ W : Int, ∀ d c X, Good S tab nc Q c X → Good S tab nc Q (step tab nc W d c) ((W : K) * val S d + X) :=
    fun W d c X hc => step_good ti ht W d hc
  have hp : ∀ W : Int, ∀ d d' : PL, d.Perm d' → (W : K) * val S d = (W : K) * val S d' := fun W d d' h => by rw [val_perm S h]
  cases sec with
  | false =>
    have h := mulF_good (step tab nc W) (fun d => (W : K) * val S d) (hstep W) (hp W) (revK x.1) y.1 [(x.2, y.2)] c X hc
    show Good S tab nc Q (mulF (step tab nc W) (revK x.1) y.1 [(x.2, y.2)] c) _
    refine h.congr ?_
    rw [revK_eq, lsum_mul_left]
    simp only [prod, Bool.false_eq_true, ite_false, lsum_map]
    have one : ((1 : Int) : K) = 1 := Ring.intCast_one
    congr 2
    apply lsum_congr; intro d _; rw [one]; show val S ((x.2, y.2) :: d) = _; grind
  | true =>
    have inner : Good S tab nc Q (forceInt (Int.neg W) fun Wm => mulF (fun z c' => mulF (step tab nc Wm) z (revK y.1) [] c') x.1 [(y.2, x.2)] [] c)
        ((W : K) * lsum ((mul Nat.beq x.1 [(y.2, x.2)]).flatMap (fun z => (mul Nat.beq z (rev y.1)).map (fun d => ((-1 : Int), d)))) (fun t => (t.1 : K) * val S t.2) + X) := by
      rw [forceInt_eq]
      have h := mulF_good (fun z c' => mulF (step tab nc (Int.neg W)) z (revK y.1) [] c')
        (fun z => lsum (mul Nat.beq z (revK y.1)) (fun d => ((Int.neg W : Int) : K) * val S ([] ++ d)))
        (fun z c X hc => mulF_good (step tab nc (Int.neg W)) (fun d => ((Int.neg W : Int) : K) * val S d) (hstep _) (hp _) z (revK y.1) [] c X hc)
        (fun z z' hz => by
          simp only [List.nil_append, lsum_mul_left]
          rw [lsum_mul_perm hz]) x.1 [(y.2, x.2)] [] c X hc
      refine h.congr ?_
      simp only [List.nil_append, lsum_mul_left, lsum_flatMap, lsum_map, revK_eq]
      rw [show ((Int.neg W : Int) : K) = -(W : K) from Ring.intCast_neg W, show ((-1 : Int) : K) = -1 from Ring.intCast_neg_one]
      grind
    by_cases hb : Nat.beq x.2 y.2 = true
    · have h := mulF_good (step tab nc (Int.mul 2 W)) (fun d => ((Int.mul 2 W : Int) : K) * val S d) (hstep _) (hp _) x.1 (revK y.1) [] _ _ inner
      show Good S tab nc Q (bif' (Nat.beq x.2 y.2) _ _) _
      rw [hb]
      show Good S tab nc Q (forceInt (Int.mul 2 W) fun W2 => mulF (step tab nc W2) x.1 (revK y.1) [] _) _
      rw [forceInt_eq]
      refine h.congr ?_
      simp only [prod, hb, ite_true, lsum_append, lsum_map, List.nil_append, lsum_mul_left, revK_eq]
      rw [show ((Int.mul 2 W : Int) : K) = ((2 : Int) : K) * (W : K) from Ring.intCast_mul 2 W]
      grind
    · have hb' : Nat.beq x.2 y.2 = false := Bool.eq_false_iff.mpr hb
      show Good S tab nc Q (bif' (Nat.beq x.2 y.2) _ _) _
      rw [hb']
      refine Good.congr inner ?_
      simp only [prod, hb', ite_true, Bool.false_eq_true, ite_false, List.nil_append]

end Good
end Hubbard
