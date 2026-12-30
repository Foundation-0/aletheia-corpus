import Door29.Torus
import Door29.Weyl

/-! # Evaluation of the root product on q-nilpotent elements -/
namespace Door21.Torus

open Lean.Grind Semiring CommSemiring
open AddCommMonoid (zero_add add_left_comm)
open Packing
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] {n q : Nat}

/-- Evaluate a monomial with exponent vector a at the indicated coordinates. -/
def mon : List Nat → List R → R
  | a :: as, x :: xs => x ^ a * mon as xs
  | _, _ => 1

def form (r : List Nat) (xs : List R) := (List.zipWith (fun c y => Nat.cast c * y) r xs).sum

def value (xs : List R) (ts : List Term) : R :=
  (ts.map (fun t => Nat.cast t.2 * mon t.1 xs)).sum

theorem eval_sum_append (a b : List R) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp [zero_add]
  | cons x a ih => simp only [List.cons_append, List.sum_cons, ih, add_assoc]

theorem mon_trivial (n : Nat) (xs : List R) : mon (List.replicate n 0) xs = 1 := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih => cases xs <;> simp [List.replicate_succ, mon, ih, pow_zero, one_mul]

theorem mon_add (a b : List Nat) (xs : List R) (he : a.length = b.length) :
    mon (List.zipWith (· + ·) a b) xs = mon a xs * mon b xs := by
  induction a generalizing b xs with
  | nil => cases b <;> cases xs <;> simp [mon, one_mul] at *
  | cons u a ih =>
    cases b with
    | nil => simp at he
    | cons v b =>
      cases xs with
      | nil => simp [mon, one_mul]
      | cons x xs =>
        rw [List.zipWith_cons_cons, mon, mon, mon, ih _ _ (by simpa using he), pow_add]
        simp only [mul_assoc, mul_left_comm]

theorem value_linear (r : List Nat) (xs : List R) (he : r.length = xs.length) :
    value xs (Packing.linear r) = form r xs := by
  induction r generalizing xs with
  | nil => simp [value, form, Packing.linear]
  | cons a r ih =>
    cases xs with
    | nil => simp at he
    | cons x xs =>
      have ht := ih xs (by simpa using he)
      simp only [Packing.linear, value, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
        mon, pow_zero, pow_one, one_mul, mon_trivial, mul_one]
      change Nat.cast a * x + value xs (Packing.linear r) = _
      rw [ht]
      rfl

theorem value_mul (xs : List R) (t : Term) (us : List Term)
    (hl : ∀ u ∈ us, t.1.length = u.1.length) :
    value xs (us.map (mulTerm t)) = Nat.cast t.2 * mon t.1 xs * value xs us := by
  induction us with
  | nil => simp [value, mul_zero]
  | cons u us ih =>
    rw [List.map_cons]
    change Nat.cast (t.2 * u.2) * mon (List.zipWith (· + ·) t.1 u.1) xs +
      value xs (us.map (mulTerm t)) =
      Nat.cast t.2 * mon t.1 xs * (Nat.cast u.2 * mon u.1 xs + value xs us)
    rw [ih (fun v hv => hl v (List.mem_cons.mpr (.inr hv))),
      mon_add _ _ _ (hl u (by simp)), left_distrib]
    have e : (Nat.cast (t.2 * u.2) : R) = Nat.cast t.2 * Nat.cast u.2 := natCast_mul _ _
    rw [e]
    simp only [mul_assoc, mul_left_comm]

theorem value_convolve (xs : List R) (ts us : List Term)
    (hl : ∀ t ∈ ts, ∀ u ∈ us, t.1.length = u.1.length) :
    value xs (convolve ts us) = value xs ts * value xs us := by
  induction ts with
  | nil => simp [convolve, value, zero_mul]
  | cons t ts ih =>
    rw [convolve, List.flatMap_cons, value, List.map_append, eval_sum_append]
    change value xs (us.map (mulTerm t)) + value xs (convolve ts us) =
      (Nat.cast t.2 * mon t.1 xs + value xs ts) * value xs us
    rw [value_mul _ _ _ (hl t (by simp)),
      ih (fun v hv => hl v (List.mem_cons.mpr (.inr hv))), right_distrib]

theorem value_expand (rs : List (List Nat)) (xs : List R)
    (hx : xs.length = n) (hrs : ∀ r ∈ rs, r.length = n) :
    value xs (expand n rs) = (rs.map (fun r => form r xs)).prod := by
  induction rs with
  | nil => simp [value, expand, mon_trivial, natCast_one, add_zero, one_mul]
  | cons r rs ih =>
    have hr := hrs r (by simp)
    have htail : ∀ s ∈ rs, s.length = n :=
      fun s hs => hrs s (List.mem_cons.mpr (.inr hs))
    rw [expand, value_convolve, ih htail, value_linear _ _ (hr.trans hx.symm)]
    · rfl
    · intro t ht u hu
      exact (linear_shape r t ht).1.trans (hr.trans (expand_shape rs n htail u hu).1.symm)

theorem form_ofFn (r : List Nat) (x : Fin n → R) (he : r.length = n) :
    form r (List.ofFn x) = Torus.linear x r := by
  induction n generalizing r with
  | zero =>
    have h : r = [] := List.eq_nil_of_length_eq_zero he
    simp [h, form, Torus.linear]
  | succ n ih =>
    cases r with
    | nil => simp at he
    | cons c r =>
      have ht := ih r (fun i => x i.succ) (by simpa using he)
      rw [List.ofFn_succ, form, List.zipWith_cons_cons, List.sum_cons]
      change Nat.cast c * x 0 + form r _ = _
      rw [ht, Torus.linear, Torus.linear, List.finRange_succ, List.map_cons, List.map_map,
        List.sum_cons]
      simp only [parse, Fin.val_zero, List.getElem?_cons_zero, Option.getD_some,
        Ring.intCast_natCast, Function.comp_def, Fin.val_succ, List.getElem?_cons_succ]

theorem support_list (as : List (List Nat)) :
    ∃ l : List (List Nat), l.Nodup ∧ ∀ a, a ∈ l ↔ a ∈ as := by
  induction as with
  | nil => exact ⟨[], by simp⟩
  | cons a as ih =>
    obtain ⟨l, hd, he⟩ := ih
    by_cases hm : a ∈ l
    · refine ⟨l, hd, fun b => ?_⟩
      rw [List.mem_cons, ← he]
      exact ⟨Or.inr, fun h => h.elim (fun eq => eq.symm ▸ hm) id⟩
    · exact ⟨a :: l, List.nodup_cons.mpr ⟨hm, hd⟩, fun b => by simp only [List.mem_cons, he]⟩

theorem eval_sum_zero {α : Type} (l : List α) (f : α → R)
    (h : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, h a (by simp), zero_add]
    exact ih (fun b hb => h b (List.mem_cons.mpr (.inr hb)))

theorem eval_sum_add {α : Type} (l : List α) (f g : α → R) :
    (l.map (fun i => f i + g i)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp [add_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, add_assoc]
    rw [add_left_comm (g a)]

theorem eval_single (xs : List R) (l : List (List Nat)) (t : Term)
    (hd : l.Nodup) (hm : t.1 ∈ l) :
    (l.map (fun a => Nat.cast (if t.1 = a then t.2 else 0) * mon a xs)).sum =
      Nat.cast t.2 * mon t.1 xs := by
  induction l with
  | nil => simp at hm
  | cons a l ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hd
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hm with he | hr
    · subst a
      rw [ite_eq_left rfl, eval_sum_zero, add_zero]
      intro b hb
      have hne : t.1 ≠ b := fun h => hn (h.symm ▸ hb)
      rw [ite_eq_right hne, natCast_zero, zero_mul]
    · have hne : t.1 ≠ a := fun h => hn (h ▸ hr)
      rw [ite_eq_right hne, natCast_zero, zero_mul, zero_add, ih ht hr]

theorem regroup (xs : List R) (ts : List Term) (l : List (List Nat))
    (hd : l.Nodup) (hm : ∀ t ∈ ts, t.1 ∈ l) :
    value xs ts = (l.map (fun a => Nat.cast (coeff a ts) * mon a xs)).sum := by
  induction ts with
  | nil =>
    change 0 = _
    symm
    apply eval_sum_zero
    intro a _
    change Nat.cast 0 * mon a xs = 0
    rw [natCast_zero, zero_mul]
  | cons t ts ih =>
    have e (a : List Nat) : (Nat.cast (coeff a (t::ts)) : R) =
        Nat.cast (if t.1 = a then t.2 else 0) + Nat.cast (coeff a ts) := natCast_add _ _
    change Nat.cast t.2 * mon t.1 xs + value xs ts = _
    simp only [e, right_distrib, eval_sum_add]
    rw [eval_single xs l t hd (hm t (by simp)),
      ih (fun u hu => hm u (List.mem_cons.mpr (.inr hu)))]

theorem mon_vanish (xs : List R) (a : List Nat) (he : a.length = xs.length)
    (hx : ∀ x ∈ xs, x ^ q = 0) (ha : ∃ j ∈ a, q ≤ j) : mon a xs = 0 := by
  induction a generalizing xs with
  | nil => simp at ha
  | cons j a ih =>
    cases xs with
    | nil => simp at he
    | cons x xs =>
      obtain ⟨k,hk,hq⟩ := ha
      rw [mon]
      rcases List.mem_cons.mp hk with rfl | hm
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hq
        rw [hm, pow_add, hx x (by simp), zero_mul, zero_mul]
      · have hx' : ∀ x ∈ xs, x ^ q = 0 :=
          fun y hy => hx y (List.mem_cons.mpr (.inr hy))
        rw [ih _ (by simpa using he) hx' ⟨k, hm, hq⟩, mul_zero]

/-- The factorial-weighted coefficients are sufficient because every
monomial with any exponent at least q already vanishes. -/
theorem eval_zero (g : TypeId) {q : Nat} (hp : Prime q) (rs : List (List Nat))
    (hlen : rs.length = degree g) (hrs : ∀ r ∈ rs, r.length = g.n)
    (hd : q ∣ mixed g (fun a => (Packing.coeff a (Packing.expand g.n rs) : Int)))
    {R : Type} [CommRing R] [IsCharP R q] (x : Fin g.n → R) (hx : ∀ i, x i ^ q = 0) :
    (rs.map (Torus.linear x)).prod = 0 := by
  let ts := expand g.n rs
  have he := List.map_congr_left (l := rs) (fun r hr => form_ofFn r x (hrs r hr))
  obtain ⟨l, hnd, hl⟩ := support_list (ts.map Prod.fst)
  rw [← he, ← value_expand rs (List.ofFn x) List.length_ofFn hrs,
    regroup _ ts l hnd (fun t ht => (hl _).mpr (List.mem_map.mpr ⟨t,ht,rfl⟩))]
  apply eval_sum_zero
  intro a ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ((hl a).mp ha)
  obtain ⟨htl, htw⟩ := expand_shape rs g.n hrs t ht
  have hdiv := (dvd_mixed_iff g _ q).mp hd t.1 ((mem_comps _ _ _).mpr
    ⟨htl, htw.trans hlen⟩)
  change q ∣ coeff t.1 ts * afac t.1 at hdiv
  rcases hp.2 _ _ hdiv with hc | hf
  · have hz : (Nat.cast (coeff t.1 ts) : R) = 0 :=
      (IsCharP.natCast_eq_zero_iff q _).mpr (Nat.dvd_iff_mod_eq_zero.mp hc)
    rw [hz, zero_mul]
  · have hz : ∀ y ∈ List.ofFn x, y ^ q = 0 := by
      intro y hy
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
      exact hx i
    rw [mon_vanish _ _ (htl.trans List.length_ofFn.symm) hz ((prime_afac_iff hp _).mp hf),
      mul_zero]

/-! ## Scaled inverse Cartan matrices -/

open Frame

def eCartan (n : Nat) :=
  if n = 6 then Roots.cartanE6 else if n = 7 then Roots.cartanE7 else Roots.cartanE8

def eIndex (n : Nat) := if n = 6 then 3 else if n = 7 then 2 else 1

def scaledInverse (n : Nat) : Roots.Rows :=
  if n = 6 then [
    [4,3,5,6,4,2], [3,6,6,9,6,3], [5,6,10,12,8,4], [6,9,12,18,12,6],
    [4,6,8,12,10,5], [2,3,4,6,5,4]]
  else if n = 7 then [
    [4,4,6,8,6,4,2], [4,7,8,12,9,6,3], [6,8,12,16,12,8,4], [8,12,16,24,18,12,6],
    [6,9,12,18,15,10,5], [4,6,8,12,10,8,4], [2,3,4,6,5,4,3]]
  else [
    [4,5,7,10,8,6,4,2], [5,8,10,15,12,9,6,3], [7,10,14,20,16,12,8,4],
    [10,15,20,30,24,18,12,6], [8,12,16,24,20,15,10,5],
    [6,9,12,18,15,12,8,4], [4,6,8,12,10,8,6,3], [2,3,4,6,5,4,3,2]]

theorem inverse_data (n : Nat) (hn : Valid ⟨.E,n⟩) :
    0 < eIndex n ∧ eIndex n ≤ h ⟨.E,n⟩ ∧
    ∀ i j : Fin n, 0 < rows n (scaledInverse n) i j ∧
      combine (rows n (eCartan n)) (rows n (scaledInverse n) i) j = axis (eIndex n) i j := by
  change n = 6 ∨ n = 7 ∨ n = 8 at hn
  rcases hn with rfl | rfl | rfl <;> decide +kernel

theorem e_good_prime (n : Nat) (hn : Valid ⟨.E,n⟩) (c : List Nat → Int)
    {q : Nat} (hp : Prime q) (hq : h ⟨.E,n⟩ < q) :
    q ∣ Frame.frameGcd ⟨.E,n⟩ c (Frame.rows n
      (if n = 6 then Roots.cartanE6 else if n = 7 then Roots.cartanE7 else Roots.cartanE8)) ↔
    q ∣ mixed ⟨.E,n⟩ c := by
  obtain ⟨hd, hh, he⟩ := inverse_data n hn
  apply frameGcd_good_prime _ _ _ (eIndex n) _ hp
  · exact fun hdiv => Nat.not_le_of_lt hq (Nat.le_trans (Nat.le_of_dvd hd hdiv) hh)
  · exact fun i => ⟨rows n (scaledInverse n) i, funext (fun j => (he i j).2)⟩

theorem scaled_coordinates (n : Nat) (hn : Valid ⟨.E,n⟩) (x : V n) (i : Fin n) :
    total (List.finRange n) (fun k =>
      rows n (scaledInverse n) i k * Torus.dot (rows n (eCartan n) k) x) =
    (eIndex n : Int) * x i := by
  let A := rows n (eCartan n)
  let B := rows n (scaledInverse n) i
  have h : combine A B = axis (eIndex n) i := funext (fun j => ((inverse_data n hn).2.2 i j).2)
  calc
    _ = total (List.finRange n) (fun j => combine A B j * x j) := by
      change total (List.finRange n) (fun k => B k *
        total (List.finRange n) (fun j => A k j * x j)) = _
      simp only [combine, ← total_mul, ← total_mul_right, Int.mul_assoc]
      rw [total_exchange]
    _ = _ := by
      rw [h, total, sumI_single _ _ i (List.nodup_finRange n) (List.mem_finRange i)]
      · simp [axis]
      · intro j _ hne
        simp [axis, Ne.symm hne]

theorem total_mono (l : List (Fin n)) (x y : V n) (he : ∀ i, x i ≤ y i) :
    total l x ≤ total l y := by
  induction l with
  | nil => exact Int.le_refl _
  | cons i l ih => exact Int.add_le_add (he i) ih

theorem total_tight (l : List (Fin n)) (x y : V n) (he : ∀ i, x i ≤ y i)
    (ht : total l y ≤ total l x) : ∀ i ∈ l, y i = x i := by
  induction l with
  | nil => simp
  | cons i l ih =>
    change y i + total l y ≤ x i + total l x at ht
    have := he i
    have := total_mono l x y he
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hm
    · omega
    · exact ih (by omega) j hm

/-- Positivity of the scaled inverse turns inequalities on the simple
pairings into coordinatewise inequalities. Equal total height forces
equality in every coordinate. -/
theorem e_dominant (n : Nat) (hn : Valid ⟨.E,n⟩) (rho : V n)
    (hp : ∀ i, Torus.dot (rows n (eCartan n) i) rho = 2) :
    ∀ x, (∀ i, 2 ≤ Torus.dot (rows n (eCartan n) i) x) → ht x ≤ ht rho → x = rho := by
  intro x hx he
  have hd : 0 < (eIndex n : Int) := by have := (inverse_data n hn).1; omega
  have hle (i : Fin n) : rho i ≤ x i := by
    apply Int.le_of_mul_le_mul_left _ hd
    rw [← scaled_coordinates n hn rho i, ← scaled_coordinates n hn x i]
    apply total_mono
    intro k
    rw [hp]
    exact Int.mul_le_mul_of_nonneg_left (hx k) (Int.le_of_lt ((inverse_data n hn).2.2 i k).1)
  funext i
  exact total_tight (List.finRange n) rho x hle he i (List.mem_finRange i)

end Door21.Torus

namespace Door21.Torus

open Frame
variable {n : Nat} {A : Fin n → V n}

/-- The symmetric Cartan form is invariant under the simple reflections. -/
def pairing (A : Fin n → V n) (u v : V n) : Int :=
  dot u (fun i => dot (A i) v)

theorem pairing_basis (A : Fin n → V n) (i : Fin n) (x : V n) :
    pairing A (basis i) x = dot (A i) x := by
  unfold pairing
  have he (a b : V n) : dot a b = dot b a := by simp only [dot, Int.mul_comm]
  rw [he, Weyl.dt_basis]

theorem pairing_move (symm : ∀ i j, A i j = A j i) (i : Fin n) (r x : V n) :
    pairing A r (refl A i x) = pairing A (refl A i r) x := by
  have he (a b : V n) : dot a b = dot b a := by simp only [dot, Int.mul_comm]
  have e : (fun j => dot (A j) (refl A i x)) =
      plus (fun j => dot (A j) x) (smul (-dot (A i) x) (A i)) := by
    funext j
    rw [refl, Weyl.dt_plus, Weyl.dt_smul_basis, symm j i, Int.mul_comm (A i j)]
    rfl
  have scale (a : Int) : dot r (smul a (A i)) = a * dot (A i) r := by
    rw [he, dot, dot]
    simp only [List.sum_eq_foldr, smul, Int.mul_assoc]
    exact total_mul _ _ _
  unfold pairing
  rw [e, Weyl.dt_plus, scale, he (refl A i r), refl, Weyl.dt_plus, Weyl.dt_smul_basis,
    he (fun j => dot (A j) x) r, Int.neg_mul, Int.mul_neg]

theorem pairing_peak {rho : V n} (pair : ∀ i, dot (A i) rho = 2) (r : V n) :
    pairing A r rho = ht r * 2 := by
  simp only [pairing, pair]
  simp only [dot, ht, List.sum_eq_foldr]
  exact total_mul_right (List.finRange n) r 2

/-- Bound every root pairing on the orbit. In the simple-root case
a reflection changes the sign. Every other positive root is permuted. -/
theorem e_bound {P : List (V n)} {rho : V n} {h : Nat}
    (flip : ∀ i, ∃ L, P.Perm (basis i :: L) ∧ (L.map (refl A i)).Perm L)
    (pair : ∀ i, dot (A i) rho = 2) (diag : ∀ i, A i i = 2)
    (symm : ∀ i j, A i j = A j i) (pos : ∀ r ∈ P, 0 < ht r)
    (high : ∀ r ∈ P, ht r ≤ (h : Int) - 1) :
    ∀ x, Orbit (refl A) rho x → ∀ i, (dot (A i) x).natAbs ≤ 2 * (h-1) := by
  have all (x : V n) (hx : Orbit (refl A) rho x) :
      ∀ r ∈ P, (pairing A r x).natAbs ≤ 2 * (h-1) := by
    induction hx with
    | start =>
      intro r hr
      rw [pairing_peak pair]
      have := high r hr
      have := pos r hr
      omega
    | @step x i _ ih =>
      intro r hr
      obtain ⟨L, hp, hm⟩ := flip i
      rw [pairing_move symm]
      rcases List.mem_cons.mp (hp.mem_iff.mp hr) with rfl | hl
      · rw [Weyl.r_self diag]
        have he : pairing A (neg (basis i)) x = -pairing A (basis i) x := by
          unfold pairing
          have comm (a b : V n) : dot a b = dot b a := by simp only [dot, Int.mul_comm]
          rw [comm (neg _), Weyl.dt_neg, comm _ (basis i)]
        rw [he, Int.natAbs_neg]
        exact ih _ hr
      · apply ih
        exact hp.mem_iff.mpr (List.mem_cons.mpr
          (.inr (hm.mem_iff.mp (List.mem_map.mpr ⟨r, hl, rfl⟩))))
  intro x hx i
  obtain ⟨L,hL,_⟩ := flip i
  rw [← pairing_basis]
  exact all x hx _ (hL.mem_iff.mpr List.mem_cons_self)

end Door21.Torus
