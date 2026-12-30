import Door29.DenData

/-!
## Alternating support in the root lattice

Work first with integral coefficients on the infinite lattice. At the end
we reduce the exponents in the finite torus. The signed list below is an
expansion for reasoning by induction. It is never evaluated at a large rank.
-/
namespace Door21.Torus
namespace Weyl

variable {n : Nat} {A : Fin n → V n} {P : List (V n)} {rho : V n} {h q : Nat}

local instance vecEq : DecidableEq (V n) := fun x y =>
  if he : ∀ i, x i = y i then isTrue (funext he)
  else isFalse (fun hx => he (fun i => congrFun hx i))

abbrev Term (n : Nat) := V n × Int

def raw : List (V n) → List (Term n)
  | [] => [(zeroV n, 1)]
  | r :: rs =>
    (raw rs).map (fun t => (plus t.1 r, t.2)) ++
    (raw rs).map (fun t => (plus t.1 (neg r), -t.2))

def read (ts : List (Term n)) (x : V n) : Int :=
  (ts.map fun t => if t.1 = x then t.2 else 0).sum

def coeff (P : List (V n)) (x : V n) := read (raw P) x

theorem plus_eq (x r y : V n) : plus x r = y ↔ x = plus y (neg r) := by
  constructor
  · intro e
    funext i
    have := congrFun e i
    simp only [plus, neg] at this ⊢
    omega
  · intro e
    rw [e]
    funext i
    simp only [plus, neg]
    omega

theorem neg_twice (x : V n) : neg (neg x) = x := by
  funext i
  exact Int.neg_neg _

theorem read_shift (ts : List (Term n)) (r x : V n) :
    read (ts.map fun t => (plus t.1 r, t.2)) x = read ts (plus x (neg r)) := by
  simp only [read, List.map_map, Function.comp_def, plus_eq] 

theorem read_neg_shift (ts : List (Term n)) (r x : V n) :
    read (ts.map fun t => (plus t.1 (neg r), -t.2)) x = -read ts (plus x r) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons]
    change (if plus t.1 (neg r) = x then -t.2 else 0) +
      read (ts.map fun t => (plus t.1 (neg r), -t.2)) x =
      -((if t.1 = plus x r then t.2 else 0) + read ts (plus x r))
    simp only [ih, plus_eq, neg_twice]
    split <;> omega

theorem coeff_cons (r : V n) (rs : List (V n)) (x : V n) :
    coeff (r :: rs) x = coeff rs (plus x (neg r)) - coeff rs (plus x r) := by
  rw [coeff, raw, read, List.map_append, List.sum_append]
  change read ((raw rs).map fun t => (plus t.1 r, t.2)) x +
    read ((raw rs).map fun t => (plus t.1 (neg r), -t.2)) x = _
  rw [read_shift, read_neg_shift, Int.sub_eq_add_neg]
  rfl

theorem coeff_nil (x : V n) : coeff [] x = if zeroV n = x then 1 else 0 := by
  simp [coeff, raw, read]

theorem plus_swap (x y z : V n) : plus (plus x y) z = plus (plus x z) y := by
  funext i
  exact Int.add_right_comm _ _ _

theorem coeff_perm {P Q : List (V n)} (hp : P.Perm Q) (x : V n) :
    coeff P x = coeff Q x := by
  induction hp generalizing x with
  | nil => rfl
  | cons r _ ih => rw [coeff_cons, coeff_cons, ih, ih]
  | trans _ _ h₁ h₂ => exact (h₁ x).trans (h₂ x)
  | swap r s t =>
    simp only [coeff_cons]
    rw [plus_swap x (neg s) (neg r), plus_swap x (neg s) r,
      plus_swap x s (neg r), plus_swap x s r]
    omega

theorem ht_plus (x y : V n) : ht (plus x y) = ht x + ht y := by
  simp only [ht, List.sum_eq_foldr]
  exact Frame.total_add (List.finRange n) x y

theorem ht_neg (x : V n) : ht (neg x) = -ht x := by
  unfold ht
  have f (l : List (Fin n)) : (l.map (neg x)).sum = -(l.map x).sum := by
    induction l with
    | nil => rfl
    | cons i t ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
        Int.neg_add]; rfl
  exact f _

theorem ht_smul_basis (i : Fin n) (a : Int) : ht (smul a (basis i)) = a := by
  rw [ht, List.sum_eq_foldr]
  change sumI ((List.finRange n).map (smul a (basis i))) = a
  rw [sumI_single _ _ i (List.nodup_finRange _) (List.mem_finRange i)]
  · simp [smul, basis]
  · intro j _ hne
    simp [smul, basis, hne]

theorem dt_plus (v x y : V n) : dot v (plus x y) = dot v x + dot v y := by
  simp only [dot, plus, Int.mul_add, List.sum_eq_foldr]
  exact Frame.total_add (List.finRange n) (fun i => v i * x i) (fun i => v i * y i)

theorem dt_neg (v x : V n) : dot v (neg x) = -dot v x := by
  change ht (fun i => v i * (-x i)) = -ht (fun i => v i * x i)
  simp only [Int.mul_neg]
  exact ht_neg _

theorem dt_smul_basis (v : V n) (i : Fin n) (a : Int) :
    dot v (smul a (basis i)) = v i * a := by
  rw [dot, List.sum_eq_foldr]
  change sumI ((List.finRange n).map fun j => v j * smul a (basis i) j) = _
  rw [sumI_single _ _ i (List.nodup_finRange _) (List.mem_finRange i)]
  · simp [smul, basis]
  · intro j _ hne
    simp [smul, basis, hne]

theorem dt_basis (v : V n) (i : Fin n) : dot v (basis i) = v i := by
  have h : smul 1 (basis i) = basis i := funext fun _ => Int.one_mul _
  have t := dt_smul_basis v i 1
  rwa [h, Int.mul_one] at t

theorem r_plus (i : Fin n) (x y : V n) :
    refl A i (plus x y) = plus (refl A i x) (refl A i y) := by
  rw [refl, dt_plus, refl, refl]
  funext j
  simp only [plus, smul, Int.neg_add, Int.add_mul]
  omega

theorem r_neg (i : Fin n) (x : V n) :
    refl A i (neg x) = neg (refl A i x) := by
  rw [refl, dt_neg, refl]
  funext j
  simp only [plus, smul, neg, Int.neg_mul]
  omega

theorem r_self (hd : ∀ i, A i i = 2) (i : Fin n) :
    refl A i (basis i) = neg (basis i) := by
  rw [refl, dt_basis, hd]
  funext j
  simp only [plus, smul, neg]
  omega

theorem r_twice (hd : ∀ i, A i i = 2) (i : Fin n) (x : V n) :
    refl A i (refl A i x) = x := by
  rw [refl, refl, dt_plus, dt_smul_basis, hd]
  have he : -(dot (A i) x + 2 * -dot (A i) x) = dot (A i) x := by omega
  rw [he]
  funext j
  simp only [plus, smul, Int.neg_mul]
  omega

theorem r_zero (i : Fin n) : refl A i (zeroV n) = zeroV n := by
  have e := r_neg (A := A) i (zeroV n)
  have z : neg (zeroV n) = zeroV n := rfl
  rw [z] at e
  funext j
  have h := congrFun e j
  change refl A i (zeroV n) j = -(refl A i (zeroV n) j) at h
  change _ = (0 : Int)
  omega

theorem coeff_reflect (hd : ∀ i, A i i = 2) (i : Fin n) (L : List (V n)) (x : V n) :
    coeff (L.map (refl A i)) (refl A i x) = coeff L x := by
  induction L generalizing x with
  | nil =>
    have iff0 : zeroV n = refl A i x ↔ zeroV n = x := by
      constructor
      · intro he
        have := congrArg (refl A i) he
        rwa [r_zero, r_twice hd] at this
      · intro he
        rw [← he, r_zero]
    simp only [List.map_nil, coeff_nil, iff0]
  | cons r t ih =>
    rw [List.map_cons, coeff_cons, coeff_cons, ← r_neg, ← r_plus, ← r_plus, ih, ih]

theorem anti (d : DenData A P rho h) (i : Fin n) (x : V n) :
    coeff P (refl A i x) = -coeff P x := by
  obtain ⟨L, hP, hL⟩ := d.flip i
  rw [coeff_perm hP, coeff_perm hP, coeff_cons, coeff_cons]
  rw [← r_self d.diag i, ← r_plus, ← coeff_perm hL, coeff_reflect d.diag]
  have ht : refl A i (neg (basis i)) = basis i := by
    rw [r_neg, r_self d.diag, neg_twice]
  have hh : coeff L (plus (refl A i x) (basis i)) = coeff L (plus x (neg (basis i))) := by
    rw [← coeff_perm hL, ← coeff_reflect d.diag i L (plus x (neg (basis i))), r_plus, ht]
  rw [hh]
  rw [r_self d.diag]
  omega


theorem peak_cons (r : V n) (rs : List (V n)) :
    peak (r :: rs) = plus r (peak rs) := rfl

theorem support_height (P : List (V n)) (pos : ∀ r ∈ P, 0 < ht r)
    (x : V n) (hx : coeff P x ≠ 0) :
    ht x ≤ ht (peak P) ∧ ∀ v, (2 : Int) ∣ dot v (peak P) - dot v x := by
  induction P generalizing x with
  | nil =>
    rw [coeff_nil] at hx
    split at hx
    · rename_i he
      subst x
      change ht (zeroV n) ≤ ht (zeroV n) ∧ ∀ v, (2 : Int) ∣ dot v (zeroV n) - dot v (zeroV n)
      simp
    · exact False.elim (hx rfl)
  | cons r rs ih =>
    have hr := pos r (by simp)
    have pos' : ∀ y ∈ rs, 0 < ht y := fun y hy => pos y (List.mem_cons.mpr (.inr hy))
    rw [coeff_cons] at hx
    rw [peak_cons, ht_plus]
    by_cases hl : coeff rs (plus x (neg r)) = 0
    · have hn : coeff rs (plus x r) ≠ 0 := by omega
      obtain ⟨hb,he⟩ := ih pos' _ hn
      rw [ht_plus] at hb
      refine ⟨by omega, ?_⟩
      intro v
      specialize he v
      rw [dt_plus] at he ⊢
      omega
    · obtain ⟨hb,he⟩ := ih pos' _ hl
      rw [ht_plus, ht_neg] at hb
      refine ⟨by omega, ?_⟩
      intro v
      specialize he v
      rw [dt_plus, dt_neg] at he
      rw [dt_plus]
      omega

theorem peak_one (P : List (V n)) (pos : ∀ r ∈ P, 0 < ht r) :
    coeff P (peak P) = 1 := by
  induction P with
  | nil => rw [coeff_nil]; simp [peak]
  | cons r rs ih =>
    have hr := pos r (by simp)
    have pos' : ∀ y ∈ rs, 0 < ht y := fun y hy => pos y (List.mem_cons.mpr (.inr hy))
    have hbad : coeff rs (plus (peak (r::rs)) r) = 0 := by
      apply Classical.byContradiction
      intro hh
      have he := (support_height rs pos' _ hh).1
      rw [peak_cons, ht_plus, ht_plus] at he
      omega
    have heq : plus (peak (r::rs)) (neg r) = peak rs := by
      funext i
      simp only [peak_cons, plus, neg]
      omega
    rw [coeff_cons, heq, ih pos', hbad, Int.sub_zero]

theorem top_one (d : DenData A P rho h) : coeff P rho = 1 := by
  have he := peak_one _ d.pos
  rwa [d.top] at he

theorem orbit_unit (d : DenData A P rho h) {x : V n} (hx : Orbit (refl A) rho x) :
    coeff P x = 1 ∨ coeff P x = -1 := by
  induction hx with
  | start => exact Or.inl (top_one d)
  | step i _ ih => rw [anti d]; omega

theorem support_raise (d : DenData A P rho h) {x : V n} (hx : coeff P x ≠ 0)
    (hne : x ≠ rho) : ∃ i, ht x < ht (refl A i x) := by
  obtain ⟨hb, he⟩ := support_height P d.pos x hx
  rw [d.top] at hb he
  apply Classical.byContradiction
  intro hn
  apply hne
  apply d.dominant _ _ hb
  intro i
  have hp : ¬ ht x < ht (refl A i x) := fun hi => hn ⟨i, hi⟩
  rw [refl, ht_plus, ht_smul_basis] at hp
  have nz : dot (A i) x ≠ 0 := by
    intro hz
    have hf : refl A i x = x := by
      rw [refl, hz]
      funext j
      simp [plus, smul]
    have ha := anti d i x
    rw [hf] at ha
    omega
  specialize he (A i)
  rw [d.pair i] at he
  omega

theorem denominator_support (d : DenData A P rho h) (x : V n) :
    coeff P x ≠ 0 ↔ Orbit (refl A) rho x := by
  constructor
  · intro hx
    by_cases he : x = rho
    · rw [he]
      exact .start
    · obtain ⟨i, hi⟩ := support_raise d hx he
      have hy : coeff P (refl A i x) ≠ 0 := by rw [anti d]; omega
      have ho := (denominator_support d (refl A i x)).mp hy
      have ht := Orbit.step i ho
      rwa [r_twice d.diag] at ht
  · intro hx
    have := orbit_unit d hx
    omega
termination_by (ht rho - ht x).toNat
decreasing_by
  have hb := (support_height _ d.pos _ hy).1
  rw [d.top] at hb
  omega

theorem dt_cong {x y : V n} (hc : cong q x y) (v : V n) :
    (q : Int) ∣ dot v x - dot v y := by
  have hm := Frame.total_dvd (List.finRange n) (q : Int)
    (fun i => v i * x i - v i * y i) (by
      intro i _
      rw [← Int.mul_sub]
      exact Int.dvd_mul_of_dvd_right (hc i))
  have hs (l : List (Fin n)) : Frame.total l (fun i => v i * x i - v i * y i) =
      Frame.total l (fun i => v i * x i) - Frame.total l (fun i => v i * y i) := by
    induction l with
    | nil => rfl
    | cons i is ih =>
      change (v i * x i - v i * y i) + Frame.total is (fun i => v i * x i - v i * y i) =
        (v i * x i + Frame.total is (fun i => v i * x i)) -
        (v i * y i + Frame.total is (fun i => v i * y i))
      rw [ih]
      omega
  rw [hs] at hm
  simp only [dot, List.sum_eq_foldr]
  exact hm

theorem r_cong {x y : V n} (hc : cong q x y) (i : Fin n) :
    cong q (refl A i x) (refl A i y) := by
  intro j
  have hd := Int.dvd_mul_of_dvd_left (c := basis i j) (dt_cong hc (A i))
  have he := Int.dvd_sub (hc j) hd
  rw [Int.sub_mul] at he
  simp only [refl, plus, smul, Int.neg_mul]
  rw [show x j + -(dot (A i) x * basis i j) - (y j + -(dot (A i) y * basis i j)) =
      x j - y j - (dot (A i) x * basis i j - dot (A i) y * basis i j) by omega]
  exact he

theorem small_difference (hp : Prime q) (ho : ¬ q ∣ 2) (hq : h < q)
    {z : Int} (hz : z.natAbs ≤ 2*(h-1)) (he : (2 : Int) ∣ 2-z)
    (hd : (q : Int) ∣ 2-z) : z = 2 := by
  obtain ⟨t, ht⟩ := he
  have htp := hp.1
  have hq' : q ∣ 2 * t.natAbs := by
    rw [ht] at hd
    have := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_mul, Int.natAbs_natCast] at this
    exact this
  have htd := (hp.2 _ _ hq').resolve_left ho
  by_cases hzero : t.natAbs = 0
  · omega
  · have := Nat.le_of_dvd (by omega) htd
    omega

theorem orbit_inj (d : DenData A P rho h) (hq : h < q) (ho : ¬ q ∣ 2) (hp : Prime q)
    {x y : V n} (hx : Orbit (refl A) rho x) (hy : Orbit (refl A) rho y)
    (hc : cong q x y) : x = y := by
  induction hx generalizing y with
  | start =>
    have hn := (denominator_support d y).mpr hy
    obtain ⟨hb, he⟩ := support_height _ d.pos y hn
    rw [d.top] at hb he
    symm
    apply d.dominant y _ hb
    intro i
    have ht := dt_cong hc (A i)
    specialize he (A i)
    rw [d.pair] at ht he
    exact Int.le_of_eq (small_difference hp ho hq (d.bound y hy i) he ht).symm
  | @step x i _ ih =>
    have h' := r_cong (A := A) hc i
    rw [r_twice d.diag] at h'
    have he := ih (Orbit.step i hy) h'
    rw [he, r_twice d.diag]


/-- A duplicate-free list of all candidate exponent vectors. -/
theorem keys (l : List (V n)) : ∃ k : List (V n), k.Nodup ∧ ∀ x, x ∈ k ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons a l ih =>
    obtain ⟨k, hk, he⟩ := ih
    by_cases hm : a ∈ k
    · refine ⟨k, hk, fun x => ?_⟩
      rw [List.mem_cons, ← he]
      exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ hm) id⟩
    · exact ⟨a :: k, List.nodup_cons.mpr ⟨hm, hk⟩, fun x => by simp only [List.mem_cons, he]⟩

theorem key_present {ts : List (Term n)} {x : V n} (hx : read ts x ≠ 0) :
    x ∈ ts.map Prod.fst := by
  apply Classical.byContradiction
  intro h
  apply hx
  rw [read, List.sum_eq_foldr]
  apply sumI_zero
  intro t ht
  exact ite_eq_right (fun he => h (List.mem_map.mpr ⟨t, ht, he⟩))

open Lean.Grind Semiring Ring CommSemiring
open AddCommMonoid (zero_add add_left_comm)
open AddCommGroup (neg_add neg_zero neg_neg add_neg_cancel)

attribute [local instance] Ring.intCast Semiring.natCast
variable {R : Type} [CommRing R]

def den (X : V n → R) (P : List (V n)) : R :=
  (P.map fun r => X r - X (neg r)).prod

def integral (X : V n → R) (ts : List (Term n)) : R :=
  (ts.map fun t => Int.cast t.2 * X t.1).sum

theorem append_sum (a b : List R) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp [zero_add]
  | cons x a ih => simp only [List.cons_append, List.sum_cons, ih, add_assoc]

theorem shift_integral (X : V n → R) (hx : ∀ v w, X (plus v w) = X v * X w)
    (r : V n) (ts : List (Term n)) :
    integral X (ts.map fun t => (plus t.1 r, t.2)) = X r * integral X ts := by
  induction ts with
  | nil => simp [integral, mul_zero]
  | cons t ts ih =>
    rw [List.map_cons]
    change Int.cast t.2 * X (plus t.1 r) +
      integral X (ts.map fun t => (plus t.1 r, t.2)) =
      X r * (Int.cast t.2 * X t.1 + integral X ts)
    rw [ih, hx, left_distrib]
    simp only [mul_assoc, mul_comm]

theorem shift_neg_integral (X : V n → R) (hx : ∀ v w, X (plus v w) = X v * X w)
    (r : V n) (ts : List (Term n)) :
    integral X (ts.map fun t => (plus t.1 (neg r), -t.2)) =
      -(X (neg r) * integral X ts) := by
  induction ts with
  | nil => simp [integral, mul_zero, neg_zero]
  | cons t ts ih =>
    rw [List.map_cons]
    change Int.cast (-t.2) * X (plus t.1 (neg r)) +
      integral X (ts.map fun t => (plus t.1 (neg r), -t.2)) =
      -(X (neg r) * (Int.cast t.2 * X t.1 + integral X ts))
    rw [ih, hx, left_distrib, intCast_neg, neg_mul, neg_add]
    simp only [mul_assoc, mul_left_comm, mul_comm]

theorem signed_expansion (X : V n → R) (hu : X (zeroV n) = 1)
    (hx : ∀ v w, X (plus v w) = X v * X w) (P : List (V n)) :
    integral X (raw P) = den X P := by
  induction P with
  | nil => simp [integral, raw, den, hu, intCast_one, one_mul, add_zero]
  | cons r rs ih =>
    rw [raw, integral, List.map_append, append_sum]
    change integral X ((raw rs).map fun t => (plus t.1 r, t.2)) +
      integral X ((raw rs).map fun t => (plus t.1 (neg r), -t.2)) =
      (X r - X (neg r)) * den X rs
    rw [shift_integral X hx, shift_neg_integral X hx, ih, sub_eq_add_neg, right_distrib,
      neg_mul]

theorem sum_zero {α : Type} (l : List α) (f : α → R)
    (h : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, h a (by simp), zero_add]
    exact ih (fun b hb => h b (List.mem_cons.mpr (.inr hb)))

theorem sum_add {α : Type} (l : List α) (f g : α → R) :
    (l.map (fun i => f i + g i)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp [add_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, add_assoc]
    rw [add_left_comm (g a)]

theorem sum_one {α : Type} (l : List α) (f : α → R) (x : α)
    (hn : l.Nodup) (hx : x ∈ l) (hf : ∀ y ∈ l, y ≠ x → f y = 0) :
    (l.map f).sum = f x := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.map_cons, List.sum_cons]
    obtain ⟨hy, hn'⟩ := List.nodup_cons.mp hn
    cases List.mem_cons.mp hx with
    | inl he =>
      subst x
      have hz : ∀ z ∈ ys, f z = 0 := fun z hz =>
        hf z (List.mem_cons.mpr (.inr hz)) (fun he => hy (he ▸ hz))
      rw [sum_zero ys f hz, add_zero]
    | inr ht =>
      have hne : y ≠ x := fun he => hy (he.symm ▸ ht)
      rw [hf y (by simp) hne, zero_add]
      exact ih hn' ht (fun z hz => hf z (List.mem_cons.mpr (.inr hz)))

theorem group_terms (X : V n → R) (ts : List (Term n)) (k : List (V n))
    (hn : k.Nodup) (hk : ∀ t ∈ ts, t.1 ∈ k) :
    integral X ts = (k.map fun x => Int.cast (read ts x) * X x).sum := by
  induction ts with
  | nil =>
    change 0 = _
    symm
    apply sum_zero
    intro x _
    change Int.cast 0 * X x = 0
    rw [intCast_zero, zero_mul]
  | cons t ts ih =>
    have he (x : V n) : (Int.cast (read (t :: ts) x) : R) =
        Int.cast (if t.1 = x then t.2 else 0) + Int.cast (read ts x) := intCast_add _ _
    change Int.cast t.2 * X t.1 + integral X ts = _
    simp only [he, right_distrib, sum_add]
    rw [sum_one _ _ _ hn (hk t (by simp)), ite_eq_left rfl,
      ih (fun u hu => hk u (List.mem_cons.mpr (.inr hu)))]
    intro y _ hne
    rw [ite_eq_right (Ne.symm hne), intCast_zero, zero_mul]

def trim (P : List (V n)) (k : List (V n)) := k.filter fun x => decide (coeff P x ≠ 0)

theorem trim_expansion (X : V n → R) (P : List (V n)) (k : List (V n)) :
    (k.map fun x => Int.cast (coeff P x) * X x).sum =
      ((trim P k).map fun x => Int.cast (coeff P x) * X x).sum := by
  induction k with
  | nil => rfl
  | cons x xs ih =>
    by_cases hz : coeff P x = 0
    · simp only [trim] at ih ⊢
      simp [hz, intCast_zero, zero_mul, zero_add, ih]
    · simp only [trim] at ih ⊢
      simp [hz, ih]

theorem denominator_identity (d : DenData A P rho h) (k : List (V n))
    (hn : k.Nodup) (hk : ∀ x, x ∈ k ↔ x ∈ (raw P).map Prod.fst) :
    (trim P k).Nodup ∧ (∀ x, x ∈ trim P k ↔ Orbit (refl A) rho x) ∧
    ∀ X : V n → R, X (zeroV n) = 1 → (∀ v w, X (plus v w) = X v * X w) →
      den X P = ((trim P k).map fun x => Int.cast (coeff P x) * X x).sum := by
  refine ⟨List.Pairwise.filter _ hn, ?_, ?_⟩
  · intro x
    rw [trim, List.mem_filter, decide_eq_true_eq, ← denominator_support d]
    exact ⟨fun hx => hx.2, fun hx => ⟨(hk _).mpr (key_present hx), hx⟩⟩
  · intro X hu ha
    rw [← trim_expansion, ← signed_expansion X hu ha P]
    exact group_terms X _ _ hn (fun t ht => (hk _).mpr (List.mem_map.mpr ⟨t, ht, rfl⟩))


theorem den_neg (X : V n → R) (P : List (V n)) :
    den (fun v => X (neg v)) P = den X P ∨
    den (fun v => X (neg v)) P = -den X P := by
  induction P with
  | nil => exact .inl rfl
  | cons r rs ih =>
    have e : den (fun v => X (neg v)) (r :: rs) =
        (X (neg r) - X (neg (neg r))) * den (fun v => X (neg v)) rs := rfl
    have e' : den X (r :: rs) = (X r - X (neg r)) * den X rs := rfl
    rw [e, e', neg_twice, ← AddCommGroup.neg_sub, neg_mul]
    cases ih with
    | inl ht => exact Or.inr (by rw [ht])
    | inr ht => exact Or.inl (by rw [ht, mul_neg, neg_neg])

theorem ct_neg (B : Algebra n q R) (z : R) : B.ct (-z) = -B.ct z := by
  rw [← AddCommGroup.add_right_inj (B.ct z), ← B.ct_add, add_neg_cancel, B.ct_zero,
    add_neg_cancel]

theorem ct_pair (d : DenData A P rho h) (hq : h < q) (ho : ¬ q ∣ 2) (hp : Prime q)
    (B : Algebra n q R) (x y : V n)
    (hx : Orbit (refl A) rho x) (hy : Orbit (refl A) rho y) :
    B.ct (Int.cast (coeff P x) * B.X x * (Int.cast (coeff P y) * B.X (neg y))) =
    if x = y then 1 else 0 := by
  by_cases he : x = y
  · subst y
    have hc : cong q (plus x (neg x)) (zeroV n) := by
      intro i
      simp [plus, neg, zeroV, Int.add_neg_eq_sub]
    cases orbit_unit d hx with
    | inl hw =>
      rw [hw, intCast_one, one_mul, one_mul, ← B.add, B.ct_hit _ hc, ite_eq_left rfl]
    | inr hw =>
      rw [hw, intCast_neg, intCast_one, neg_mul, one_mul, neg_mul (1 : R) (B.X (neg x)), one_mul, neg_mul,
        mul_neg, neg_neg, ← B.add, B.ct_hit _ hc, ite_eq_left rfl]
  · have hc : ¬ cong q (plus x (neg y)) (zeroV n) := by
      intro hz
      apply he
      apply orbit_inj d hq ho hp hx hy
      intro i
      simpa only [plus, neg, zeroV, Int.sub_zero, Int.add_neg_eq_sub] using hz i
    rw [ite_eq_right he]
    rcases orbit_unit d hx with hw | hw <;> rcases orbit_unit d hy with hv | hv <;>
      simp only [hw, hv, intCast_neg, intCast_one, neg_mul, one_mul, mul_neg, neg_neg,
        ← B.add, ct_neg B, B.ct_miss _ hc, neg_zero]

theorem ct_linear (B : Algebra n q R) (u : R) (f : V n → R) (l : List (V n)) :
    B.ct (u * (l.map f).sum) = (l.map (fun x => B.ct (u * f x))).sum := by
  induction l with
  | nil => simp [mul_zero, B.ct_zero]
  | cons x xs ih => rw [List.map_cons, List.sum_cons, left_distrib, B.ct_add, ih,
      List.map_cons, List.sum_cons]

theorem ct_row (d : DenData A P rho h) (hq : h < q) (ho : ¬ q ∣ 2) (hp : Prime q)
    (B : Algebra n q R) (l : List (V n)) (hn : l.Nodup)
    (hl : ∀ x, x ∈ l ↔ Orbit (refl A) rho x)
    (x : V n) (hx : x ∈ l) :
    B.ct (Int.cast (coeff P x) * B.X x *
      (l.map (fun y => Int.cast (coeff P y) * B.X (neg y))).sum) = 1 := by
  rw [ct_linear, sum_one _ _ x hn hx]
  · rw [ct_pair d hq ho hp B x x ((hl x).mp hx) ((hl x).mp hx), ite_eq_left rfl]
  · intro y hy hne
    rw [ct_pair d hq ho hp B x y ((hl x).mp hx) ((hl y).mp hy), ite_eq_right (Ne.symm hne)]

theorem ct_count (B : Algebra n q R) (l : List (V n)) (f : V n → R) (u : R)
    (hc : ∀ x ∈ l, B.ct (f x * u) = 1) :
    B.ct ((l.map f).sum * u) = Nat.cast l.length := by
  induction l with
  | nil => simp [zero_mul, B.ct_zero, natCast_zero]
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, right_distrib, B.ct_add, hc x (by simp),
      ih (fun y hy => hc y (List.mem_cons.mpr (.inr hy))),
      List.length_cons, natCast_succ, add_comm]

end Weyl

open Lean.Grind Semiring Ring CommSemiring Weyl
attribute [local instance] Ring.intCast Semiring.natCast
variable {n q h : Nat} {A : Fin n → V n} {P : List (V n)} {rho : V n}
variable {R : Type} [CommRing R]

/-- The torus constant term of the denominator times its opposite is
    the orbit size. The orbit indices are supplied without multiplicity. -/
theorem denominator_constant (d : DenData A P rho h)
    (hq : h < q) (ho : ¬ q ∣ 2) (hp : Prime q) (B : Algebra n q R) :
    ∃ l : List (V n), l.Nodup ∧ (∀ x, x ∈ l ↔ Orbit (refl A) rho x) ∧
      B.ct (den B.X P * den (fun v => B.X (neg v)) P) = Nat.cast l.length := by
  obtain ⟨k, hn, hk⟩ := keys ((raw P).map Prod.fst)
  obtain ⟨hn', hl, he⟩ := denominator_identity (R := R) d k hn hk
  refine ⟨trim P k, hn', hl, ?_⟩
  have hneg (v w : V n) : B.X (neg (plus v w)) = B.X (neg v) * B.X (neg w) := by
    have e : neg (plus v w) = plus (neg v) (neg w) := funext fun _ => Int.neg_add
    rw [e, B.add]
  rw [he B.X B.unit B.add, he (fun v => B.X (neg v)) B.unit hneg]
  exact ct_count B _ _ _ (ct_row d hq ho hp B _ hn' hl)

/-- Nonvanishing at every prime beyond the ordinary Coxeter cutoff. -/
theorem denominator_nonzero [IsCharP R q] (d : DenData A P rho h)
    (hq : h < q) (ho : ¬ q ∣ 2) (hp : Prime q)
    (hc : ∀ L : List (V n), L.Nodup → (∀ x, x ∈ L ↔ Orbit (refl A) rho x) → ¬ q ∣ L.length)
    (B : Algebra n q R) : ((P.map fun r => B.X r - B.X (neg r)).prod)^2 ≠ 0 := by
  intro hz
  change den B.X P ^ 2 = 0 at hz
  rw [pow_two] at hz
  obtain ⟨l, hn, hl, he⟩ := denominator_constant d hq ho hp B
  have z : den B.X P * den (fun v => B.X (neg v)) P = 0 := by
    cases den_neg B.X P with
    | inl h => rw [h, hz]
    | inr h => rw [h, mul_neg, hz, AddCommGroup.neg_zero]
  rw [z, B.ct_zero] at he
  exact hc l hn hl (Nat.dvd_iff_mod_eq_zero.mpr
    ((IsCharP.natCast_eq_zero_iff q l.length).mp he.symm))

end Door21.Torus
