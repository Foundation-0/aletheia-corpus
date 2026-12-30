import Door29.Arithmetic

namespace Door21.Packing

/-! Coefficient extraction for a product of nonnegative linear forms.
    The formal expansion stores a full exponent vector and a multiplicity
    per term. The proof below permits evaluating two large integers instead
    of constructing that expansion. -/

abbrev Term := List Nat × Nat

def dot (xs ys : List Nat) : Nat := (List.zipWith (· * ·) xs ys).sum

def linear : List Nat → List Term
  | [] => []
  | x :: xs => (1 :: List.replicate xs.length 0, x) ::
      (linear xs).map (fun t => (0 :: t.1, t.2))

def mulTerm (t u : Term) : Term :=
  (List.zipWith (· + ·) t.1 u.1, t.2 * u.2)

def convolve (ts us : List Term) : List Term :=
  ts.flatMap fun t => us.map (mulTerm t)

def expand (n : Nat) : List (List Nat) → List Term
  | [] => [(List.replicate n 0, 1)]
  | r :: rs => convolve (linear r) (expand n rs)

def coeff (a : List Nat) (ts : List Term) : Nat :=
  (ts.map fun t => if t.1 = a then t.2 else 0).sum

def eval (w : List Nat) (b : Nat) (ts : List Term) : Nat :=
  (ts.map fun t => t.2 * b^(dot t.1 w)).sum

def pack (w : List Nat) (b : Nat) (rs : List (List Nat)) : Nat :=
  (rs.map fun r => dot r (w.map (b ^ ·))).prod

theorem dot_zero (n : Nat) (w : List Nat) : dot (List.replicate n 0) w = 0 := by
  induction n generalizing w with
  | zero => simp [dot]
  | succ n ih =>
    cases w with
    | nil => simp [dot]
    | cons x xs =>
      rw [List.replicate_succ, dot, List.zipWith_cons_cons, List.sum_cons, Nat.zero_mul,
        Nat.zero_add]
      exact ih xs

theorem dot_add (x y w : List Nat) (h : x.length = y.length) :
    dot (List.zipWith (· + ·) x y) w = dot x w + dot y w := by
  induction x generalizing y w with
  | nil =>
    cases y with
    | nil => simp [dot]
    | cons => simp at h
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      cases w with
      | nil => simp [dot]
      | cons c w =>
        change (a + b) * c + dot (List.zipWith (· + ·) x y) w =
          (a * c + dot x w) + (b * c + dot y w)
        rw [ih y w (by simpa using h), Nat.add_mul]
        omega

theorem wt_add (x y : List Nat) (h : x.length = y.length) :
    wt (List.zipWith (· + ·) x y) = wt x + wt y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons => simp at h
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      rw [List.zipWith_cons_cons, wt_cons, wt_cons, wt_cons, ih y (by simpa using h)]
      omega

theorem linear_shape (r : List Nat) (t : Term) (ht : t ∈ linear r) :
    t.1.length = r.length ∧ wt t.1 = 1 := by
  induction r generalizing t with
  | nil => simp [linear] at ht
  | cons x xs ih =>
    rw [linear, List.mem_cons] at ht
    cases ht with
    | inl he => simp [he, wt_replicate]
    | inr hm =>
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      obtain ⟨hl, hw⟩ := ih u hu
      simp [hl, hw]

theorem expand_shape (rs : List (List Nat)) (n : Nat)
    (hrs : ∀ r ∈ rs, r.length = n) (t : Term) (ht : t ∈ expand n rs) :
    t.1.length = n ∧ wt t.1 = rs.length := by
  induction rs generalizing t with
  | nil =>
    rw [expand, List.mem_singleton] at ht
    simp [ht, wt_replicate]
  | cons r rs ih =>
    rw [expand, convolve, List.mem_flatMap] at ht
    obtain ⟨v, hv, hvu⟩ := ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hvu
    obtain ⟨hl, hw⟩ := ih (fun s hs => hrs s (List.mem_cons.mpr (.inr hs))) u hu
    obtain ⟨hl', hw'⟩ := linear_shape r v hv
    rw [hrs r (by simp)] at hl'
    change (List.zipWith (· + ·) v.1 u.1).length = n ∧
      wt (List.zipWith (· + ·) v.1 u.1) = _
    rw [List.length_zipWith, wt_add _ _ (hl'.trans hl.symm), hl, hl', hw, hw',
      List.length_cons]
    omega

theorem eval_linear (r w : List Nat) (b : Nat) (hr : r.length = w.length) :
    eval w b (linear r) = dot r (w.map (b ^ ·)) := by
  induction r generalizing w with
  | nil => simp [linear, eval, dot]
  | cons x xs ih =>
    cases w with
    | nil => simp at hr
    | cons y ys =>
      rw [linear, eval, List.map_cons, List.sum_cons, List.map_map]
      have hl := ih ys (by simpa using hr)
      change x * b ^ (1*y + dot (List.replicate xs.length 0) ys) +
        (List.map (fun t => t.2 * b^(0*y + dot t.1 ys)) (linear xs)).sum =
        x * b ^ y + dot xs (ys.map (b ^ ·))
      simp only [dot_zero, Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.add_zero]
      rw [← hl]
      rfl

theorem eval_mul_term (t : Term) (us : List Term) (w : List Nat) (b : Nat)
    (hl : ∀ u ∈ us, t.1.length = u.1.length) :
    eval w b (us.map (mulTerm t)) = (t.2 * b^(dot t.1 w)) * eval w b us := by
  induction us with
  | nil => simp [eval]
  | cons u us ih =>
    rw [List.map_cons]
    change (t.2 * u.2) * b ^ dot (List.zipWith (· + ·) t.1 u.1) w +
      eval w b (us.map (mulTerm t)) =
      (t.2 * b ^ dot t.1 w) * (u.2 * b ^ dot u.1 w + eval w b us)
    rw [ih (fun v hv => hl v (List.mem_cons.mpr (.inr hv))),
      dot_add _ _ _ (hl u (by simp)), Nat.pow_add, Nat.mul_add]
    simp only [Nat.mul_assoc, Nat.mul_left_comm]

theorem eval_convolve (ts us : List Term) (w : List Nat) (b : Nat)
    (hl : ∀ t ∈ ts, ∀ u ∈ us, t.1.length = u.1.length) :
    eval w b (convolve ts us) = eval w b ts * eval w b us := by
  induction ts with
  | nil => simp [convolve, eval]
  | cons t ts ih =>
    rw [convolve, List.flatMap_cons, eval, List.map_append, List.sum_append]
    change eval w b (us.map (mulTerm t)) + eval w b (convolve ts us) =
      (t.2 * b ^ dot t.1 w + eval w b ts) * eval w b us
    rw [eval_mul_term _ _ _ _ (hl t (by simp)),
      ih (fun v hv => hl v (List.mem_cons.mpr (.inr hv))), Nat.add_mul]

theorem eval_expand (rs : List (List Nat)) (w : List Nat) (b n : Nat)
    (hw : w.length = n) (hrs : ∀ r ∈ rs, r.length = n) :
    eval w b (expand n rs) = pack w b rs := by
  induction rs with
  | nil => simp [eval, expand, pack, dot_zero]
  | cons r rs ih =>
    have hr := hrs r (by simp)
    have htail : ∀ s ∈ rs, s.length = n :=
      fun s hs => hrs s (List.mem_cons.mpr (.inr hs))
    rw [expand, eval_convolve, ih htail, eval_linear _ _ _ (hr.trans hw.symm)]
    · rfl
    · intro t ht u hu
      exact (linear_shape r t ht).1.trans (hr.trans (expand_shape rs n htail u hu).1.symm)

/-- Split the radix-b integer before and after the selected digit.
    At base 1 the evaluation bounds the mass of *all* terms, including
    any coincident monomials. This controls carries into and out of k. -/
theorem split_eval (w a : List Nat) (b k : Nat) (ts : List Term)
    (hb : 0 < b) (hx : ∀ t ∈ ts, dot t.1 w = k ↔ t.1 = a) :
    ∃ u v : Nat,
      eval w b ts = u + b^k * (coeff a ts + b*v) ∧
      u * b ≤ eval w 1 ts * b^k ∧ coeff a ts ≤ eval w 1 ts := by
  induction ts with
  | nil => exact ⟨0, 0, by simp [eval, coeff]⟩
  | cons t ts ih =>
    obtain ⟨u, v, he, hu, hc⟩ := ih (fun s hs => hx s (List.mem_cons.mpr (.inr hs)))
    have ht := hx t (by simp)
    change ∃ u' v', t.2 * b^dot t.1 w + eval w b ts =
        u' + b^k * ((if t.1 = a then t.2 else 0) + coeff a ts + b*v') ∧
      u' * b ≤ (t.2 * 1^dot t.1 w + eval w 1 ts) * b^k ∧
      (if t.1 = a then t.2 else 0) + coeff a ts ≤
        t.2 * 1^dot t.1 w + eval w 1 ts
    simp only [Nat.one_pow, Nat.mul_one, he]
    by_cases hk : dot t.1 w = k
    · rw [hk, ite_eq_left (ht.mp hk)]
      refine ⟨u, v, ?_, ?_, ?_⟩
      · rw [Nat.add_assoc t.2, Nat.mul_add (b^k) t.2, Nat.mul_comm (b^k) t.2]
        omega
      · rw [Nat.add_mul]
        omega
      · omega
    · rw [ite_eq_right (fun ht' => hk (ht.mpr ht')), Nat.zero_add]
      cases Nat.lt_or_gt_of_ne hk with
      | inl hl =>
        refine ⟨t.2 * b^(dot t.1 w) + u, v, (Nat.add_assoc _ _ _).symm, ?_, by omega⟩
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc t.2, ← Nat.pow_succ]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb hl)) hu
      | inr hg =>
        have hd : b^(k+1) ∣ t.2 * b^dot t.1 w :=
          Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow b hg) _
        obtain ⟨z, hz⟩ := hd
        refine ⟨u, z+v, ?_, ?_, by omega⟩
        · rw [hz, Nat.pow_succ, Nat.mul_assoc (b^k), Nat.mul_add b z,
            Nat.add_left_comm (coeff a ts) (b*z), Nat.mul_add (b^k) (b*z)]
          omega
        · rw [Nat.add_mul]
          omega

theorem coeff_digit (w a : List Nat) (b k : Nat) (ts : List Term)
    (hb : eval w 1 ts < b) (hx : ∀ t ∈ ts, dot t.1 w = k ↔ t.1 = a) :
    coeff a ts = (eval w b ts / b^k) % b := by
  have hpos : 0 < b := by omega
  obtain ⟨u, v, he, hu, hc⟩ := split_eval w a b k ts hpos hx
  have hpow : 0 < b^k := Nat.pow_pos hpos
  have hlo : u < b^k := by
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    rw [Nat.mul_comm (b^k)]
    exact Nat.lt_of_le_of_lt hu (Nat.mul_lt_mul_of_pos_right hb hpow)
  rw [he, Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt hlo, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hc hb)]

theorem extract (rs : List (List Nat)) (w a : List Nat) (b n : Nat)
    (hw : w.length = n) (hrs : ∀ r ∈ rs, r.length = n)
    (hb : pack w 1 rs < b)
    (hx : ∀ x : List Nat, x.length = n → wt x = rs.length →
      dot x w = dot a w → x = a) :
    coeff a (expand n rs) = (pack w b rs / b^(dot a w)) % b := by
  rw [← eval_expand rs w b n hw hrs]
  apply coeff_digit
  · rw [eval_expand _ _ _ _ hw hrs]
    exact hb
  · intro t ht
    obtain ⟨hl, hd⟩ := expand_shape rs n hrs t ht
    exact ⟨hx t.1 hl hd, fun he => by rw [he]⟩

theorem pack_append (w : List Nat) (b : Nat) (rs ss : List (List Nat)) :
    pack w b (rs ++ ss) = pack w b rs * pack w b ss := by
  rw [pack, List.map_append, List.prod_append]
  rfl

theorem extract_square (rs : List (List Nat)) (w a : List Nat) (b n : Nat)
    (hw : w.length = n) (hrs : ∀ r ∈ rs, r.length = n)
    (hb : pack w 1 rs ^ 2 < b)
    (hx : ∀ x : List Nat, x.length = n → wt x = rs.length + rs.length →
      dot x w = dot a w → x = a) :
    coeff a (expand n (rs ++ rs)) = (pack w b rs ^ 2 / b^(dot a w)) % b := by
  have d : ∀ r ∈ rs ++ rs, r.length = n := by
    intro r hr
    rw [List.mem_append] at hr
    exact hrs r (hr.elim id id)
  rw [extract _ _ _ b _ hw d, pack_append, Nat.pow_two]
  · rw [pack_append, ← Nat.pow_two]
    exact hb
  · rw [List.length_append]
    exact hx

end Door21.Packing
