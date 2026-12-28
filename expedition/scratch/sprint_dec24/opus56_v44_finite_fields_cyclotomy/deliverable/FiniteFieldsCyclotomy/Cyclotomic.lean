import FiniteFieldsCyclotomy.Existence

/-!
# Cyclotomic polynomials with integer coefficients

`Φ_n` is defined by dividing `x^n - 1` by the product of the `Φ_d` with `d ∣ n`, `d < n`. The division is
by a monic polynomial, so the coefficients are integers. The division leaves no remainder: over the
rational numbers the factors `Φ_d` are coprime in pairs, because `x^n - 1` has no repeated factor.

The lower bound `Φ_n(q) ≥ q + 1` for `n ≥ 2`, `q ≥ 2` is proved without complex numbers. For `n ≥ 2` the
polynomial has the form `1 ± x^k + (higher powers)`, so `Φ_n(q)` is a positive number with remainder
`1 ± q^k` modulo `q^(k+1)`.
-/

namespace FiniteFieldsCyclotomy

open Lean.Grind Poly

universe u v

open Classical in
/-- The quotient of `a` by a monic polynomial `b`. -/
noncomputable def monicQuo {R : Type u} [CommRing R] (a b : Poly R) : Poly R :=
  if h : ∃ q r n, MonicOf b n ∧ DegLt r n ∧ a = q * b + r then h.choose else 0

theorem monicQuo_spec {R : Type u} [CommRing R] (a : Poly R) {b : Poly R} {n : Nat} (hb : MonicOf b n)
    (h1 : (1 : R) ≠ 0) : ∃ r, DegLt r n ∧ a = monicQuo a b * b + r := by
  have h : ∃ q r n, MonicOf b n ∧ DegLt r n ∧ a = q * b + r := by
    obtain ⟨q, r, e, hr⟩ := divMonic_exists hb a
    exact ⟨q, r, n, hb, hr, e⟩
  rw [monicQuo]
  simp only [h, ↓reduceDIte]
  obtain ⟨r, m, hm, hr, e⟩ := h.choose_spec
  exact ⟨r, hm.deg_unique h1 hb ▸ hr, e⟩

/-- The `n`-th cyclotomic polynomial over the integers. -/
noncomputable def Phi (n : Nat) : Poly Int :=
  monicQuo (X ^ n - 1) (lprod (properDivisors n).attach fun d => Phi d.1)
termination_by n
decreasing_by exact (mem_properDivisors.1 d.2).2

theorem lprod_attach {α : Type u} {R : Type v} [CommSemiring R] (l : List α) (f : α → R) :
    lprod l.attach (fun x => f x.1) = lprod l f := by
  rw [← lprod_map l.attach Subtype.val f, List.attach_map_subtype_val]

theorem Phi_rec (n : Nat) : Phi n = monicQuo (X ^ n - 1) (lprod (properDivisors n) Phi) := by
  rw [Phi, lprod_attach (properDivisors n) Phi]

theorem lprod_divisors {R : Type u} [CommSemiring R] {n : Nat} (h : 0 < n) (f : Nat → R) :
    lprod (divisors n) f = f n * lprod (properDivisors n) f := lprod_perm (divisors_perm h) f

/-! ## Coprime factors over a field -/

section Coprime

variable {R : Type u} [CommRing R]

/-- Some combination of `f` and `g` is `1`. -/
def Coprime (f g : R) : Prop := ∃ u v, u * f + v * g = 1

theorem Coprime.symm {f g : R} (h : Coprime f g) : Coprime g f := by
  obtain ⟨u, v, e⟩ := h; exact ⟨v, u, by grind⟩

theorem Coprime.mul_right {f g h : R} (h1 : Coprime f g) (h2 : Coprime f h) : Coprime f (g * h) := by
  obtain ⟨u, v, e⟩ := h1
  obtain ⟨s, t, e'⟩ := h2
  refine ⟨u * s * f + u * t * h + v * g * s, v * t, ?_⟩
  have : (u * f + v * g) * (s * f + t * h) = 1 := by rw [e, e']; grind
  rw [← this]; grind

/-- Pairwise coprime divisors: the product divides. -/
theorem lprod_dvd {ι : Type v} {l : List ι} {f : ι → R} {a : R} (hl : l.Nodup)
    (hd : ∀ x, x ∈ l → ∃ c, a = f x * c) (hc : ∀ x y, x ∈ l → y ∈ l → x ≠ y → Coprime (f x) (f y)) :
    ∃ c, a = lprod l f * c := by
  induction l with
  | nil => exact ⟨a, by rw [lprod_nil]; grind⟩
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨c, h1⟩ := ih hl.2 (fun y hy => hd y (.tail _ hy)) fun y z hy hz => hc y z (.tail _ hy) (.tail _ hz)
    obtain ⟨d, h2⟩ := hd x (.head _)
    have h3 : ∀ m : List ι, (∀ y, y ∈ m → y ∈ l) → Coprime (f x) (lprod m f) := by
      intro m
      induction m with
      | nil => exact fun _ => ⟨0, 1, by rw [lprod_nil]; grind⟩
      | cons y m ih' =>
        intro hm
        rw [lprod_cons]
        refine Coprime.mul_right (hc x y (.head _) (.tail _ (hm y (.head _))) ?_) (ih' fun z hz => hm z (.tail _ hz))
        rintro rfl; exact hl.1 (hm _ (.head _))
    obtain ⟨u, v, e⟩ := h3 l fun _ h => h
    refine ⟨u * c + v * d, ?_⟩
    rw [lprod_cons]
    have : a = (u * f x + v * lprod l f) * a := by rw [e]; grind
    calc a = (u * f x + v * lprod l f) * a := this
      _ = u * f x * a + v * lprod l f * a := by grind
      _ = u * f x * (lprod l f * c) + v * lprod l f * (f x * d) := by rw [← h1, ← h2]
      _ = _ := by grind

end Coprime

/-! ## The division is exact -/

/-- The integers inside the rational numbers. -/
def intRat : Hom Int Rat := ⟨fun n => (n : Rat), Rat.intCast_add, Rat.intCast_mul, rfl⟩

theorem intRat_injective {a b : Int} (h : intRat a = intRat b) : a = b := Rat.intCast_inj.1 h

theorem map_injective {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : Hom R S)
    (hφ : ∀ a b, φ a = φ b → a = b) {p q : Poly R} (h : map φ p = map φ q) : p = q := by
  ext n; exact hφ _ _ (by rw [← coeff_map, ← coeff_map, h])

theorem MonicOf.map {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : Hom R S) {p : Poly R} {n : Nat}
    (h : MonicOf p n) : MonicOf (Poly.map φ p) n :=
  ⟨by rw [coeff_map, h.1, φ.map_one], fun i hi => by rw [coeff_map, h.2 i hi, φ.map_zero]⟩

/-- Over the rational numbers `x^n - 1` and its derivative are coprime. -/
theorem X_pow_sub_one_separable {n : Nat} (hn : 0 < n) :
    ∃ u v : Poly Rat, u * (X ^ n - 1) + v * deriv (X ^ n - 1) = 1 := by
  have h0 : (n : Rat) ≠ 0 := by
    intro h
    have : ((n : Nat) : Rat) = ((0 : Nat) : Rat) := h
    have := Rat.natCast_inj.1 this
    omega
  refine ⟨-1, C (n : Rat)⁻¹ * X, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : C ((m + 1 : Nat) : Rat)⁻¹ * ((m + 1 : Nat) : Poly Rat) = 1 := by
    rw [natCast_def, ← C_mul, inv_mul h0]; rfl
  rw [deriv_sub, deriv_X_pow, deriv_one, Nat.add_sub_cancel]
  have : C ((m + 1 : Nat) : Rat)⁻¹ * X * (((m + 1 : Nat) : Poly Rat) * X ^ m - 0) =
      (C ((m + 1 : Nat) : Rat)⁻¹ * ((m + 1 : Nat) : Poly Rat)) * X ^ (m + 1) := by grind
  rw [this, h1]; grind

/-- If `d ∣ n` and `d < n` then `x^n - 1 = Φ_n (x^d - 1) S`, once the product formula holds. -/
theorem split_proper {R : Type u} [CommRing R] {n d : Nat} (f : Nat → R) (hn : 0 < n) (hd : d ∣ n) (hlt : d < n) :
    ∃ S, lprod (divisors n) f = f n * lprod (divisors d) f * S := by
  have hd0 := Nat.pos_of_dvd_of_pos hd hn
  rw [lprod_divisors hn, lprod_split (properDivisors n) fun e => decide (e ∣ d)]
  have hp : ((properDivisors n).filter fun e => decide (e ∣ d)).Perm (divisors d) := by
    refine (List.perm_ext_iff_of_nodup ((nodup_properDivisors n).filter _) (nodup_divisors d)).2 fun e => ?_
    rw [List.mem_filter, mem_properDivisors, decide_eq_true_iff, mem_divisors]
    constructor
    · rintro ⟨_, h⟩; exact ⟨hd0, h⟩
    · rintro ⟨_, h⟩
      have := Nat.le_of_dvd hd0 h
      exact ⟨⟨Nat.dvd_trans h hd, by omega⟩, h⟩
  rw [lprod_perm hp]
  exact ⟨_, by rw [Semiring.mul_assoc]⟩

/-- `Φ_n` is monic, and `x^n - 1` is the product of the `Φ_d` over the divisors `d` of `n`. -/
theorem Phi_spec {n : Nat} (hn : 0 < n) :
    (∃ m, MonicOf (Phi n) m) ∧ lprod (divisors n) Phi = X ^ n - 1 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have hpr : ∀ d, d ∈ properDivisors n → 0 < d ∧ d < n ∧ d ∣ n := fun d hd => by
      have := mem_properDivisors.1 hd
      exact ⟨Nat.pos_of_dvd_of_pos this.1 hn, this.2, this.1⟩
    -- the product `B` of the earlier polynomials is monic
    have hB : ∃ m, MonicOf (lprod (properDivisors n) Phi) m := by
      have : ∀ l : List Nat, (∀ d, d ∈ l → ∃ m, MonicOf (Phi d) m) → ∃ m, MonicOf (lprod l Phi) m := by
        intro l
        induction l with
        | nil => exact fun _ => ⟨0, monicOf_one⟩
        | cons a l ih' =>
          intro h
          obtain ⟨m, hm⟩ := h a (.head _)
          obtain ⟨k, hk⟩ := ih' fun d hd => h d (.tail _ hd)
          exact ⟨m + k, hm.mul hk⟩
      exact this _ fun d hd => (ih d (hpr d hd).2.1 (hpr d hd).1).1
    obtain ⟨m, hm⟩ := hB
    obtain ⟨r, hr, e⟩ := monicQuo_spec (X ^ n - 1) hm (by decide)
    rw [← Phi_rec] at e
    -- over the rational numbers the factors are coprime in pairs, so `B` divides `x^n - 1`
    let ψ := Poly.map intRat
    have hX : ∀ k, ψ (X ^ k - 1) = X ^ k - 1 := fun k => by
      show Poly.map intRat _ = _
      rw [Hom.map_sub, Hom.map_pow, map_X, Hom.map_one]
    have hdvd : ∀ d, d ∈ properDivisors n → ∃ c, (X ^ d - 1 : Poly Rat) = ψ (Phi d) * c := fun d hd => by
      have h1 := (ih d (hpr d hd).2.1 (hpr d hd).1).2
      obtain ⟨c, hc⟩ := lprod_mem (mem_divisors.2 ⟨(hpr d hd).1, Nat.dvd_refl d⟩) Phi
      exact ⟨ψ c, by rw [← hX, ← h1, hc, Hom.map_mul]⟩
    -- one half of coprimality: `Φ_a` against `x^g - 1` for a proper divisor `g` of `a`
    have hhalf : ∀ a g, a ∈ properDivisors n → g ∣ a → g < a → Coprime (ψ (Phi a)) (X ^ g - 1) := by
      intro a g ha hg hlt
      have ha' := hpr a ha
      have hg0 := Nat.pos_of_dvd_of_pos hg ha'.1
      obtain ⟨S, hS⟩ := split_proper Phi ha'.1 hg hlt
      rw [(ih a ha'.2.1 ha'.1).2, (ih g (by omega) hg0).2] at hS
      obtain ⟨u, v, h⟩ := X_pow_sub_one_separable ha'.1
      have h1 : (X ^ a - 1 : Poly Rat) = ψ (Phi a) * (X ^ g - 1) * ψ S := by
        rw [← hX, hS, Hom.map_mul, Hom.map_mul, hX]
      rw [h1] at h
      exact coprime_factors h
    have hcop : ∀ a b, a ∈ properDivisors n → b ∈ properDivisors n → a ≠ b →
        Coprime (ψ (Phi a)) (ψ (Phi b)) := by
      have key : ∀ a b, a ∈ properDivisors n → b ∈ properDivisors n → Nat.gcd a b < a →
          Coprime (ψ (Phi a)) (ψ (Phi b)) := by
        intro a b ha hb hlt
        obtain ⟨s, t, h1⟩ := hhalf a _ ha (Nat.gcd_dvd_left a b) hlt
        obtain ⟨u, v, h2⟩ := pow_gcd_sub_one (X : Poly Rat) a b
        obtain ⟨c, hc⟩ := hdvd a ha
        obtain ⟨d, hd⟩ := hdvd b hb
        refine ⟨s + t * u * c, t * v * d, ?_⟩
        rw [← h1, ← h2, hc, hd]; grind
      intro a b ha hb hne
      by_cases h : Nat.gcd a b < a
      · exact key a b ha hb h
      · have h1 := Nat.le_of_dvd (hpr a ha).1 (Nat.gcd_dvd_left a b)
        have h2 := Nat.le_of_dvd (hpr b hb).1 (Nat.gcd_dvd_right a b)
        refine (key b a hb ha ?_).symm
        rw [Nat.gcd_comm]; omega
    obtain ⟨c, hc⟩ := lprod_dvd (nodup_properDivisors n) (f := fun d => ψ (Phi d)) (a := X ^ n - 1)
      (fun d hd => by
        obtain ⟨c, hc⟩ := hdvd d hd
        obtain ⟨w, hw⟩ := pow_sub_one_dvd (X : Poly Rat) (hpr d hd).2.2
        exact ⟨c * w, by rw [hw, hc]; grind⟩) hcop
    have hz : r = 0 := by
      apply map_injective intRat fun a b => intRat_injective
      have h1 := congrArg ψ e
      have h2 : ψ (lprod (properDivisors n) Phi) = lprod (properDivisors n) fun d => ψ (Phi d) := Hom.map_lprod ψ _ _
      rw [Hom.map_add, Hom.map_mul, h2, hX] at h1
      rw [hc] at h1
      have hm' := MonicOf.map intRat hm
      have h2' : Poly.map intRat (lprod (properDivisors n) Phi) = lprod (properDivisors n) fun d => ψ (Phi d) := h2
      rw [h2'] at hm'
      have h3 := divMonic_unique (q := ψ (Phi n)) (r := ψ r) (q' := c) (r' := 0) hm'
        (fun i hi => by rw [coeff_map, hr i hi, Hom.map_zero]) (fun i _ => coeff_zero i) (by rw [← h1]; grind)
      rw [Hom.map_zero]; exact h3.2
    rw [hz, Semiring.add_zero] at e
    refine ⟨?_, by rw [lprod_divisors hn]; exact e.symm⟩
    -- comparing leading coefficients
    have hmn := monicOf_X_pow_sub_one (R := Int) hn
    have hq0 : Phi n ≠ 0 := by
      intro h0
      rw [h0, Semiring.zero_mul] at e
      exact hmn.ne_zero (by decide) e
    obtain ⟨N, hN'⟩ := (Phi n).fin
    have hN : DegLt (Phi n) N := hN'
    clear hN'
    induction N with
    | zero => exact absurd (degLt_zero.1 hN) hq0
    | succ N ihN =>
      by_cases h : (Phi n).coeff N = 0
      · refine ihN fun i hi => ?_
        by_cases hi' : i = N
        · exact hi' ▸ h
        · exact hN i (by omega)
      · have ht := mul_top hN hm.2
        rw [hm.1, Int.mul_one, ← e] at ht
        have : N + m = n := by
          rcases Nat.lt_trichotomy (N + m) n with h' | h' | h'
          · exact absurd (hmn.1.symm.trans (ht.2 n h')) (by decide)
          · exact h'
          · exact absurd (ht.1.symm.trans (hmn.2 _ h')) h
        exact ⟨N, by rw [← ht.1, this, hmn.1], hN⟩

/-- **The product formula** `x^n - 1 = Π_{d ∣ n} Φ_d(x)` over the integers. -/
theorem prod_Phi {n : Nat} (hn : 0 < n) : lprod (divisors n) Phi = X ^ n - 1 := (Phi_spec hn).2

/-- **`Φ_n` is monic of degree `φ(n)`** with integer coefficients, for every `n ≥ 1`. -/
theorem Phi_monic {n : Nat} (hn : 0 < n) : MonicOf (Phi n) (totient n) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    obtain ⟨m, hm⟩ := (Phi_spec hn).1
    have h1 : MonicOf (lprod (properDivisors n) Phi) (lsum (properDivisors n) totient) :=
      monicOf_lprod _ _ _ fun d hd => by
        have := mem_properDivisors.1 hd
        exact ih d this.2 (Nat.pos_of_dvd_of_pos this.1 hn)
    have h2 := hm.mul h1
    rw [← lprod_divisors hn, prod_Phi hn] at h2
    have h3 := h2.deg_unique (by decide) (monicOf_X_pow_sub_one hn)
    have h4 := sum_totient n
    rw [lsum_divisors hn] at h4
    have h4 : totient n + lsum (properDivisors n) totient = n := h4
    have : m = totient n := by omega
    exact this ▸ hm

/-- The product formula determines the cyclotomic polynomials. -/
theorem Phi_unique {N : Nat} {f : Nat → Poly Int} (h : ∀ n, 0 < n → n ∣ N → lprod (divisors n) f = X ^ n - 1) :
    ∀ n, 0 < n → n ∣ N → f n = Phi n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn hN
    have h1 := h n hn hN
    rw [← prod_Phi hn, lprod_divisors hn, lprod_divisors hn] at h1
    have h2 : lprod (properDivisors n) f = lprod (properDivisors n) Phi := lprod_congr fun d hd => by
      have := mem_properDivisors.1 hd
      exact ih d this.2 (Nat.pos_of_dvd_of_pos this.1 hn) (Nat.dvd_trans this.1 hN)
    rw [h2] at h1
    obtain ⟨m, hm⟩ : ∃ m, MonicOf (lprod (properDivisors n) Phi) m :=
      ⟨_, monicOf_lprod _ _ _ fun d hd => Phi_monic (Nat.pos_of_dvd_of_pos (mem_properDivisors.1 hd).1 hn)⟩
    exact mul_monic_cancel hm h1

theorem Phi_one : Phi 1 = X - 1 := by
  have := prod_Phi (n := 1) (by decide)
  rw [show divisors 1 = [1] from rfl, lprod_cons, lprod_nil, Semiring.mul_one, Semiring.pow_one] at this
  exact this

/-! ## A prime step -/

theorem expand_X_pow_sub_one (p n : Nat) : expand p (X ^ n - 1 : Poly Int) = X ^ (p * n) - 1 := by
  rw [Hom.map_sub, Hom.map_pow, expand_X, Hom.map_one, pow_mul_eq]

theorem MonicOf.expand {f : Poly Int} {n : Nat} (h : MonicOf f n) {p : Nat} (hp : 0 < p) :
    ∃ m, MonicOf (Poly.expand p f) m := by
  -- split off the leading term
  have key : ∀ N (g : Poly Int), DegLt g N → DegLt (Poly.expand p g) (p * N) := by
    intro N
    induction N with
    | zero => intro g hg; rw [degLt_zero.1 hg, Hom.map_zero]; exact fun i _ => coeff_zero i
    | succ N ih =>
      intro g hg
      have e : g = C (g.coeff N) * X ^ N + (g - C (g.coeff N) * X ^ N) := by grind
      have h1 : DegLt (g - C (g.coeff N) * X ^ N) N := fun i hi => by
        rw [coeff_sub, coeff_C_mul]
        by_cases hi' : i = N
        · subst hi'; rw [(monicOf_X_pow i).1]; grind
        · rw [hg i (by omega), (monicOf_X_pow N).2 i (by omega)]; grind
      have h2 := ih _ h1
      rw [e, Hom.map_add, Hom.map_mul, expand_C, Hom.map_pow, expand_X, ← pow_mul_eq]
      have h3 : p * N + 1 ≤ p * (N + 1) := by rw [Nat.mul_succ]; omega
      exact DegLt.add (((monicOf_X_pow (p * N)).2.C_mul _).mono h3) (h2.mono (by omega))
  have e : f = X ^ n + (f - X ^ n) := by grind
  have h1 : DegLt (f - X ^ n) n := fun i hi => by
    rw [coeff_sub]
    by_cases hi' : i = n
    · subst hi'; rw [h.1, (monicOf_X_pow i).1]; rfl
    · rw [h.2 i (by omega), (monicOf_X_pow n).2 i (by omega)]; rfl
  refine ⟨p * n, ?_⟩
  rw [e, Hom.map_add, Hom.map_pow, expand_X, ← pow_mul_eq]
  exact (monicOf_X_pow _).add_low (key n _ h1)

/-- **The prime step.** `Φ_m(x^p) = Φ_{pm}(x)` when `p ∣ m`, and `Φ_m(x^p) = Φ_{pm}(x) Φ_m(x)` otherwise. -/
theorem Phi_prime_mul {p : Nat} (hp : Prime p) (m : Nat) (hm : 0 < m) :
    expand p (Phi m) = Phi (p * m) * if p ∣ m then 1 else Phi m := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    have h1 := congrArg (expand p) (prod_Phi hm)
    rw [expand_X_pow_sub_one, ← prod_Phi (Nat.mul_pos hp.pos hm), Hom.map_lprod,
      lprod_perm (divisors_prime_mul hp hm), lprod_append, lprod_map] at h1
    have h2 : lprod ((divisors m).filter fun d => !decide (p ∣ d)) Phi =
        lprod (divisors m) fun d => if p ∣ d then 1 else Phi d := by
      have : ∀ l : List Nat, lprod (l.filter fun d => !decide (p ∣ d)) Phi = lprod l fun d => if p ∣ d then 1 else Phi d := by
        intro l
        induction l with
        | nil => rfl
        | cons a l ih' =>
          by_cases h : p ∣ a
          · rw [List.filter_cons_of_neg (by simp [h]), lprod_cons, ih']
            simp only [h, ↓reduceIte, Semiring.one_mul]
          · rw [List.filter_cons_of_pos (by simp [h]), lprod_cons, lprod_cons, ih']
            simp only [h, ↓reduceIte]
      exact this _
    rw [h2, ← lprod_mul, lprod_divisors hm, lprod_divisors hm] at h1
    have h3 : (lprod (properDivisors m) fun d => Phi (p * d) * if p ∣ d then 1 else Phi d) =
        lprod (properDivisors m) fun d => expand p (Phi d) := lprod_congr fun d hd => by
      have := mem_properDivisors.1 hd
      exact (ih d this.2 (Nat.pos_of_dvd_of_pos this.1 hm)).symm
    rw [h3] at h1
    obtain ⟨k, hk⟩ : ∃ k, MonicOf (lprod (properDivisors m) fun d => expand p (Phi d)) k := by
      have : ∀ l : List Nat, (∀ d, d ∈ l → 0 < d) → ∃ k, MonicOf (lprod l fun d => expand p (Phi d)) k := by
        intro l
        induction l with
        | nil => exact fun _ => ⟨0, monicOf_one⟩
        | cons a l ih' =>
          intro h
          obtain ⟨i, hi⟩ := MonicOf.expand (Phi_monic (h a (.head _))) hp.pos
          obtain ⟨j, hj⟩ := ih' fun d hd => h d (.tail _ hd)
          exact ⟨i + j, hi.mul hj⟩
      exact this _ fun d hd => Nat.pos_of_dvd_of_pos (mem_properDivisors.1 hd).1 hm
    exact mul_monic_cancel hk h1

/-! ## The lower bound -/

/-- `f = 1 ± x^k + (higher powers)` with `k ≥ 1`. -/
def LowForm (f : Poly Int) : Prop :=
  ∃ k g, 0 < k ∧ ∃ s : Poly Int, (s = 1 ∨ s = -1) ∧ f = 1 + s * X ^ k + X ^ (k + 1) * g

theorem Phi_prime {p : Nat} (hp : Prime p) : Phi p * (X - 1) = X ^ p - 1 := by
  have h := Phi_prime_mul hp 1 (by decide)
  have h1 : ¬ p ∣ 1 := fun h => by have := Nat.le_of_dvd (by decide) h; have := hp.1; omega
  simp only [h1, ↓reduceIte, Nat.mul_one] at h
  rw [Phi_one, Hom.map_sub, expand_X, Hom.map_one] at h
  exact h.symm

theorem lowForm_prime {p : Nat} (hp : Prime p) : LowForm (Phi p) := by
  -- the quotient `(x^p - 1) / (x - 1)` is `1 + x + x^2 (…)`
  have key : ∀ n, ∃ g : Poly Int, (1 + X + X ^ 2 * g) * (X - 1) = X ^ (n + 2) - 1 := by
    intro n
    induction n with
    | zero => exact ⟨0, by grind⟩
    | succ n ih =>
      obtain ⟨g, hg⟩ := ih
      refine ⟨g + X ^ n, ?_⟩
      have : X ^ (n + 1 + 2) - 1 = (X ^ (n + 2) - 1) + X ^ 2 * X ^ n * (X - 1 : Poly Int) := by grind
      rw [this, ← hg]; grind
  obtain ⟨g, hg⟩ := key (p - 2)
  rw [Nat.sub_add_cancel hp.1, ← Phi_prime hp] at hg
  have hm : MonicOf (X - 1 : Poly Int) 1 := monicOf_X_sub_C 1
  refine ⟨1, g, by decide, 1, .inl rfl, ?_⟩
  rw [← mul_monic_cancel hm hg]; grind

theorem low_shift {R : Type u} [CommRing R] (x s G : R) (i j p : Nat) :
    1 + s * x ^ (i + 1 + 1 + j) + x ^ (i + 1 + 1 + j + p) * G =
      1 + x ^ (i + 1 + 1) * (s * x ^ j + x ^ j * x ^ p * G) := by grind

/-- Solving `h (1 + s x^(i+1) + …) = 1 + (…) x^(i+2)` for the first terms of `h`. -/
theorem low_solve {R : Type u} [CommRing R] {x s h g r : R} {i : Nat} (hs : s * s = 1)
    (e : h * (1 + s * x ^ (i + 1) + x ^ (i + 1 + 1) * g) = 1 + x ^ (i + 1 + 1) * r) :
    h = 1 + -s * x ^ (i + 1) +
      x ^ (i + 1 + 1) * (r - s * x ^ (i + 1) * r + x ^ i * h + s * x ^ (i + 1) * g * h - g * h) := by
  rw [Semiring.pow_succ x (i + 1), Semiring.pow_succ] at e ⊢
  generalize x ^ i = A at e ⊢
  have key : h - (1 + -s * (A * x) +
      A * x * x * (r - s * (A * x) * r + A * h + s * (A * x) * g * h - g * h)) =
      (1 - s * A * x) * (h * (1 + s * (A * x) + A * x * x * g) - (1 + A * x * x * r)) +
        (s * s - 1) * (A * A * x * x * h) := by clear e hs; grind
  apply eq_of_sub_eq_zero
  rw [key, e, hs]; clear key e hs; grind

/-- **For `n ≥ 2` the polynomial `Φ_n` has the form `1 ± x^k + (higher powers)`.** -/
theorem lowForm_Phi {n : Nat} (hn : 2 ≤ n) : LowForm (Phi n) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    obtain ⟨p, hp, m, rfl⟩ := exists_prime_dvd hn
    by_cases h1 : m = 1
    · subst h1; rw [Nat.mul_one]; exact lowForm_prime hp
    · have hm : 2 ≤ m := by
        have : m ≠ 0 := by rintro rfl; omega
        omega
      have hlt : m < p * m := by
        have := Nat.mul_le_mul_right m hp.1
        omega
      obtain ⟨k, g, hk, s, hs, e⟩ := ih m hlt hm
      have h2 := Phi_prime_mul hp m (by omega)
      have h3 : expand p (Phi m) = 1 + s * X ^ (p * k) + X ^ (p * (k + 1)) * expand p g := by
        have hs' : expand p s = s := by
          rcases hs with rfl | rfl
          · exact Hom.map_one _
          · rw [Hom.map_neg, Hom.map_one]
        rw [e, Hom.map_add, Hom.map_add, Hom.map_mul, Hom.map_mul, Hom.map_one, Hom.map_pow, Hom.map_pow, expand_X,
          hs', ← pow_mul_eq, ← pow_mul_eq]
      by_cases hd : p ∣ m
      · simp only [hd, ↓reduceIte, Semiring.mul_one] at h2
        rw [h3] at h2
        obtain ⟨j, hj⟩ : ∃ j, p * (k + 1) = p * k + 1 + j := ⟨p - 1, by rw [Nat.mul_succ]; have := hp.1; omega⟩
        exact ⟨p * k, X ^ j * expand p g, Nat.mul_pos hp.pos hk, s, hs, by rw [← h2, hj]; grind⟩
      · simp only [hd, ↓reduceIte] at h2
        obtain ⟨j, hj⟩ : ∃ j, p * k = k + 1 + j := ⟨p * k - (k + 1), by
          have := Nat.mul_le_mul_right k hp.1; omega⟩
        obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
        rw [h3, hj, Nat.mul_succ, hj] at h2
        -- solve `h (1 + s x^k + …) = 1 + (…) x^(k+1)` for the first terms of `h`
        have hss : s * s = 1 := by rcases hs with rfl | rfl <;> grind
        have e1 : Phi (p * m) * (1 + s * X ^ (i + 1) + X ^ (i + 1 + 1) * g) =
            1 + X ^ (i + 1 + 1) * (s * X ^ j + X ^ j * X ^ p * expand p g) := by
          rw [← e, ← h2]; exact low_shift _ _ _ _ _ _
        refine ⟨i + 1, _, by omega, -s, ?_, low_solve hss e1⟩
        rcases hs with rfl | rfl
        · exact .inr rfl
        · exact .inl (by grind)

theorem eval_X_pow_sub_one (q : Int) (n : Nat) : eval q (X ^ n - 1) = q ^ n - 1 := by
  rw [Hom.map_sub, Hom.map_pow, eval_X, Hom.map_one]

theorem one_lt_pow_int {q : Int} (hq : 2 ≤ q) {n : Nat} (hn : 0 < n) : 1 < q ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Int.pow_succ]
    by_cases h : n = 0
    · subst h; rw [Int.pow_zero]; omega
    · have := ih (by omega)
      have h2 : q ^ n * 2 ≤ q ^ n * q := Int.mul_le_mul_of_nonneg_left hq (by omega)
      omega

/-- `Φ_n(q)` is positive for `q ≥ 2`. -/
theorem Phi_eval_pos {q : Int} (hq : 2 ≤ q) {n : Nat} (hn : 0 < n) : 0 < eval q (Phi n) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have h1 := congrArg (eval q) (prod_Phi hn)
    rw [eval_X_pow_sub_one, lprod_divisors hn, Hom.map_mul, Hom.map_lprod] at h1
    have h2 : 0 < lprod (properDivisors n) fun d => eval q (Phi d) := by
      have : ∀ l : List Nat, (∀ d, d ∈ l → 0 < eval q (Phi d)) → 0 < lprod l fun d => eval q (Phi d) := by
        intro l
        induction l with
        | nil => exact fun _ => by rw [lprod_nil]; decide
        | cons a l ih' =>
          intro h
          rw [lprod_cons]
          exact Int.mul_pos (h a (.head _)) (ih' fun d hd => h d (.tail _ hd))
      exact this _ fun d hd => by
        have := mem_properDivisors.1 hd
        exact ih d this.2 (Nat.pos_of_dvd_of_pos this.1 hn)
    have h3 := one_lt_pow_int hq hn
    have h4 : 0 < eval q (Phi n) * lprod (properDivisors n) fun d => eval q (Phi d) := by rw [h1]; omega
    exact Int.pos_of_mul_pos_left h4 h2

/-- A polynomial of the form `1 ± x^k + …` that is positive at `q ≥ 2` is at least `q + 1` there. -/
theorem lowForm_bound {f : Poly Int} (hf : LowForm f) {q : Int} (hq : 2 ≤ q) (h0 : 0 < eval q f) :
    q + 1 ≤ eval q f := by
  obtain ⟨k, g, hk, s, hs, rfl⟩ := hf
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have h1 : 1 ≤ q ^ i := by
    by_cases h : i = 0
    · subst h; rw [Int.pow_zero]; exact Int.le_refl 1
    · have := one_lt_pow_int hq (Nat.pos_of_ne_zero h); omega
  have h2 : q ≤ q ^ (i + 1) := by
    rw [Int.pow_succ]
    have := Int.mul_le_mul_of_nonneg_right h1 (show 0 ≤ q by omega)
    omega
  rw [Hom.map_add, Hom.map_add, Hom.map_mul, Hom.map_mul, Hom.map_pow, Hom.map_pow, eval_X, Hom.map_one] at h0 ⊢
  generalize eval q g = c at h0 ⊢
  have e : q ^ (i + 1 + 1) * c = q ^ (i + 1) * (q * c) := by rw [Int.pow_succ q (i + 1), Int.mul_assoc]
  rw [e] at h0 ⊢
  generalize q ^ (i + 1) = Q at h0 h2 ⊢
  have hQ : 0 < Q := by omega
  -- `0 < 1 ± Q + Q (q c)` forces `q c ≥ 0`, or `q c ≥ 1` and hence `c ≥ 1`
  rcases hs with rfl | rfl
  · rw [Hom.map_one] at h0 ⊢
    have hc : 0 ≤ c := by
      apply Int.not_lt.1
      intro hc
      have a1 : q * c ≤ q * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have a2 : Q * (q * c) ≤ Q * (-2) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have a1 : 0 ≤ Q * (q * c) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) hc)
    omega
  · rw [Hom.map_neg, Hom.map_one] at h0 ⊢
    have hc : 1 ≤ c := by
      apply Int.not_lt.1
      intro hc
      have a1 : q * c ≤ q * 0 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have a2 : Q * (q * c) ≤ Q * 0 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have a1 : q * 1 ≤ q * c := Int.mul_le_mul_of_nonneg_left hc (by omega)
    have a2 : Q * 2 ≤ Q * (q * c) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-- **The lower bound** `Φ_n(q) ≥ q + 1` for all `n ≥ 2` and `q ≥ 2`. It is attained for `n = 2`. -/
theorem Phi_ge {n : Nat} (hn : 2 ≤ n) {q : Int} (hq : 2 ≤ q) : q + 1 ≤ eval q (Phi n) :=
  lowForm_bound (lowForm_Phi hn) hq (Phi_eval_pos hq (by omega))

/-- **Witt's inequality** `Φ_n(q) > q - 1` for all `n ≥ 2` and `q ≥ 2`. -/
theorem Phi_gt {n : Nat} (hn : 2 ≤ n) {q : Int} (hq : 2 ≤ q) : q - 1 < eval q (Phi n) := by
  have := Phi_ge hn hq; omega

/-- For `d ∣ n`, `d < n`: `q^n - 1 = Φ_n(q) (q^d - 1) S`. -/
theorem Phi_dvd_quotient {n d : Nat} (hn : 0 < n) (hd : d ∣ n) (hlt : d < n) (q : Int) :
    ∃ S : Int, q ^ n - 1 = eval q (Phi n) * (q ^ d - 1) * S := by
  obtain ⟨S, hS⟩ := split_proper Phi hn hd hlt
  rw [prod_Phi hn, prod_Phi (Nat.pos_of_dvd_of_pos hd hn)] at hS
  exact ⟨eval q S, by rw [← eval_X_pow_sub_one, hS, Hom.map_mul, Hom.map_mul, eval_X_pow_sub_one]⟩

/-! ## Prime divisors of the values -/

theorem LowForm.eval_mod {f : Poly Int} (hf : LowForm f) (q : Int) : ∃ c, eval q f = 1 + q * c := by
  obtain ⟨k, g, hk, s, _, rfl⟩ := hf
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  refine ⟨eval q s * q ^ i + q ^ (i + 1) * eval q g, ?_⟩
  rw [Hom.map_add, Hom.map_add, Hom.map_mul, Hom.map_mul, Hom.map_pow, Hom.map_pow, eval_X, Hom.map_one]
  grind

/-- An integer that `p` divides becomes zero in the field with `p` elements. -/
noncomputable def modHom (p : Nat) [IsPrime p] : Hom Int (Fin p) where
  toFun n := (n : Fin p)
  map_add := Ring.intCast_add
  map_mul := Ring.intCast_mul
  map_one := Ring.intCast_one

theorem modHom_eq_zero {p : Nat} [h : IsPrime p] (n : Int) : modHom p n = 0 ↔ (p : Int) ∣ n := by
  have hp : modHom p (p : Int) = 0 := (Ring.intCast_natCast p).trans (fin_char p)
  constructor
  · intro hn
    have h1 := Int.emod_add_mul_ediv n p
    have hp0 : (0 : Int) < p := Int.natCast_pos.2 h.out.pos
    have h2 := Int.emod_nonneg n (show (p : Int) ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos n hp0
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le h2
    have h4 : modHom p (n % p) = 0 := by
      have : n % p = n - p * (n / p) := by omega
      rw [this, Hom.map_sub, Hom.map_mul, hn, hp]; grind
    rw [hr] at h4
    have h5 := (natCast_eq_zero_iff h.out (fin_char p) r).1 ((Ring.intCast_natCast r).symm.trans h4)
    have h6 := Nat.eq_zero_of_dvd_of_lt h5 (by omega)
    exact Int.dvd_of_emod_eq_zero (by rw [hr, h6]; rfl)
  · rintro ⟨c, rfl⟩; rw [Hom.map_mul, hp, Semiring.zero_mul]

/-- **A prime `p` that divides `Φ_n(a)` but not `n` satisfies `p ≡ 1 (mod n)`.** The class of `a`
modulo `p` then has multiplicative order `n`. -/
theorem prime_dvd_Phi {n p : Nat} (hn : 0 < n) (hp : Prime p) {a : Int} (h : (p : Int) ∣ eval a (Phi n))
    (hpn : ¬ p ∣ n) : n ∣ p - 1 := by
  haveI : IsPrime p := ⟨hp⟩
  let φ := modHom p
  let x : Fin p := φ a
  have h1 : φ (eval a (Phi n)) = 0 := (modHom_eq_zero _).2 h
  have hx : x ^ n = 1 := by
    obtain ⟨c, hc⟩ := lprod_mem (mem_divisors.2 ⟨hn, Nat.dvd_refl n⟩) Phi
    rw [prod_Phi hn] at hc
    have h2 := congrArg (fun f => φ (eval a f)) hc
    simp only [eval_X_pow_sub_one] at h2
    rw [Hom.map_sub, Hom.map_pow, Hom.map_one, Hom.map_mul, Hom.map_mul, h1] at h2
    exact eq_of_sub_eq_zero (h2.trans (Semiring.zero_mul _))
  obtain ⟨m, hm⟩ := exists_order hn hx
  have hmn : m ∣ n := (hm.pow_eq_one_iff n).1 hx
  have hord : m = n := by
    apply Classical.byContradiction
    intro hne
    have hlt : m < n := by have := Nat.le_of_dvd hn hmn; omega
    obtain ⟨S, hS⟩ := split_proper Phi hn hmn hlt
    rw [prod_Phi hn, prod_Phi hm.1] at hS
    -- `x^n - 1` has a double root at `a` modulo `p`, so its derivative vanishes there
    have h2 : φ (eval a (X ^ m - 1)) = 0 := by
      rw [eval_X_pow_sub_one, Hom.map_sub, Hom.map_pow, Hom.map_one]
      show x ^ m - 1 = 0
      rw [hm.2.1]; grind
    have h3 := congrArg (fun f => φ (eval a (deriv f))) hS
    simp only [deriv_mul, Hom.map_add, Hom.map_mul, h1, h2] at h3
    rw [deriv_sub, deriv_X_pow, deriv_one] at h3
    simp only [Hom.map_sub, Hom.map_mul, Hom.map_pow, eval_X, Hom.map_natCast, Hom.map_zero] at h3
    have h4 : (n : Fin p) * x ^ (n - 1) = 0 := by
      have : (n : Fin p) * x ^ (n - 1) - 0 = 0 := h3.trans (by grind)
      rw [← this]; grind
    rcases mul_eq_zero_or h4 with h5 | h5
    · exact hpn ((natCast_eq_zero_iff hp (fin_char p) n).1 h5)
    · exact pow_ne_zero (ne_zero_of_pow hn hx) _ h5
  subst hord
  have h2 := length_unitList (F := Fin p)
  rw [size_fin] at h2
  have h3 := pow_length_eq_one (nodup_unitList (F := Fin p)) (fun a ha => mem_unitList.1 ha)
    (fun a b ha hb => mem_unitList.2 (mul_ne_zero (mem_unitList.1 ha) (mem_unitList.1 hb)))
    (mem_unitList.2 (ne_zero_of_pow hn hx))
  rw [show (unitList (Fin p)).length = p - 1 by omega] at h3
  exact (hm.pow_eq_one_iff _).1 h3

/-- **For every `n ≥ 1` there are infinitely many primes `p ≡ 1 (mod n)`:** one above every bound. -/
theorem infinitely_many_primes {n : Nat} (hn : 0 < n) (N : Nat) : ∃ p, Prime p ∧ N < p ∧ n ∣ p - 1 := by
  -- it is enough to treat multiples of `n` that are at least 2
  have key : ∀ n, 2 ≤ n → ∃ p, Prime p ∧ N < p ∧ n ∣ p - 1 := by
    intro n hn
    let a : Nat := n * fact N
    have ha : 2 ≤ a := by
      have := Nat.mul_le_mul_left n (fact_pos N)
      omega
    have h1 := Phi_ge hn (q := (a : Int)) (by omega)
    obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ eval (a : Int) (Phi n) by omega)
    rw [hv] at h1
    obtain ⟨p, hp, hpv⟩ := exists_prime_dvd (n := v) (by omega)
    have h2 : (p : Int) ∣ eval (a : Int) (Phi n) := hv ▸ Int.natCast_dvd_natCast.2 hpv
    have hpa : ¬ p ∣ a := by
      intro hd
      obtain ⟨c, hc⟩ := (lowForm_Phi hn).eval_mod a
      rw [hc] at h2
      have h3 : (p : Int) ∣ a * c := Int.dvd_trans (Int.natCast_dvd_natCast.2 hd) (Int.dvd_mul_right _ _)
      have h4 := (Int.dvd_add_left h3).1 h2
      have h5 : p ∣ 1 := Int.natCast_dvd_natCast.1 h4
      have := Nat.le_of_dvd (by decide) h5
      have := hp.1
      omega
    refine ⟨p, hp, ?_, prime_dvd_Phi (by omega) hp h2 fun hd => hpa (Nat.dvd_trans hd (Nat.dvd_mul_right _ _))⟩
    exact Nat.not_le.1 fun hle => hpa (Nat.dvd_trans (dvd_fact hp.pos hle) (Nat.dvd_mul_left _ _))
  obtain ⟨p, h1, h2, h3⟩ := key (n * 2) (by omega)
  exact ⟨p, h1, h2, Nat.dvd_trans (Nat.dvd_mul_right n 2) h3⟩

end FiniteFieldsCyclotomy
