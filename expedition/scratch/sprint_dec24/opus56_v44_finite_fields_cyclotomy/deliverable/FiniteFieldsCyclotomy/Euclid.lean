import FiniteFieldsCyclotomy.Poly

/-!
# Polynomials over a field: division, Bezout, roots, unique factorisation
-/

namespace FiniteFieldsCyclotomy

open Lean.Grind

universe u v

namespace Poly

section Ring

variable {R : Type u} [CommRing R]

instance : Dvd (Poly R) := ⟨fun a b => ∃ c, b = a * c⟩

theorem dvd_iff {a b : Poly R} : a ∣ b ↔ ∃ c, b = a * c := Iff.rfl

theorem dvd_refl (a : Poly R) : a ∣ a := ⟨1, by grind⟩
theorem dvd_trans {a b c : Poly R} (h : a ∣ b) (h' : b ∣ c) : a ∣ c := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := h'
  exact ⟨x * y, by grind⟩
theorem dvd_zero (a : Poly R) : a ∣ 0 := ⟨0, by grind⟩
theorem dvd_mul_right (a b : Poly R) : a ∣ a * b := ⟨b, rfl⟩
theorem dvd_mul_left (a b : Poly R) : a ∣ b * a := ⟨b, by grind⟩
theorem dvd_mul_of_dvd {a b : Poly R} (h : a ∣ b) (c : Poly R) : a ∣ b * c := dvd_trans h (dvd_mul_right b c)
theorem dvd_add {a b c : Poly R} (h : a ∣ b) (h' : a ∣ c) : a ∣ b + c := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := h'
  exact ⟨x + y, by grind⟩
theorem dvd_sub {a b c : Poly R} (h : a ∣ b) (h' : a ∣ c) : a ∣ b - c := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := h'
  exact ⟨x - y, by grind⟩

/-- The factor theorem: `p = (x - a) q + p(a)`. -/
theorem eq_mul_add_eval (p : Poly R) (a : R) : ∃ q, p = (X - C a) * q + C (eval a p) := by
  obtain ⟨q, r, h, hr⟩ := divMonic_exists (monicOf_X_sub_C a) p
  refine ⟨q, ?_⟩
  have hr := eq_C_of_degLt hr
  have h2 : eval a p = r.coeff 0 := by
    rw [h, Hom.map_add, Hom.map_mul, Hom.map_sub, eval_X, eval_C, hr, eval_C]
    simp only [coeff_C, ↓reduceIte]; grind
  rw [h2, ← hr, CommSemiring.mul_comm]; exact h

/-- `a` is a root of `p` exactly when `x - a` divides `p`. -/
theorem root_iff_dvd {p : Poly R} {a : R} : eval a p = 0 ↔ (X - C a) ∣ p := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := eq_mul_add_eval p a
    refine ⟨q, ?_⟩
    have : (C 0 : Poly R) = 0 := rfl
    rw [h, this, Semiring.add_zero] at hq
    exact hq
  · rintro ⟨q, rfl⟩
    rw [Hom.map_mul, Hom.map_sub, eval_X, eval_C]; grind

end Ring

section Field

variable {F : Type u} [Fld F]

/-- A nonzero polynomial has a last nonzero coefficient. -/
theorem exists_top {p : Poly F} (h : p ≠ 0) : ∃ n, p.coeff n ≠ 0 ∧ DegLt p (n + 1) := by
  obtain ⟨N, hN'⟩ := p.fin
  have hN : DegLt p N := hN'
  clear hN'
  induction N with
  | zero => exact absurd (degLt_zero.1 hN) h
  | succ N ih =>
    by_cases e : p.coeff N = 0
    · refine ih fun i hi => ?_
      by_cases hi' : i = N
      · exact hi' ▸ e
      · exact hN i (by omega)
    · exact ⟨N, e, hN⟩

open Classical in
/-- The degree of a polynomial. The zero polynomial gets the value 0. -/
noncomputable def deg (p : Poly F) : Nat := if h : p ≠ 0 then (exists_top h).choose else 0

theorem deg_spec {p : Poly F} (h : p ≠ 0) : p.coeff (deg p) ≠ 0 ∧ DegLt p (deg p + 1) := by
  rw [deg]; simp only [h, ne_eq, not_false_eq_true, ↓reduceDIte]
  exact (exists_top h).choose_spec

theorem deg_eq {p : Poly F} {n : Nat} (h : p.coeff n ≠ 0) (h' : DegLt p (n + 1)) : deg p = n := by
  have hp : p ≠ 0 := by rintro rfl; exact h (coeff_zero n)
  have hs := deg_spec hp
  rcases Nat.lt_trichotomy (deg p) n with hl | hl | hl
  · exact absurd (hs.2 n hl) h
  · exact hl
  · exact absurd (h' _ hl) hs.1

theorem MonicOf.deg_eq {p : Poly F} {n : Nat} (h : MonicOf p n) : deg p = n :=
  Poly.deg_eq (h.1 ▸ DivRing.one_ne_zero) h.2

/-- The leading coefficient. -/
noncomputable def lead (p : Poly F) : F := p.coeff (deg p)

theorem lead_ne_zero {p : Poly F} (h : p ≠ 0) : lead p ≠ 0 := (deg_spec h).1

/-- A polynomial with leading coefficient 1. -/
def Monic (p : Poly F) : Prop := ∃ n, MonicOf p n

theorem monic_iff {p : Poly F} (h : p ≠ 0) : Monic p ↔ lead p = 1 := by
  constructor
  · rintro ⟨n, hn⟩; rw [lead, hn.deg_eq, hn.1]
  · intro e; exact ⟨deg p, e, (deg_spec h).2⟩

/-- Dividing by the leading coefficient makes a nonzero polynomial monic. -/
theorem monicOf_normalise {p : Poly F} (h : p ≠ 0) : MonicOf (C (lead p)⁻¹ * p) (deg p) :=
  ⟨by rw [coeff_C_mul]; exact inv_mul (lead_ne_zero h), (deg_spec h).2.C_mul _⟩

theorem eq_lead_mul {p : Poly F} (h : p ≠ 0) : p = C (lead p) * (C (lead p)⁻¹ * p) := by
  rw [← Semiring.mul_assoc, ← C_mul, DivRing.mul_inv _ (lead_ne_zero h), ← one_def, Semiring.one_mul]

/-- The degree of a product, and the absence of zero divisors. -/
theorem mul_ne_zero_deg {p q : Poly F} (hp : p ≠ 0) (hq : q ≠ 0) :
    p * q ≠ 0 ∧ deg (p * q) = deg p + deg q ∧ lead (p * q) = lead p * lead q := by
  have h := mul_top (deg_spec hp).2 (deg_spec hq).2
  have h0 : (p * q).coeff (deg p + deg q) ≠ 0 := h.1 ▸ mul_ne_zero (deg_spec hp).1 (deg_spec hq).1
  have hd := deg_eq h0 h.2
  exact ⟨fun e => h0 (e ▸ coeff_zero _), hd, by rw [lead, hd]; exact h.1⟩

theorem deg_mul {p q : Poly F} (hp : p ≠ 0) (hq : q ≠ 0) : deg (p * q) = deg p + deg q :=
  (mul_ne_zero_deg hp hq).2.1

theorem poly_mul_eq_zero {p q : Poly F} (h : p * q = 0) : p = 0 ∨ q = 0 := by
  apply Classical.byContradiction
  intro hn
  exact (mul_ne_zero_deg (fun e => hn (.inl e)) fun e => hn (.inr e)).1 h

theorem poly_mul_left_cancel {p q r : Poly F} (hp : p ≠ 0) (h : p * q = p * r) : q = r := by
  have : p * (q - r) = 0 := by grind
  exact eq_of_sub_eq_zero ((poly_mul_eq_zero this).resolve_left hp)

theorem poly_one_ne_zero : (1 : Poly F) ≠ 0 := monicOf_one.ne_zero DivRing.one_ne_zero

/-- **Division with remainder.** For `b ≠ 0` there are unique `q`, `r` with `a = q b + r` such that `r`
has smaller degree than `b`. When `b` is constant this says `r = 0`. -/
theorem euclidean_division (a : Poly F) {b : Poly F} (hb : b ≠ 0) :
    ∃ q r, (a = q * b + r ∧ DegLt r (deg b)) ∧
      ∀ q' r', a = q' * b + r' → DegLt r' (deg b) → q' = q ∧ r' = r := by
  have hm := monicOf_normalise hb
  have hl := lead_ne_zero hb
  obtain ⟨q, r, h, hr⟩ := divMonic_exists hm a
  refine ⟨q * C (lead b)⁻¹, r, ⟨by rw [h]; grind, hr⟩, fun q' r' h' hr' => ?_⟩
  have e : q' * b = q' * C (lead b) * (C (lead b)⁻¹ * b) := by
    rw [Semiring.mul_assoc, ← eq_lead_mul hb]
  have := divMonic_unique (q := q' * C (lead b)) (q' := q) hm hr' hr (by rw [← e, ← h', h])
  refine ⟨?_, this.2⟩
  rw [← this.1, Semiring.mul_assoc, ← C_mul, DivRing.mul_inv _ hl, ← one_def, Semiring.mul_one]

/-- The remainder is zero, or its degree is smaller. -/
theorem degLt_iff {r : Poly F} {n : Nat} : DegLt r n ↔ r = 0 ∨ deg r < n := by
  constructor
  · intro h
    by_cases e : r = 0
    · exact .inl e
    · exact .inr (Nat.not_le.1 fun hle => (deg_spec e).1 (h _ hle))
  · rintro (rfl | h)
    · exact fun i _ => coeff_zero i
    · by_cases e : r = 0
      · exact e ▸ fun i _ => coeff_zero i
      · exact (deg_spec e).2.mono h

/-! ## Greatest common divisors -/

/-- `d` is a greatest common divisor of `f` and `g`, monic unless both are zero. -/
structure IsGcd (d f g : Poly F) : Prop where
  dvd_left : d ∣ f
  dvd_right : d ∣ g
  greatest : ∀ e, e ∣ f → e ∣ g → e ∣ d
  normal : d = 0 ∨ Monic d

/-- **Bezout.** Every two polynomials have a greatest common divisor of the form `u f + v g`. -/
theorem bezout (f g : Poly F) : ∃ d u v, IsGcd d f g ∧ u * f + v * g = d := by
  have key : ∀ n (f g : Poly F), DegLt g n → ∃ d u v, d ∣ f ∧ d ∣ g ∧ u * f + v * g = d := by
    intro n
    induction n with
    | zero =>
      intro f g hg
      rw [degLt_zero.1 hg]
      exact ⟨f, 1, 0, dvd_refl f, dvd_zero f, by grind⟩
    | succ n ih =>
      intro f g hg
      by_cases h0 : g = 0
      · subst h0; exact ⟨f, 1, 0, dvd_refl f, dvd_zero f, by grind⟩
      · obtain ⟨q, r, ⟨h, hr⟩, _⟩ := euclidean_division f h0
        have hdeg := (degLt_iff.1 hg).resolve_left h0
        obtain ⟨d, u, v, h1, h2, h3⟩ := ih g r (hr.mono (by omega))
        refine ⟨d, v, u - v * q, ?_, h1, by rw [h, ← h3]; grind⟩
        rw [h, CommSemiring.mul_comm]
        exact dvd_add (dvd_mul_of_dvd h1 q) h2
  obtain ⟨M, hM⟩ := g.fin
  obtain ⟨d, u, v, h1, h2, h3⟩ := key M f g hM
  have hg : ∀ e, e ∣ f → e ∣ g → e ∣ d := by
    rintro e ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨u * x + v * y, by rw [← h3]; grind⟩
  by_cases h0 : d = 0
  · exact ⟨d, u, v, ⟨h1, h2, hg, .inl h0⟩, h3⟩
  · have hd : C (lead d)⁻¹ * d ∣ d := ⟨C (lead d), by
      have := eq_lead_mul h0; grind⟩
    refine ⟨C (lead d)⁻¹ * d, C (lead d)⁻¹ * u, C (lead d)⁻¹ * v, ⟨dvd_trans hd h1, dvd_trans hd h2,
      fun e he he' => dvd_trans (hg e he he') (dvd_mul_left _ _), .inr ⟨_, monicOf_normalise h0⟩⟩, ?_⟩
    rw [← h3]; grind

theorem monic_eq_of_smul {p : Poly F} {c : F} {n m : Nat} (hp : MonicOf p n) (h : MonicOf (C c * p) m) : c = 1 := by
  have h1 := h.1
  rw [coeff_C_mul] at h1
  rcases Nat.lt_trichotomy m n with hl | hl | hl
  · have := h.2 n hl
    rw [coeff_C_mul, hp.1, Semiring.mul_one] at this
    rw [this, Semiring.zero_mul] at h1
    exact absurd h1.symm DivRing.one_ne_zero
  · rw [hl, hp.1, Semiring.mul_one] at h1; exact h1
  · rw [hp.2 m hl, Semiring.mul_zero] at h1
    exact absurd h1.symm DivRing.one_ne_zero

theorem deg_le_of_dvd {p q : Poly F} (hq : q ≠ 0) (h : p ∣ q) : deg p ≤ deg q := by
  obtain ⟨c, rfl⟩ := h
  have hp : p ≠ 0 := by rintro rfl; exact hq (Semiring.zero_mul c)
  have hc : c ≠ 0 := by rintro rfl; exact hq (Semiring.mul_zero p)
  rw [deg_mul hp hc]; omega

/-- Two monic polynomials that divide each other are equal. -/
theorem monic_dvd_antisymm {p q : Poly F} (hp : Monic p) (hq : Monic q) (h : p ∣ q) (h' : q ∣ p) : p = q := by
  obtain ⟨n, hn⟩ := hp
  obtain ⟨m, hm⟩ := hq
  have hp0 := hn.ne_zero DivRing.one_ne_zero
  have hq0 := hm.ne_zero DivRing.one_ne_zero
  have h1 := deg_le_of_dvd hq0 h
  have h2 := deg_le_of_dvd hp0 h'
  obtain ⟨c, rfl⟩ := h
  have hc : c ≠ 0 := by rintro rfl; exact hq0 (Semiring.mul_zero p)
  have h3 := deg_mul hp0 hc
  have e := eq_C_of_degLt (p := c) (degLt_iff.2 (.inr (by omega)))
  rw [e, CommSemiring.mul_comm] at hm ⊢
  rw [monic_eq_of_smul hn hm, ← one_def, Semiring.one_mul]

/-- The greatest common divisor is unique. -/
theorem gcd_unique {d e f g : Poly F} (hd : IsGcd d f g) (he : IsGcd e f g) : d = e := by
  have h1 := he.greatest d hd.dvd_left hd.dvd_right
  have h2 := hd.greatest e he.dvd_left he.dvd_right
  rcases hd.normal with h | h
  · subst h
    obtain ⟨c, rfl⟩ := h1
    exact (Semiring.zero_mul c).symm
  · rcases he.normal with h' | h'
    · subst h'
      obtain ⟨c, rfl⟩ := h2
      exact Semiring.zero_mul c
    · exact monic_dvd_antisymm h h' h1 h2

/-- The greatest common divisor. -/
noncomputable def gcd (f g : Poly F) : Poly F := (bezout f g).choose

theorem gcd_isGcd (f g : Poly F) : IsGcd (gcd f g) f g := (bezout f g).choose_spec.choose_spec.choose_spec.1

theorem gcd_eq_comb (f g : Poly F) : ∃ u v, u * f + v * g = gcd f g :=
  ⟨_, _, (bezout f g).choose_spec.choose_spec.choose_spec.2⟩

theorem gcd_eq_one_iff {f g : Poly F} : gcd f g = 1 ↔ ∃ u v, u * f + v * g = 1 := by
  constructor
  · intro h; exact h ▸ gcd_eq_comb f g
  · rintro ⟨u, v, h⟩
    refine gcd_unique (gcd_isGcd f g) ⟨⟨f, by grind⟩, ⟨g, by grind⟩, ?_, .inr ⟨0, monicOf_one⟩⟩
    rintro e ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨u * x + v * y, by rw [← h]; grind⟩

/-! ## Irreducible polynomials -/

/-- `p` is irreducible: it is not constant, and in every factorisation one factor is constant. -/
def Irred (p : Poly F) : Prop := ¬ DegLt p 1 ∧ ∀ a b, p = a * b → DegLt a 1 ∨ DegLt b 1

theorem Irred.ne_zero {p : Poly F} (h : Irred p) : p ≠ 0 := by
  rintro rfl; exact h.1 fun i _ => coeff_zero i

theorem Irred.deg_pos {p : Poly F} (h : Irred p) : 0 < deg p :=
  Nat.pos_of_ne_zero fun e => h.1 (degLt_iff.2 (.inr (by omega)))

/-- If an irreducible polynomial does not divide `f`, then `1` is a combination of the two. -/
theorem Irred.coprime {p f : Poly F} (hp : Irred p) (h : ¬ p ∣ f) : ∃ u v, u * p + v * f = 1 := by
  obtain ⟨d, u, v, hd, hc⟩ := bezout p f
  obtain ⟨c, e⟩ := hd.dvd_left
  have hd0 : d ≠ 0 := by rintro rfl; exact hp.ne_zero (e.trans (Semiring.zero_mul c))
  rcases hp.2 d c e with h1 | h1
  · have e1 := eq_C_of_degLt h1
    have hne : d.coeff 0 ≠ 0 := fun h0 => hd0 (by rw [e1, h0]; rfl)
    refine ⟨C (d.coeff 0)⁻¹ * u, C (d.coeff 0)⁻¹ * v, ?_⟩
    have : C (d.coeff 0)⁻¹ * d = 1 := by
      conv => lhs; rw [e1]
      simp only [coeff_C, ↓reduceIte]
      rw [← C_mul, inv_mul hne, ← one_def]
    rw [← this, ← hc]; grind
  · have e1 := eq_C_of_degLt h1
    have hne : c.coeff 0 ≠ 0 := fun h0 => hp.ne_zero (by rw [e, e1, h0]; exact Semiring.mul_zero d)
    refine absurd (dvd_trans ⟨C (c.coeff 0)⁻¹, ?_⟩ hd.dvd_right) h
    rw [e, e1]
    simp only [coeff_C, ↓reduceIte]
    rw [Semiring.mul_assoc, ← C_mul, DivRing.mul_inv _ hne, ← one_def, Semiring.mul_one]

/-- Irreducible polynomials are prime. -/
theorem Irred.dvd_mul {p a b : Poly F} (hp : Irred p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact .inl ha
  · obtain ⟨u, v, e⟩ := hp.coprime ha
    obtain ⟨c, hc⟩ := h
    refine .inr ⟨u * b + v * c, ?_⟩
    have : b = (u * p + v * a) * b := by rw [e, Semiring.one_mul]
    rw [this]
    have : v * (a * b) = v * (p * c) := by rw [hc]
    grind

theorem Irred.dvd_lprod {ι : Type v} {p : Poly F} (hp : Irred p) {l : List ι} {f : ι → Poly F}
    (h : p ∣ lprod l f) : ∃ x, x ∈ l ∧ p ∣ f x := by
  induction l with
  | nil =>
    have := deg_le_of_dvd poly_one_ne_zero h
    have h1 := hp.deg_pos
    rw [monicOf_one.deg_eq] at this
    omega
  | cons a l ih =>
    rcases hp.dvd_mul h with h | h
    · exact ⟨a, .head _, h⟩
    · obtain ⟨x, hx, h⟩ := ih h; exact ⟨x, .tail _ hx, h⟩

/-- A divisor of an irreducible polynomial that is itself not constant equals it up to a constant. -/
theorem Irred.eq_of_dvd {p q : Poly F} (hp : Irred p) (hq : Irred q) (mp : Monic p) (mq : Monic q)
    (h : p ∣ q) : p = q := by
  refine monic_dvd_antisymm mp mq h ?_
  obtain ⟨c, e⟩ := h
  have h1 := eq_C_of_degLt ((hq.2 p c e).resolve_left hp.1)
  have hne : c.coeff 0 ≠ 0 := fun h0 => hq.ne_zero (by rw [e, h1, h0]; exact Semiring.mul_zero p)
  refine ⟨C (c.coeff 0)⁻¹, ?_⟩
  rw [e, h1]
  simp only [coeff_C, ↓reduceIte]
  rw [Semiring.mul_assoc, ← C_mul, DivRing.mul_inv _ hne, ← one_def, Semiring.mul_one]

/-- Factors of monic polynomials can be chosen monic. -/
theorem monic_factors {p a b : Poly F} (hp : Monic p) (h : p = a * b) :
    ∃ a' b', Monic a' ∧ Monic b' ∧ p = a' * b' ∧ deg a' = deg a ∧ deg b' = deg b := by
  obtain ⟨n, hn⟩ := hp
  have hp0 := hn.ne_zero DivRing.one_ne_zero
  have ha : a ≠ 0 := by rintro rfl; exact hp0 (h.trans (Semiring.zero_mul b))
  have hb : b ≠ 0 := by rintro rfl; exact hp0 (h.trans (Semiring.mul_zero a))
  have hl : lead a * lead b = 1 := by
    rw [← (mul_ne_zero_deg ha hb).2.2, ← h]; exact (monic_iff hp0).1 ⟨n, hn⟩
  have ma := monicOf_normalise ha
  have mb := monicOf_normalise hb
  refine ⟨_, _, ⟨_, ma⟩, ⟨_, mb⟩, ?_, ma.deg_eq, mb.deg_eq⟩
  have e1 := eq_lead_mul ha
  have e2 := eq_lead_mul hb
  have e3 : (C (lead a) * C (lead b) : Poly F) = 1 := by rw [← C_mul, hl]; rfl
  calc p = a * b := h
    _ = (C (lead a) * (C (lead a)⁻¹ * a)) * (C (lead b) * (C (lead b)⁻¹ * b)) := by rw [← e1, ← e2]
    _ = (C (lead a) * C (lead b)) * ((C (lead a)⁻¹ * a) * (C (lead b)⁻¹ * b)) := by grind
    _ = _ := by rw [e3, Semiring.one_mul]

theorem monic_deg_zero {p : Poly F} (hp : Monic p) (h : deg p = 0) : p = 1 := by
  obtain ⟨n, hn⟩ := hp
  have e := hn.deg_eq
  rw [h] at e
  subst e
  rw [eq_C_of_degLt hn.2, hn.1]; rfl

/-- **Existence of the factorisation** into monic irreducible polynomials. -/
theorem exists_factorisation {p : Poly F} (hp : Monic p) :
    ∃ l : List (Poly F), (∀ q, q ∈ l → Irred q ∧ Monic q) ∧ lprod l (fun q => q) = p := by
  generalize hn : deg p = n
  induction n using Nat.strongRecOn generalizing p with
  | _ n ih =>
    by_cases hi : Irred p
    · exact ⟨[p], fun q hq => List.mem_singleton.1 hq ▸ ⟨hi, hp⟩, Semiring.mul_one p⟩
    · by_cases h0 : deg p = 0
      · exact ⟨[], fun q hq => by simp at hq, (monic_deg_zero hp h0).symm⟩
      · have hp0 : p ≠ 0 := by obtain ⟨m, hm⟩ := hp; exact hm.ne_zero DivRing.one_ne_zero
        have : ∃ a b, p = a * b ∧ ¬ (DegLt a 1 ∨ DegLt b 1) := by
          apply Classical.byContradiction
          intro hne
          refine hi ⟨fun h => ?_, fun a b e => Classical.byContradiction fun h => hne ⟨a, b, e, h⟩⟩
          rcases degLt_iff.1 h with h | h
          · exact hp0 h
          · omega
        obtain ⟨a, b, e, hab⟩ := this
        have ha0 : a ≠ 0 := by rintro rfl; exact hab (.inl fun i _ => coeff_zero i)
        have hb0 : b ≠ 0 := by rintro rfl; exact hab (.inr fun i _ => coeff_zero i)
        have ha1 : 0 < deg a := Nat.pos_of_ne_zero fun h => hab (.inl (degLt_iff.2 (.inr (by omega))))
        have hb1 : 0 < deg b := Nat.pos_of_ne_zero fun h => hab (.inr (degLt_iff.2 (.inr (by omega))))
        have hd := deg_mul ha0 hb0
        rw [← e] at hd
        obtain ⟨a', b', ma, mb, e', da, db⟩ := monic_factors hp e
        obtain ⟨l, hl, el⟩ := ih (deg a') (by omega) ma rfl
        obtain ⟨m, hm, em⟩ := ih (deg b') (by omega) mb rfl
        refine ⟨l ++ m, fun q hq => (List.mem_append.1 hq).elim (hl q) (hm q), ?_⟩
        rw [lprod_append, el, em, e']

/-- **Uniqueness of the factorisation** up to the order of the factors. -/
theorem factorisation_unique {l m : List (Poly F)} (hl : ∀ q, q ∈ l → Irred q ∧ Monic q)
    (hm : ∀ q, q ∈ m → Irred q ∧ Monic q) (h : lprod l (fun q => q) = lprod m fun q => q) : l.Perm m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => exact .nil
    | cons a m =>
      exfalso
      have ha := (hm a (.head _)).1
      have := deg_le_of_dvd poly_one_ne_zero (p := a) ⟨_, h⟩
      rw [monicOf_one.deg_eq] at this
      have := ha.deg_pos
      omega
  | cons a l ih =>
    have ha := hl a (.head _)
    obtain ⟨b, hb, hab⟩ := ha.1.dvd_lprod (l := m) (f := fun q => q) ⟨_, h.symm⟩
    have e := ha.1.eq_of_dvd (hm b hb).1 ha.2 (hm b hb).2 hab
    subst e
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hb
    have hp : (s ++ a :: t).Perm (a :: (s ++ t)) := List.perm_middle
    refine List.Perm.trans (.cons a (ih (fun q hq => hl q (.tail _ hq))
      (fun q hq => hm q (hp.symm.subset (.tail _ hq))) ?_)) hp.symm
    rw [lprod_perm hp, lprod_cons, lprod_cons] at h
    exact poly_mul_left_cancel ha.1.ne_zero h

/-- Every nonzero polynomial is a constant times a product of monic irreducible polynomials, and
the factors are unique up to order. -/
theorem unique_factorisation {p : Poly F} (hp : p ≠ 0) :
    ∃ l : List (Poly F), (∀ q, q ∈ l → Irred q ∧ Monic q) ∧ p = C (lead p) * lprod l (fun q => q) ∧
      ∀ (c : F) (m : List (Poly F)), (∀ q, q ∈ m → Irred q ∧ Monic q) → p = C c * lprod m (fun q => q) →
        c = lead p ∧ m.Perm l := by
  obtain ⟨l, hl, e⟩ := exists_factorisation ⟨_, monicOf_normalise hp⟩
  refine ⟨l, hl, by rw [e]; exact eq_lead_mul hp, fun c m hm h => ?_⟩
  have mono : ∀ m : List (Poly F), (∀ q, q ∈ m → Irred q ∧ Monic q) → Monic (lprod m fun q => q) := by
    intro m hm
    exact ⟨_, monicOf_lprod m _ deg fun q hq => by obtain ⟨n, hn⟩ := (hm q hq).2; rw [hn.deg_eq]; exact hn⟩
  obtain ⟨k, hk⟩ := mono m hm
  have hc : c ≠ 0 := by rintro rfl; exact hp (h.trans (Semiring.zero_mul _))
  have hlead : lead p = c := by
    have h1 : p.coeff k = c := by rw [h, coeff_C_mul, hk.1, Semiring.mul_one]
    have h2 : DegLt p (k + 1) := h ▸ hk.2.C_mul c
    rw [lead, deg_eq (h1 ▸ hc) h2, h1]
  refine ⟨hlead.symm, factorisation_unique hm hl (Eq.trans ?_ e.symm)⟩
  rw [hlead, h, ← Semiring.mul_assoc, ← C_mul, inv_mul hc, ← one_def, Semiring.one_mul]

/-- Every polynomial that is not constant has a monic irreducible divisor. -/
theorem exists_irred_dvd {p : Poly F} (hp : ¬ DegLt p 1) : ∃ q, Irred q ∧ Monic q ∧ q ∣ p := by
  have hp0 : p ≠ 0 := by rintro rfl; exact hp fun i _ => coeff_zero i
  obtain ⟨l, hl, e⟩ := exists_factorisation ⟨_, monicOf_normalise hp0⟩
  cases l with
  | nil =>
    refine absurd ?_ hp
    rw [eq_lead_mul hp0, ← e, lprod_nil, Semiring.mul_one]
    exact degLt_C _
  | cons q l =>
    refine ⟨q, (hl q (.head _)).1, (hl q (.head _)).2, ?_⟩
    rw [eq_lead_mul hp0, ← e, CommSemiring.mul_comm]
    exact dvd_mul_of_dvd (dvd_mul_right _ _) _

/-- Polynomials of degree 1 are irreducible. -/
theorem irred_X_sub_C (a : F) : Irred (X - C a) := by
  have hm := monicOf_X_sub_C a
  have h0 := hm.ne_zero DivRing.one_ne_zero
  refine ⟨fun h => ?_, fun p q e => ?_⟩
  · have := (degLt_iff.1 h).resolve_left h0
    rw [hm.deg_eq] at this
    omega
  · have hp : p ≠ 0 := by rintro rfl; exact h0 (e.trans (Semiring.zero_mul q))
    have hq : q ≠ 0 := by rintro rfl; exact h0 (e.trans (Semiring.mul_zero p))
    have := deg_mul hp hq
    rw [← e, hm.deg_eq] at this
    by_cases h : deg p = 0
    · exact .inl (degLt_iff.2 (.inr (by omega)))
    · exact .inr (degLt_iff.2 (.inr (by omega)))

/-! ## Roots -/

/-- **A nonzero polynomial of degree at most `n` has at most `n` roots.** -/
theorem roots_length_le {p : Poly F} {n : Nat} (hp : p ≠ 0) (hd : DegLt p (n + 1)) {l : List F} (hl : l.Nodup)
    (hr : ∀ a, a ∈ l → eval a p = 0) : l.length ≤ n := by
  induction l generalizing p n with
  | nil => exact Nat.zero_le n
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨q, rfl⟩ := root_iff_dvd.1 (hr a (.head _))
    have hm := monicOf_X_sub_C a
    have h0 := hm.ne_zero DivRing.one_ne_zero
    have hq : q ≠ 0 := by rintro rfl; exact hp (Semiring.mul_zero _)
    have h1 := deg_mul h0 hq
    have h2 := (degLt_iff.1 hd).resolve_left hp
    rw [hm.deg_eq] at h1
    have := ih (n := n - 1) hq (degLt_iff.2 (.inr (by omega))) hl.2 fun b hb => by
      have h := hr b (.tail _ hb)
      rw [Hom.map_mul, Hom.map_sub, eval_X, eval_C] at h
      refine (mul_eq_zero_or h).resolve_left fun e => hl.1 ?_
      rw [← eq_of_sub_eq_zero e]; exact hb
    rw [List.length_cons]; omega

end Field

end Poly

end FiniteFieldsCyclotomy
