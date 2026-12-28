import FiniteFieldsCyclotomy.Frobenius

/-!
# Counting irreducible polynomials; existence and uniqueness of finite fields

Let `F` be a field with `q` elements. The product of all monic irreducible polynomials over `F` whose
degree divides `n` is `x^(q^n) - x`. Comparing degrees counts the irreducible polynomials of each
degree. There is at least one of every degree, which gives a field with `p^n` elements.
-/

namespace FiniteFieldsCyclotomy

open Lean.Grind Poly

universe u v

/-! ## The factorisation of `x^(q^n) - x` -/

section Product

variable {F : Type u} [Fld F] [Fintype F]

/-- **An irreducible polynomial of degree `d` divides `x^(q^n) - x` exactly when `d ∣ n`.** -/
theorem irred_dvd_iff {P : Poly F} {d : Nat} (hP : Irred P) (hd : MonicOf P d) (n : Nat) :
    P ∣ X ^ size F ^ n - X ↔ d ∣ n := by
  haveI : IsIrred P := ⟨hP⟩
  letI : Fintype (Adj P) := adjFintype hd
  have hs : size (Adj P) = size F ^ d := size_adj hd
  have hq := size_ge_two F
  have hroot : P ∣ X ^ size F ^ n - X ↔ Adj.root P ^ size F ^ n = Adj.root P := by
    rw [← Adj.proj_eq, Hom.map_pow]; rfl
  have hd0 : 0 < d := hd.deg_eq ▸ hP.deg_pos
  have hall : ∀ x : Adj P, x ^ size F ^ d = x := fun x => by rw [← hs, pow_size]
  rw [hroot]
  constructor
  · intro h
    obtain ⟨p, s, hp, _, e, h0⟩ := size_eq_prime_pow F
    have h0' : ((p : Nat) : Adj P) = 0 := by rw [← (Adj.embed P).map_natCast, h0, Hom.map_zero]
    -- the map `x ↦ x^(q^n)` fixes the constants and the root, so it fixes everything
    have hfix : ∀ x : Adj P, x ^ size F ^ n = x := by
      intro x
      obtain ⟨a, rfl⟩ := Adj.proj_surj x
      have e1 : size F ^ n = p ^ (s * n) := by rw [e, Nat.pow_mul]
      rw [e1] at h ⊢
      refine hom_ext (φ := (frob hp h0' (s * n)).comp (Adj.proj P)) (ψ := Adj.proj P) (fun c => ?_) h a
      show Adj.proj P (C c) ^ p ^ (s * n) = Adj.proj P (C c)
      rw [← Hom.map_pow, ← e1]
      have h2 : (C c : Poly F) ^ size F ^ n = C (c ^ size F ^ n) := ((constHom F).map_pow c _).symm
      obtain ⟨w, hw⟩ := pow_pow_sub_dvd c (size F) n
      rw [pow_size] at hw
      rw [h2, eq_of_sub_eq_zero (a := c ^ size F ^ n) (b := c) (by rw [hw]; grind)]
    apply Nat.dvd_of_mod_eq_zero
    apply Classical.byContradiction
    intro hr
    have h1 : ∀ x : Adj P, x ^ size F ^ (n % d) = x := fun x => by
      obtain ⟨w, hw⟩ := pow_pow_sub_dvd x (size F ^ d) (n / d)
      rw [hall, ← Nat.pow_mul] at hw
      have h2 := hfix x
      rw [← Nat.div_add_mod n d, Nat.pow_add, pow_mul_eq,
        eq_of_sub_eq_zero (a := x ^ size F ^ (d * (n / d))) (b := x) (by rw [hw]; grind)] at h2
      exact h2
    have h3 := card_pow_eq_le (F := Adj P) (two_le_pow hq (Nat.pos_of_ne_zero hr))
    rw [card_congr (t := fun _ => True) fun x => ⟨fun _ => trivial, fun _ => h1 x⟩, card_univ, hs] at h3
    have h4 : size F ^ (n % d) < size F ^ d := Nat.pow_lt_pow_right hq (Nat.mod_lt n hd0)
    omega
  · rintro ⟨j, rfl⟩
    obtain ⟨w, hw⟩ := pow_pow_sub_dvd (Adj.root P) (size F ^ d) j
    rw [hall, ← Nat.pow_mul] at hw
    apply eq_of_sub_eq_zero
    rw [hw]; grind

omit [Fintype F] in
theorem nodup_of_squarefree {l : List (Poly F)} (h : ∀ q, q ∈ l → ¬ q * q ∣ lprod l fun q => q) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    refine List.nodup_cons.2 ⟨fun ha => ?_, ih fun q hq hd => ?_⟩
    · obtain ⟨c, hc⟩ := lprod_mem ha fun q => q
      exact h a (.head _) ⟨c, by rw [lprod_cons, hc]; grind⟩
    · refine h q (.tail _ hq) ?_
      rw [lprod_cons]; exact Poly.dvd_trans hd (dvd_mul_left _ a)

/-- `x^(q^n) - x` has derivative `-1`. -/
theorem deriv_X_pow_sub_X {n : Nat} (hn : 0 < n) : deriv (X ^ size F ^ n - X : Poly F) = -1 := by
  obtain ⟨p, s, hp, hs, e, h0⟩ := size_eq_prime_pow F
  have h1 : ((size F ^ n : Nat) : Poly F) = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, s * n = k + 1 := ⟨s * n - 1, by have := Nat.mul_pos hs hn; omega⟩
    rw [e, ← Nat.pow_mul, hk, Nat.pow_succ, Semiring.natCast_mul, natCast_def p, h0]
    exact Semiring.mul_zero _
  rw [deriv_sub, deriv_X_pow, deriv_X, h1]; grind

/-- **`x^(q^n) - x` is the product of the monic irreducible polynomials of degree dividing `n`.** The
list `L` contains each of them once. -/
theorem prod_irreducible_list {n : Nat} (hn : 0 < n) {L : List (Poly F)} (hL : L.Nodup)
    (hm : ∀ P, P ∈ L ↔ Irred P ∧ ∃ d, MonicOf P d ∧ d ∣ n) :
    lprod L (fun P => P) = X ^ size F ^ n - X := by
  have hf := monicOf_X_pow_sub_X (R := F) (two_le_pow (size_ge_two F) hn)
  obtain ⟨l, hl, e⟩ := exists_factorisation ⟨_, hf⟩
  have hnd : l.Nodup := nodup_of_squarefree fun q hq hd => by
    rw [e] at hd
    obtain ⟨c, hc⟩ := squarefree_of_coprime (u := 0) (v := -1) (by rw [deriv_X_pow_sub_X hn]; grind) hd
    have h1 := deg_le_of_dvd poly_one_ne_zero (p := q) ⟨c, hc.symm⟩
    have h2 := (hl q hq).1.deg_pos
    rw [monicOf_one.deg_eq] at h1
    omega
  rw [← e]
  refine lprod_perm ((List.perm_ext_iff_of_nodup hL hnd).2 fun P => ?_) _
  rw [hm]
  constructor
  · rintro ⟨h1, d, h2, h3⟩
    have h4 := (irred_dvd_iff h1 h2 n).2 h3
    rw [← e] at h4
    obtain ⟨Q, hQ, h5⟩ := h1.dvd_lprod h4
    rw [h1.eq_of_dvd (hl Q hQ).1 ⟨d, h2⟩ (hl Q hQ).2 h5]; exact hQ
  · intro h
    obtain ⟨h1, d, h2⟩ := hl P h
    obtain ⟨c, hc⟩ := lprod_mem h fun q => q
    exact ⟨h1, d, h2, (irred_dvd_iff h1 h2 n).1 (e ▸ ⟨c, hc⟩)⟩

open Classical in
/-- The monic irreducible polynomials of degree `d` over a finite field. -/
noncomputable def irrList (F : Type u) [Fld F] [Fintype F] (d : Nat) : List (Poly F) :=
  (polysLt F (d + 1)).filter fun P => decide (Irred P ∧ MonicOf P d)

theorem mem_irrList {d : Nat} {P : Poly F} : P ∈ irrList F d ↔ Irred P ∧ MonicOf P d := by
  classical
  rw [irrList, List.mem_filter, decide_eq_true_iff, mem_polysLt]; exact ⟨And.right, fun h => ⟨h.2.2, h⟩⟩

theorem nodup_irrList (d : Nat) : (irrList F d).Nodup := (nodup_polysLt _).filter _

/-- The number of monic irreducible polynomials of degree `d`. -/
noncomputable def irrCount (F : Type u) [Fld F] [Fintype F] (d : Nat) : Nat := (irrList F d).length

theorem lprod_flatMap {ι : Type v} {κ : Type u} {R : Type u} [CommRing R] (l : List ι) (g : ι → List κ)
    (f : κ → R) : lprod (l.flatMap g) f = lprod l fun i => lprod (g i) f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, lprod_append, ih, lprod_cons]

/-- The same product, grouped by degree. -/
theorem prod_irreducibles {n : Nat} (hn : 0 < n) :
    (lprod (divisors n) fun d => lprod (irrList F d) fun P => P) = X ^ size F ^ n - X := by
  rw [← lprod_flatMap]
  refine prod_irreducible_list hn (List.pairwise_flatMap.2 ⟨fun d _ => nodup_irrList d, ?_⟩) fun P => ?_
  · refine (nodup_divisors n).imp fun {d e} hne P hP Q hQ he => hne ?_
    subst he
    exact (mem_irrList.1 hP).2.deg_unique DivRing.one_ne_zero (mem_irrList.1 hQ).2
  · rw [List.mem_flatMap]
    constructor
    · rintro ⟨d, hd, h⟩
      have h := mem_irrList.1 h
      exact ⟨h.1, d, h.2, (mem_divisors.1 hd).2⟩
    · rintro ⟨h, d, h1, h2⟩
      exact ⟨d, mem_divisors.2 ⟨hn, h2⟩, mem_irrList.2 ⟨h, h1⟩⟩

omit [Fintype F] in
theorem lsum_const (l : List (Poly F)) (c : Nat) : lsum l (fun _ => c) = c * l.length := by
  rw [← lsum_ones, ← lsum_mul]; exact lsum_congr fun _ _ => (Nat.mul_one c).symm

/-- `q^n = Σ_{d ∣ n} d I(d)`, where `I(d)` counts the monic irreducible polynomials of degree `d`. -/
theorem sum_irrCount {n : Nat} (hn : 0 < n) : lsum (divisors n) (fun d => d * irrCount F d) = size F ^ n := by
  have h1 := monicOf_lprod (divisors n) (fun d => lprod (irrList F d) fun P => P)
    (fun d => lsum (irrList F d) fun _ => d) fun d _ => monicOf_lprod _ _ _ fun P hP => (mem_irrList.1 hP).2
  rw [prod_irreducibles hn] at h1
  have h2 := h1.deg_unique DivRing.one_ne_zero (monicOf_X_pow_sub_X (two_le_pow (size_ge_two F) hn))
  rw [← h2]; exact lsum_congr fun d _ => (lsum_const _ d).symm

theorem natCast_lsum {ι : Type v} (l : List ι) (f : ι → Nat) :
    ((lsum l f : Nat) : Int) = lsum l fun x => (f x : Int) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [lsum_cons, lsum_cons, ← ih]; exact Int.natCast_add _ _

/-- **The necklace formula** `n I(n) = Σ_{d ∣ n} μ(n / d) q^d`. -/
theorem irrCount_mobius {n : Nat} (hn : 0 < n) :
    (n : Int) * irrCount F n = lsum (divisors n) fun d => mobius (n / d) * (size F : Int) ^ d := by
  refine mobius_inversion (f := fun d => (d : Int) * irrCount F d) (g := fun m => (size F : Int) ^ m) hn
    fun m hm => ?_
  have h := sum_irrCount (F := F) (Nat.pos_of_dvd_of_pos hm hn)
  have h1 : ((size F ^ m : Nat) : Int) = (size F : Int) ^ m := Int.natCast_pow _ _
  rw [← h1, ← h, natCast_lsum]
  exact lsum_congr fun d _ => Int.natCast_mul _ _

theorem lsum_le_of_subset {l m : List Nat} (hl : l.Nodup) (hm : m.Nodup) (h : ∀ x, x ∈ l → x ∈ m) (f : Nat → Nat) :
    lsum l f ≤ lsum m f := by
  have hp : l.Perm (m.filter fun x => decide (x ∈ l)) :=
    (List.perm_ext_iff_of_nodup hl (hm.filter _)).2 fun x => by
      rw [List.mem_filter, decide_eq_true_iff]; exact ⟨fun hx => ⟨h x hx, hx⟩, And.right⟩
  rw [lsum_split m (fun x => decide (x ∈ l)), ← lsum_perm hp]
  exact Nat.le_add_right _ _

theorem geometric_lt {q : Nat} (hq : 2 ≤ q) (n : Nat) : lsum (List.range n) (fun d => q ^ d) < q ^ n := by
  induction n with
  | zero => rw [Nat.pow_zero]; exact Nat.zero_lt_one
  | succ n ih =>
    have e : lsum (List.range (n + 1)) (fun d => q ^ d) = lsum (List.range n) (fun d => q ^ d) + q ^ n := by
      rw [List.range_succ, lsum_append]; rfl
    have : q ^ n * 2 ≤ q ^ n * q := Nat.mul_le_mul_left _ hq
    rw [e, Nat.pow_succ]; omega

/-- **There is an irreducible polynomial of every degree `n ≥ 1`** over every finite field. -/
theorem irrCount_pos {n : Nat} (hn : 0 < n) : 0 < irrCount F n := by
  have h1 := sum_irrCount (F := F) hn
  rw [lsum_divisors hn] at h1
  have h2 : lsum (properDivisors n) (fun d => d * irrCount F d) ≤ lsum (properDivisors n) fun d => size F ^ d :=
    lsum_mono fun d hd => by
      have hd0 := Nat.pos_of_dvd_of_pos (mem_properDivisors.1 hd).1 hn
      rw [← sum_irrCount (F := F) hd0, lsum_divisors hd0]
      exact Nat.le_add_right _ _
  have h3 := lsum_le_of_subset (nodup_properDivisors n) List.nodup_range
    (fun x hx => List.mem_range.2 (mem_properDivisors.1 hx).2) fun d => size F ^ d
  have h4 := geometric_lt (size_ge_two F) n
  have h5 : n * irrCount F n + lsum (properDivisors n) (fun d => d * irrCount F d) = size F ^ n := h1
  have h6 : 0 < n * irrCount F n := by omega
  exact Nat.pos_of_mul_pos_left h6

theorem exists_irreducible (F : Type u) [Fld F] [Fintype F] {n : Nat} (hn : 0 < n) :
    ∃ P : Poly F, Irred P ∧ MonicOf P n := by
  obtain ⟨P, hP⟩ := List.exists_mem_of_length_pos (irrCount_pos (F := F) hn)
  exact ⟨P, mem_irrList.1 hP⟩

end Product

/-! ## The field with `p` elements -/

/-- The statement that `p` is prime, in the form used to find the field structure on `Fin p`. -/
class IsPrime (p : Nat) : Prop where
  out : Prime p

instance {p : Nat} [h : IsPrime p] : NeZero p := ⟨Nat.pos_iff_ne_zero.1 h.out.pos⟩

theorem fin_exists_inv {p : Nat} [h : IsPrime p] (a : Fin p) (ha : a ≠ 0) : ∃ b : Fin p, a * b = 1 := by
  refine surj_of_inj (f := fun b => a * b) (fun b c e => ?_) 1
  have hp : ¬ p ∣ a.1 := fun hd => ha (Fin.ext (Nat.eq_zero_of_dvd_of_lt hd a.2))
  have key : ∀ {b c : Fin p}, b.1 ≤ c.1 → a.1 * b.1 % p = a.1 * c.1 % p → b = c := by
    intro b c hbc e
    have h1 := Nat.sub_mod_eq_zero_of_mod_eq e.symm
    rw [← Nat.mul_sub] at h1
    have h2 := (h.out.dvd_mul (Nat.dvd_of_mod_eq_zero h1)).resolve_left hp
    have h3 := Nat.eq_zero_of_dvd_of_lt h2 (by omega)
    exact Fin.ext (by omega)
  have e : a.1 * b.1 % p = a.1 * c.1 % p := congrArg Fin.val e
  rcases Nat.le_total b.1 c.1 with h | h
  · exact key h e
  · exact (key h e.symm).symm

open Classical in
/-- **The integers modulo a prime form a field.** -/
noncomputable instance {p : Nat} [h : IsPrime p] : Fld (Fin p) where
  inv a := if h : ∃ b, a * b = 1 then h.choose else 0
  one_ne_zero e := by
    have h1 : 1 % p = 0 := congrArg Fin.val e
    rw [Nat.mod_eq_of_lt h.out.1] at h1
    exact absurd h1 (by decide)
  mul_inv a ha := by
    have h1 := fin_exists_inv a ha
    simp only [h1, ↓reduceDIte]
    exact h1.choose_spec

theorem fin_char (p : Nat) [h : IsPrime p] : ((p : Nat) : Fin p) = 0 :=
  char_of_size (n := 1) h.out (by rw [size_fin, Nat.pow_one])

/-- **Existence.** For every prime `p` and every `n ≥ 1` there is a field with `p^n` elements: the
quotient of the polynomials over the integers modulo `p` by an irreducible polynomial of degree `n`. -/
theorem exists_finite_field {p n : Nat} (hp : Prime p) (hn : 0 < n) :
    ∃ (K : Type) (_ : Fld K) (_ : Fintype K), size K = p ^ n := by
  haveI : IsPrime p := ⟨hp⟩
  obtain ⟨P, hP, hd⟩ := exists_irreducible (Fin p) hn
  haveI : IsIrred P := ⟨hP⟩
  exact ⟨Adj P, inferInstance, adjFintype hd, by rw [size_adj hd, size_fin]⟩

/-! ## Uniqueness -/

theorem Isomorphic.symm {R : Type u} {S : Type v} [Ring R] [Ring S] (h : Isomorphic R S) : Isomorphic S R := by
  obtain ⟨φ, hi, hs⟩ := h
  have hc : ∀ s, φ (hs s).choose = s := fun s => (hs s).choose_spec
  refine ⟨⟨fun s => (hs s).choose, fun a b => hi _ _ ?_, fun a b => hi _ _ ?_, hi _ _ ?_⟩, fun a b h => ?_, fun r =>
    ⟨φ r, hi _ _ (hc _)⟩⟩
  · rw [φ.map_add, hc, hc, hc]
  · rw [φ.map_mul, hc, hc, hc]
  · rw [φ.map_one, hc]
  · rw [← hc a, ← hc b]; exact congrArg φ h

theorem Isomorphic.trans {R : Type u} {S : Type v} {T : Type u} [Ring R] [Ring S] [Ring T] (h : Isomorphic R S)
    (h' : Isomorphic S T) : Isomorphic R T := by
  obtain ⟨φ, hi, hs⟩ := h
  obtain ⟨ψ, hi', hs'⟩ := h'
  refine ⟨ψ.comp φ, fun a b h => hi _ _ (hi' _ _ h), fun t => ?_⟩
  obtain ⟨s, rfl⟩ := hs' t
  obtain ⟨r, rfl⟩ := hs s
  exact ⟨r, rfl⟩

/-- The integers modulo `p` map into every ring of characteristic `p`. -/
def finHom {p : Nat} [IsPrime p] {K : Type u} [CommRing K] (h0 : ((p : Nat) : K) = 0) : Hom (Fin p) K where
  toFun a := (a.1 : K)
  map_add a b := by
    show (((a.1 + b.1) % p : Nat) : K) = _
    rw [natCast_mod h0, Semiring.natCast_add]
  map_mul a b := by
    show (((a.1 * b.1) % p : Nat) : K) = _
    rw [natCast_mod h0, Semiring.natCast_mul]
  map_one := by
    show ((1 % p : Nat) : K) = _
    rw [natCast_mod h0, Semiring.natCast_one]

/-- Every field with `p^n` elements is isomorphic to `F_p[x] / (P)` for every irreducible `P` of
degree `n`. -/
theorem isomorphic_adj {p n : Nat} [hp : IsPrime p] {P : Poly (Fin p)} (hP : Irred P) (hd : MonicOf P n)
    {K : Type u} [Fld K] [Fintype K] (hK : size K = p ^ n) : Isomorphic (Adj P) K := by
  haveI : IsIrred P := ⟨hP⟩
  letI : Fintype (Adj P) := adjFintype hd
  have hn : 0 < n := hd.deg_eq ▸ hP.deg_pos
  have h0 : ((p : Nat) : K) = 0 := char_of_size hp.out hK
  let φ : Hom (Fin p) K := finHom h0
  obtain ⟨G, hG⟩ := (irred_dvd_iff hP hd n).2 (Nat.dvd_refl n)
  rw [size_fin] at hG
  have hN := two_le_pow hp.out.1 hn
  have m1 := monicOf_X_pow_sub_X (R := Fin p) hN
  have hG0 : G ≠ 0 := by
    rintro rfl; exact m1.ne_zero DivRing.one_ne_zero (hG.trans (Semiring.mul_zero P))
  have hdeg := deg_mul hP.ne_zero hG0
  rw [← hG, m1.deg_eq, hd.deg_eq] at hdeg
  -- `P` has a root in `K`, because the cofactor `G` has too few roots
  have hroot : ∃ x : K, eval₂ φ x P = 0 := by
    apply Classical.byContradiction
    intro hne
    have h1 : ∀ x : K, eval x (map φ G) = 0 := by
      intro x
      have h2 : eval₂ φ x (X ^ p ^ n - X) = 0 := by
        rw [Hom.map_sub, Hom.map_pow, eval₂_X, ← hK, pow_size]; grind
      rw [hG, Hom.map_mul] at h2
      rw [eval_map]
      exact (mul_eq_zero_or h2).resolve_left fun h => hne ⟨x, h⟩
    have h3 : map φ G ≠ 0 := by
      intro h
      have h4 := coeff_map φ G (deg G)
      rw [h, coeff_zero] at h4
      exact (deg_spec hG0).1 (φ.injective DivRing.one_ne_zero (h4.symm.trans φ.map_zero.symm))
    have h5 := roots_length_le h3 (n := deg G) (fun i hi => by
      rw [coeff_map, (deg_spec hG0).2 i hi, φ.map_zero]) (Fintype.nodup (α := K)) fun a _ => h1 a
    have h6 : size K ≤ deg G := h5
    omega
  obtain ⟨x, hx⟩ := hroot
  have hi : ∀ a b, Adj.lift φ x hx a = Adj.lift φ x hx b → a = b := fun a b h =>
    (Adj.lift φ x hx).injective DivRing.one_ne_zero h
  refine ⟨Adj.lift φ x hx, hi, fun s => ?_⟩
  have h := subset_of_length_le (l := (Fintype.elems (α := Adj P)).map (Adj.lift φ x hx))
    (nodup_map_of_inj Fintype.nodup fun a b _ _ => hi a b) (fun x _ => Fintype.complete x)
    (by
      rw [List.length_map]
      show size K ≤ size (Adj P)
      rw [hK, size_adj hd, size_fin]; exact Nat.le_refl _) s (Fintype.complete s)
  obtain ⟨a, _, e⟩ := List.mem_map.1 h
  exact ⟨a, e⟩

/-- **Uniqueness.** Two finite fields with the same number of elements are isomorphic. -/
theorem finite_field_unique {K : Type u} {L : Type u} [Fld K] [Fintype K] [Fld L] [Fintype L]
    (h : size K = size L) : Isomorphic K L := by
  obtain ⟨p, n, hp, hn, e, _⟩ := size_eq_prime_pow K
  haveI : IsPrime p := ⟨hp⟩
  obtain ⟨P, hP, hd⟩ := exists_irreducible (Fin p) hn
  exact (isomorphic_adj hP hd e).symm.trans (isomorphic_adj hP hd (h ▸ e))

/-- The number of elements of a finite field is a prime power, and every prime power occurs. -/
theorem finite_field_sizes (N : Nat) :
    (∃ (K : Type) (_ : Fld K) (_ : Fintype K), size K = N) ↔ ∃ p n, Prime p ∧ 0 < n ∧ N = p ^ n := by
  constructor
  · rintro ⟨K, _, _, rfl⟩
    obtain ⟨p, n, hp, hn, e, _⟩ := size_eq_prime_pow K
    exact ⟨p, n, hp, hn, e⟩
  · rintro ⟨p, n, hp, hn, rfl⟩; exact exists_finite_field hp hn

end FiniteFieldsCyclotomy
