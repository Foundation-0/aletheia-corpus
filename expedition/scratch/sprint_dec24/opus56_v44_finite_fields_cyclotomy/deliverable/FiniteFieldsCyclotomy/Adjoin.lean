import FiniteFieldsCyclotomy.Euclid
import FiniteFieldsCyclotomy.Finite

/-!
# The ring `F[x] / (P)`

It is a field when `P` is irreducible, and it has `|F|^n` elements when `F` is finite and `P` is
monic of degree `n`. The last part is the separability criterion.
-/

namespace FiniteFieldsCyclotomy

open Lean.Grind Poly

universe u v

section Ring

variable {F : Type u} [CommRing F]

/-- Congruence modulo `P`. -/
@[instance_reducible] def adjSetoid (P : Poly F) : Setoid (Poly F) where
  r a b := P ∣ a - b
  iseqv := by
    refine ⟨fun a => ?_, fun {a b} h => ?_, fun {a b c} h h' => ?_⟩
    · have : a - a = 0 := by grind
      rw [this]; exact Poly.dvd_zero P
    · obtain ⟨c, hc⟩ := h; exact ⟨-c, by grind⟩
    · have : a - c = (a - b) + (b - c) := by grind
      rw [this]; exact Poly.dvd_add h h'

/-- The ring `F[x] / (P)`. -/
def Adj (P : Poly F) : Type u := Quotient (adjSetoid P)

namespace Adj

variable {P : Poly F}

/-- The class of a polynomial. -/
def cls (P : Poly F) (a : Poly F) : Adj P := Quotient.mk (adjSetoid P) a

theorem cls_eq {a b : Poly F} : cls P a = cls P b ↔ P ∣ a - b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem ind {M : Adj P → Prop} (h : ∀ a, M (cls P a)) (x : Adj P) : M x := Quotient.ind h x

instance : Add (Adj P) := ⟨Quotient.lift₂ (fun a b => cls P (a + b)) fun a b a' b' h h' => by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := h'
  exact cls_eq.2 ⟨x + y, by grind⟩⟩

instance : Mul (Adj P) := ⟨Quotient.lift₂ (fun a b => cls P (a * b)) fun a b a' b' h h' => by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := h'
  exact cls_eq.2 ⟨x * b + a' * y, by grind⟩⟩

instance : Neg (Adj P) := ⟨Quotient.lift (fun a => cls P (-a)) fun a a' h => by
  obtain ⟨x, hx⟩ := h
  exact cls_eq.2 ⟨-x, by grind⟩⟩

theorem cls_add (a b : Poly F) : cls P (a + b) = cls P a + cls P b := rfl
theorem cls_mul (a b : Poly F) : cls P (a * b) = cls P a * cls P b := rfl
theorem cls_neg (a : Poly F) : cls P (-a) = -cls P a := rfl

instance : NatCast (Adj P) := ⟨fun n => cls P (n : Poly F)⟩
instance : IntCast (Adj P) := ⟨fun n => cls P (n : Poly F)⟩
instance (n : Nat) : OfNat (Adj P) n := ⟨cls P (OfNat.ofNat n)⟩

/-- Powers in `F[x] / (P)`. -/
def npow (a : Adj P) : Nat → Adj P
  | 0 => 1
  | n + 1 => npow a n * a

instance : HPow (Adj P) Nat (Adj P) := ⟨npow⟩

theorem adj_mul_comm (a b : Adj P) : a * b = b * a := by
  induction a using ind with | _ a
  induction b using ind with | _ b
  rw [← cls_mul, ← cls_mul, CommSemiring.mul_comm]

theorem adj_mul_one (a : Adj P) : a * 1 = a := by
  induction a using ind with | _ a
  exact congrArg (cls P) (Semiring.mul_one a)

theorem adj_zero_mul (a : Adj P) : 0 * a = 0 := by
  induction a using ind with | _ a
  exact congrArg (cls P) (Semiring.zero_mul a)

theorem adj_right_distrib (a b c : Adj P) : (a + b) * c = a * c + b * c := by
  induction a using ind with | _ a
  induction b using ind with | _ b
  induction c using ind with | _ c
  exact congrArg (cls P) (Semiring.right_distrib a b c)

instance : CommRing (Adj P) where
  nsmul := ⟨fun n p => (n : Adj P) * p⟩
  zsmul := ⟨fun n p => (n : Adj P) * p⟩
  add_zero a := by
    induction a using ind with | _ a
    exact congrArg (cls P) (Semiring.add_zero a)
  add_comm a b := by
    induction a using ind with | _ a
    induction b using ind with | _ b
    exact congrArg (cls P) (Semiring.add_comm a b)
  add_assoc a b c := by
    induction a using ind with | _ a
    induction b using ind with | _ b
    induction c using ind with | _ c
    exact congrArg (cls P) (Semiring.add_assoc a b c)
  mul_assoc a b c := by
    induction a using ind with | _ a
    induction b using ind with | _ b
    induction c using ind with | _ c
    exact congrArg (cls P) (Semiring.mul_assoc a b c)
  mul_comm := adj_mul_comm
  mul_one := adj_mul_one
  one_mul a := by rw [adj_mul_comm, adj_mul_one]
  left_distrib a b c := by rw [adj_mul_comm, adj_right_distrib, adj_mul_comm b, adj_mul_comm c]
  right_distrib := adj_right_distrib
  zero_mul := adj_zero_mul
  mul_zero a := by rw [adj_mul_comm, adj_zero_mul]
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := congrArg (cls P) (Semiring.ofNat_succ n)
  ofNat_eq_natCast n := congrArg (cls P) (Semiring.ofNat_eq_natCast n)
  neg_add_cancel a := by
    induction a using ind with | _ a
    exact congrArg (cls P) (Ring.neg_add_cancel a)
  sub a b := a + -b
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i a := by
    induction a using ind with | _ a
    refine congrArg (cls P) ?_
    show ((-i : Int) : Poly F) * a = -((i : Poly F) * a)
    rw [Ring.intCast_neg]; grind
  zsmul_natCast_eq_nsmul n a := by
    induction a using ind with | _ a
    refine congrArg (cls P) ?_
    show ((n : Int) : Poly F) * a = (n : Poly F) * a
    rw [Ring.intCast_natCast]
  intCast_ofNat n := congrArg (cls P) (Ring.intCast_ofNat n)
  intCast_neg i := congrArg (cls P) (Ring.intCast_neg i)

/-- Taking classes is a homomorphism. -/
def proj (P : Poly F) : Hom (Poly F) (Adj P) := ⟨cls P, cls_add, cls_mul, rfl⟩

theorem proj_surj (x : Adj P) : ∃ a, proj P a = x := by
  induction x using ind with | _ a
  exact ⟨a, rfl⟩

theorem proj_eq {a b : Poly F} : proj P a = proj P b ↔ P ∣ a - b := cls_eq

theorem proj_eq_zero {a : Poly F} : proj P a = 0 ↔ P ∣ a := by
  have : a - 0 = a := by grind
  rw [← (proj P).map_zero, proj_eq, this]

/-- The constants inside `F[x] / (P)`. -/
def embed (P : Poly F) : Hom F (Adj P) := (proj P).comp (constHom F)

/-- The class of `x`. It is a root of `P`. -/
def root (P : Poly F) : Adj P := proj P X

theorem eval₂_root (a : Poly F) : eval₂ (embed P) (root P) a = proj P a :=
  hom_ext (fun c => eval₂_C _ _ c) (eval₂_X _ _) a

theorem root_is_root : eval₂ (embed P) (root P) P = 0 := by
  rw [eval₂_root, proj_eq_zero]; exact Poly.dvd_refl P

/-- A homomorphism out of `F[x] / (P)`: send the class of `x` to a root of `P`. -/
noncomputable def lift {S : Type v} [CommRing S] (φ : Hom F S) (x : S) (h : eval₂ φ x P = 0) : Hom (Adj P) S where
  toFun := Quotient.lift (eval₂ φ x) fun a b hab => by
    obtain ⟨c, hc⟩ := hab
    apply eq_of_sub_eq_zero
    rw [← Hom.map_sub, hc, Hom.map_mul, h, Semiring.zero_mul]
  map_add a b := by
    induction a using ind with | _ a
    induction b using ind with | _ b
    exact (eval₂ φ x).map_add a b
  map_mul a b := by
    induction a using ind with | _ a
    induction b using ind with | _ b
    exact (eval₂ φ x).map_mul a b
  map_one := (eval₂ φ x).map_one

theorem lift_proj {S : Type v} [CommRing S] (φ : Hom F S) (x : S) (h : eval₂ φ x P = 0) (a : Poly F) :
    lift φ x h (proj P a) = eval₂ φ x a := rfl

end Adj

end Ring

section Field

variable {F : Type u} [Fld F]

/-- The statement that `P` is irreducible, in the form used to find the field structure. -/
class IsIrred (P : Poly F) : Prop where
  out : Irred P

namespace Adj

variable {P : Poly F}

theorem exists_inv [h : IsIrred P] (a : Adj P) (ha : a ≠ 0) : ∃ b, a * b = 1 := by
  induction a using ind with | _ a
  have hn : ¬ P ∣ a := fun h => ha (proj_eq_zero.2 h)
  obtain ⟨u, v, e⟩ := h.out.coprime hn
  refine ⟨proj P v, ?_⟩
  have : proj P (u * P + v * a) = 1 := by rw [e, Hom.map_one]
  rw [Hom.map_add, Hom.map_mul, proj_eq_zero.2 (Poly.dvd_refl P), Hom.map_mul] at this
  rw [← this]
  show proj P a * proj P v = _
  grind

open Classical in
/-- **`F[x] / (P)` is a field when `P` is irreducible.** -/
noncomputable instance [h : IsIrred P] : Fld (Adj P) where
  inv a := if h : ∃ b, a * b = 1 then h.choose else 0
  one_ne_zero e := by
    have h1 : proj P 1 = 0 := e
    exact h.out.1 (degLt_iff.2 (.inr (Nat.lt_succ_of_le (by
      have := deg_le_of_dvd poly_one_ne_zero (proj_eq_zero.1 h1)
      rwa [monicOf_one.deg_eq] at this))))
  mul_inv a ha := by
    have h1 := exists_inv a ha
    simp only [h1, ↓reduceDIte]
    exact h1.choose_spec

/-- The constants are embedded injectively. -/
theorem embed_injective [IsIrred P] {a b : F} (h : embed P a = embed P b) : a = b :=
  (embed P).injective DivRing.one_ne_zero h

end Adj

/-- **Kronecker.** Every polynomial that is not constant has a root in some larger field. -/
theorem exists_root_extension {f : Poly F} (hf : ¬ DegLt f 1) :
    ∃ (K : Type u) (_ : Fld K) (φ : Hom F K) (a : K), eval₂ φ a f = 0 := by
  obtain ⟨Q, hQ, _, hd⟩ := exists_irred_dvd hf
  haveI : IsIrred Q := ⟨hQ⟩
  exact ⟨Adj Q, inferInstance, Adj.embed Q, Adj.root Q, by rw [Adj.eval₂_root, Adj.proj_eq_zero]; exact hd⟩

end Field

/-! ## The number of elements -/

section Size

variable {F : Type u} [CommRing F] [Fintype F]

/-- All polynomials of degree less than `n`. -/
def polysLt (F : Type u) [CommRing F] [Fintype F] : Nat → List (Poly F)
  | 0 => [0]
  | n + 1 => (Fintype.elems (α := F)).flatMap fun a => (polysLt F n).map fun p => C a + X * p

omit [Fintype F] in
theorem C_add_X_mul_inj {a b : F} {p q : Poly F} (h : C a + X * p = C b + X * q) : a = b ∧ p = q := by
  constructor
  · have := congrArg (fun r : Poly F => r.coeff 0) h
    simpa [coeff_add, coeff_X_mul_zero, coeff_C, Semiring.add_zero] using this
  · ext n
    have := congrArg (fun r : Poly F => r.coeff (n + 1)) h
    simp only [coeff_add, coeff_X_mul_succ, coeff_C, Nat.succ_ne_zero, ↓reduceIte] at this
    grind

theorem mem_polysLt {n : Nat} {p : Poly F} : p ∈ polysLt F n ↔ DegLt p n := by
  induction n generalizing p with
  | zero => rw [polysLt, List.mem_singleton, degLt_zero]
  | succ n ih =>
    rw [polysLt, List.mem_flatMap]
    constructor
    · rintro ⟨a, _, h⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
      have hq := ih.1 hq
      intro i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [coeff_add, coeff_X_mul_succ, coeff_C, hq j (by omega)]
      simp [Semiring.add_zero]
    · intro h
      exact ⟨p.coeff 0, Fintype.complete _, List.mem_map.2 ⟨p.shift, ih.2 h.shift, (eq_C_add_X_mul p).symm⟩⟩

theorem nodup_polysLt (n : Nat) : (polysLt F n).Nodup := by
  induction n with
  | zero => simp [polysLt]
  | succ n ih =>
    refine List.pairwise_flatMap.2 ⟨fun a _ => ?_, ?_⟩
    · exact nodup_map_of_inj ih fun p q _ _ h => (C_add_X_mul_inj h).2
    · refine (Fintype.nodup (α := F)).imp fun {a b} hab x hx y hy e => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
      exact hab (C_add_X_mul_inj e).1

theorem length_polysLt (n : Nat) : (polysLt F n).length = size F ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [polysLt]
    have : ∀ l : List F, (l.flatMap fun a => (polysLt F n).map fun p => C a + X * p).length =
        l.length * size F ^ n := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih' =>
        rw [List.flatMap_cons, List.length_append, ih', List.length_map, ih, List.length_cons, Nat.succ_mul,
          Nat.add_comm]
    rw [this, Nat.pow_succ, Nat.mul_comm]; rfl

theorem adj_nodup {P : Poly F} {n : Nat} (hP : MonicOf P n) : ((polysLt F n).map (Adj.cls P)).Nodup := by
  refine nodup_map_of_inj (nodup_polysLt n) fun p q hp hq h => ?_
  obtain ⟨c, hc⟩ := Adj.cls_eq.1 h
  have h1 : DegLt (c * P) n := by
    rw [CommSemiring.mul_comm, ← hc]; exact (mem_polysLt.1 hp).sub (mem_polysLt.1 hq)
  have := eq_zero_of_mul_monic hP h1
  subst this
  exact eq_of_sub_eq_zero (hc.trans (Semiring.mul_zero P))

theorem adj_complete {P : Poly F} {n : Nat} (hP : MonicOf P n) (x : Adj P) :
    x ∈ (polysLt F n).map (Adj.cls P) := by
  induction x using Adj.ind with | _ a
  obtain ⟨q, r, h, hr⟩ := divMonic_exists hP a
  exact List.mem_map.2 ⟨r, mem_polysLt.2 hr, Adj.cls_eq.2 ⟨-q, by grind⟩⟩

/-- `F[x] / (P)` is finite when `F` is finite and `P` is monic. -/
@[instance_reducible] def adjFintype {P : Poly F} {n : Nat} (hP : MonicOf P n) : Fintype (Adj P) :=
  ⟨(polysLt F n).map (Adj.cls P), adj_nodup hP, adj_complete hP⟩

/-- **`F[x] / (P)` has `|F|^n` elements** when `P` is monic of degree `n`. -/
theorem size_adj {P : Poly F} {n : Nat} (hP : MonicOf P n) :
    @size (Adj P) (adjFintype hP) = size F ^ n := by
  show ((polysLt F n).map (Adj.cls P)).length = _
  rw [List.length_map, length_polysLt]

end Size

/-! ## Separability -/

section Separable

/-- `x - a` divides `f` twice exactly when `a` is a root of `f` and of its derivative. -/
theorem double_root_iff {R : Type u} [CommRing R] {f : Poly R} {a : R} :
    (X - C a) * (X - C a) ∣ f ↔ eval a f = 0 ∧ eval a (deriv f) = 0 := by
  have hd : deriv (X - C a) = (1 : Poly R) := by rw [deriv_sub, deriv_X, deriv_C]; grind
  have he : eval a (X - C a) = 0 := by rw [Hom.map_sub, eval_X, eval_C]; grind
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨by rw [Hom.map_mul, Hom.map_mul, he]; grind, ?_⟩
    rw [deriv_mul, deriv_mul, hd, Hom.map_add, Hom.map_mul, Hom.map_mul, Hom.map_mul, Hom.map_add,
      Hom.map_mul, Hom.map_mul, he]
    grind
  · rintro ⟨h1, h2⟩
    obtain ⟨g, rfl⟩ := root_iff_dvd.1 h1
    rw [deriv_mul, hd, Hom.map_add, Hom.map_mul, Hom.map_mul, he, Hom.map_one] at h2
    have h3 : eval a g = 0 := by rw [← h2]; grind
    obtain ⟨k, rfl⟩ := root_iff_dvd.1 h3
    exact ⟨k, by grind⟩

variable {F : Type u} [Fld F]

/-- **The separability criterion.** `gcd(f, f') = 1` holds exactly when `f` has no repeated root in
any field that contains `F`. -/
theorem separable_iff (f : Poly F) :
    Poly.gcd f (deriv f) = 1 ↔
      ∀ (K : Type u) [Fld K] (φ : Hom F K) (a : K), ¬ (X - C a) * (X - C a) ∣ map φ f := by
  constructor
  · intro h K _ φ a hd
    obtain ⟨u, v, e⟩ := gcd_eq_one_iff.1 h
    obtain ⟨h1, h2⟩ := double_root_iff.1 hd
    rw [← map_deriv] at h2
    have h3 : eval a (map φ (u * f + v * deriv f)) = 0 := by
      rw [Hom.map_add, Hom.map_mul, Hom.map_mul, Hom.map_add, Hom.map_mul, Hom.map_mul, h1, h2]; grind
    rw [e, Hom.map_one, Hom.map_one] at h3
    exact DivRing.one_ne_zero h3
  · intro h
    have hg := gcd_isGcd f (deriv f)
    generalize Poly.gcd f (deriv f) = d at hg
    by_cases hd : DegLt d 1
    · rcases hg.normal with h0 | h0
      · subst h0
        obtain ⟨c, hc⟩ := hg.dvd_left
        rw [Semiring.zero_mul] at hc
        subst hc
        refine absurd ?_ (h F (Hom.id F) 0)
        rw [Hom.map_zero]; exact Poly.dvd_zero _
      · have hd0 : d ≠ 0 := by obtain ⟨m, hm⟩ := h0; exact hm.ne_zero DivRing.one_ne_zero
        have := (degLt_iff.1 hd).resolve_left hd0
        exact monic_deg_zero h0 (by omega)
    · exfalso
      obtain ⟨Q, hQ, _, hQd⟩ := exists_irred_dvd hd
      haveI : IsIrred Q := ⟨hQ⟩
      have key : ∀ g, d ∣ g → eval (Adj.root Q) (map (Adj.embed Q) g) = 0 := fun g hdg => by
        rw [eval_map, Adj.eval₂_root, Adj.proj_eq_zero]; exact Poly.dvd_trans hQd hdg
      refine h (Adj Q) (Adj.embed Q) (Adj.root Q) (double_root_iff.2 ⟨key f hg.dvd_left, ?_⟩)
      rw [← map_deriv]; exact key _ hg.dvd_right

/-- A polynomial with `gcd(f, f') = 1` is not divisible by the square of a nonconstant polynomial. -/
theorem squarefree_of_coprime {R : Type u} [CommRing R] {f u v : Poly R} (h : u * f + v * deriv f = 1)
    {q : Poly R} (hq : q * q ∣ f) : ∃ c, q * c = 1 := by
  obtain ⟨c, rfl⟩ := hq
  refine ⟨u * (q * c) + v * (deriv q * c + deriv q * c + q * deriv c), ?_⟩
  rw [← h, deriv_mul, deriv_mul]; grind

/-- If `f = a b c` and `gcd(f, f') = 1` then `a` and `b` are coprime. -/
theorem coprime_factors {R : Type u} [CommRing R] {u v a b c : Poly R}
    (h : u * (a * b * c) + v * deriv (a * b * c) = 1) : ∃ s t, s * a + t * b = 1 := by
  refine ⟨u * b * c + v * deriv b * c + v * b * deriv c, v * deriv a * c, ?_⟩
  rw [← h, deriv_mul, deriv_mul]; grind

end Separable

end FiniteFieldsCyclotomy
