import FiniteFieldsCyclotomy.Checker

/-!
# What an accepted certificate means

`Valid c` is the mathematical statement claimed by the certificate `c`. The theorem `check_sound`
says that it holds whenever the checker accepts `c`.
-/

namespace FiniteFieldsCyclotomy

open Lean.Grind Poly

universe u v

/-! ## Statements -/

/-- The polynomial over the field with `p` elements that a list stands for. -/
noncomputable def polyMod (p : Nat) [IsPrime p] (l : List Int) : Poly (Fin p) := toPoly (modHom p) l

/-- The integer polynomial that a list stands for. -/
def polyInt (l : List Int) : Poly Int := toPoly (Hom.id Int) l

/-- The element of `F_p[x] / (P)` that a list stands for. -/
noncomputable def element (p : Nat) [IsPrime p] (P a : List Int) : Adj (polyMod p P) := Adj.proj (polyMod p P) (polyMod p a)

/-- `P` is monic of degree `n` and irreducible over the field with `p` elements. -/
def FieldPoly (p n : Nat) [IsPrime p] (P : List Int) : Prop := MonicOf (polyMod p P) n ∧ Irred (polyMod p P)

/-- The matrix with the given entries. -/
noncomputable def matOf (p : Nat) [IsPrime p] : List Int → Mat (Fin p)
  | [a, b, c, d] => ⟨modHom p a, modHom p b, modHom p c, modHom p d⟩
  | _ => 0

/-- The quaternion with the given integer coordinates. -/
def quatOf : List Int → Quat
  | [a, b, c, d] => ⟨(a : Rat), (b : Rat), (c : Rat), (d : Rat)⟩
  | _ => 0

/-- The statement claimed by a certificate. -/
def Valid (c : CertPkg) : Prop :=
  match c.kind with
  | 1 => match c.nums, c.data with
    | [p, n], [P] => ∃ _ : IsPrime p, FieldPoly p n P
    | _, _ => False
  | 2 => match c.nums, c.data with
    | [p], f :: l => ∃ _ : IsPrime p, (∀ q, q ∈ l → Irred (polyMod p q) ∧ Monic (polyMod p q)) ∧
        polyMod p f = lprod l (polyMod p)
    | _, _ => False
  | 3 => match c.nums, c.data with
    | [p, n, m], [P, g, _] => ∃ _ : IsPrime p, FieldPoly p n P ∧ IsOrder (element p P g) m
    | _, _ => False
  | 4 => match c.nums, c.data with
    | [p, n, d], [P, a, M] => ∃ _ : IsPrime p, FieldPoly p n P ∧ FieldPoly p d M ∧
        (∀ f, eval₂ (Adj.embed (polyMod p P)) (element p P a) f = 0 ↔ polyMod p M ∣ f) ∧
        element p P a ^ p ^ d = element p P a ∧
        ∀ j, 0 < j → j < d → element p P a ^ p ^ j ≠ element p P a
    | _, _ => False
  | 5 => match c.nums, c.data with
    | [n], table => 0 < n ∧ ∀ d, d ∣ n → Phi d = polyInt (entry n table d)
    | _, _ => False
  | 6 => match c.nums, c.data with
    | [n, k], [v] :: _ => (Phi n).coeff k = v ∧ v ≠ -1 ∧ v ≠ 0 ∧ v ≠ 1
    | _, _ => False
  | 7 => match c.nums, c.data with
    | [p, n, m], [] => ∃ _ : IsPrime p, irrCount (Fin p) n = m
    | _, _ => False
  | 8 => match c.nums, c.data with
    | [p, n], [P, Q, r] => ∃ _ : IsPrime p, FieldPoly p n P ∧ FieldPoly p n Q ∧
        ∃ φ : Hom (Adj (polyMod p P)) (Adj (polyMod p Q)), φ (Adj.root (polyMod p P)) = element p Q r ∧
          (∀ a b, φ a = φ b → a = b) ∧ ∀ s, ∃ a, φ a = s
    | _, _ => False
  | 9 => match c.nums, c.data with
    | [p], [A, B, C, D] => ∃ _ : IsPrime p, matOf p A * matOf p B ≠ matOf p B * matOf p A ∧
        matOf p C ≠ 0 ∧ matOf p D ≠ 0 ∧ matOf p C * matOf p D = 0
    | _, _ => False
  | 10 => match c.nums, c.data with
    | [N], [x, y] => quatOf x * quatOf y ≠ quatOf y * quatOf x ∧ Quat.norm (quatOf x) = N ∧
        quatOf x * (quatOf x)⁻¹ = 1
    | _, _ => False
  | 11 => match c.nums, c.data with
    | [p], [f, _, _] => ∃ _ : IsPrime p, Poly.gcd (polyMod p f) (deriv (polyMod p f)) = 1
    | _, _ => False
  | 12 => match c.nums, c.data with
    | [p], [f, _, _] => ∃ _ : IsPrime p, Poly.gcd (polyMod p f) (deriv (polyMod p f)) ≠ 1
    | _, _ => False
  | 13 => match c.nums with
    | [n, a, r] => Prime r ∧ (r : Int) ∣ eval (a : Int) (Phi n) ∧ n ∣ r - 1
    | _ => False
  | 14 => match c.nums with
    | [n, q, v] => eval (q : Int) (Phi n) = v ∧ q + 1 ≤ v
    | _ => False
  | 15 => match c.nums, c.data with
    | [p, n], l => ∃ _ : IsPrime p, (l.map (polyMod p)).Nodup ∧
        (∀ Q, Q ∈ l.map (polyMod p) ↔ Irred Q ∧ ∃ d, MonicOf Q d ∧ d ∣ n) ∧
        lprod l (polyMod p) = X ^ p ^ n - X
    | _, _ => False
  | _ => False

/-! ## Common tests -/

theorem ensure_ok {b : Bool} {c : FaultCode} {k : CheckResult} : ensure b c k = .ok ↔ b = true ∧ k = .ok := by
  cases b <;> simp [ensure]

theorem withPrime_ok {p : Nat} {k : CheckResult} (h : withPrime p k = .ok) : IsPrime p ∧ k = .ok := by
  rw [withPrime, ensure_ok, ensure_ok, primeB_iff] at h
  exact ⟨⟨h.2.1⟩, h.2.2⟩

theorem withDegree_ok {p n : Nat} {k : CheckResult} (h : withDegree p n k = .ok) : 1 ≤ n ∧ k = .ok := by
  rw [withDegree, ensure_ok, ensure_ok, decide_eq_true_iff] at h
  exact ⟨h.1, h.2.2⟩

theorem withMonic_ok {p n : Nat} [IsPrime p] {P : List Int} {k : CheckResult} (h : withMonic p n P k = .ok) :
    MonicOf (polyMod p P) n ∧ k = .ok := by
  rw [withMonic, ensure_ok, ensure_ok, ensure_ok, beq_iff_eq, beq_iff_eq] at h
  exact ⟨monicOf_toPoly _ h.1 h.2.2.1, h.2.2.2⟩

theorem withField_ok {p n : Nat} {P : List Int} {k : CheckResult} (h : withField p n P k = .ok) :
    (∃ _ : IsPrime p, FieldPoly p n P) ∧ k = .ok := by
  rw [withField] at h
  obtain ⟨hp, h⟩ := withPrime_ok h
  obtain ⟨hn, h⟩ := withDegree_ok h
  obtain ⟨hm, h⟩ := withMonic_ok h
  rw [ensure_ok] at h
  exact ⟨⟨hp, hm, irredB_sound hn hm h.1⟩, h.2⟩

theorem withElement_ok {p n : Nat} {g : List Int} {k : CheckResult} (h : withElement p n g k = .ok) : k = .ok := by
  rw [withElement, ensure_ok, ensure_ok] at h
  exact h.2.2

theorem withFactors_ok {p : Nat} [IsPrime p] {l : List (List Int)} {k : CheckResult}
    (h : withFactors p l k = .ok) :
    (∀ q, q ∈ l → Irred (polyMod p q) ∧ MonicOf (polyMod p q) (q.length - 1)) ∧ k = .ok := by
  induction l with
  | nil => exact ⟨fun _ hq => (nomatch hq), h⟩
  | cons P l ih =>
    rw [withFactors, ensure_ok] at h
    obtain ⟨_, h⟩ := h
    obtain ⟨hn, h⟩ := withDegree_ok h
    obtain ⟨hm, h⟩ := withMonic_ok h
    rw [ensure_ok] at h
    obtain ⟨h1, h2⟩ := ih h.2
    refine ⟨fun q hq => (List.mem_cons.1 hq).elim (fun e => ?_) (h1 q), h2⟩
    subst e
    exact ⟨irredB_sound hn hm h.1, hm⟩

/-- An accepted table contains the cyclotomic polynomials. -/
theorem withCyclotomic_ok {n : Nat} {table : List (List Int)} {k : CheckResult}
    (h : withCyclotomic n table k = .ok) :
    0 < n ∧ (∀ d, d ∣ n → Phi d = polyInt (entry n table d)) ∧ k = .ok := by
  rw [withCyclotomic, ensure_ok, ensure_ok, ensure_ok, ensure_ok, ensure_ok, decide_eq_true_iff] at h
  obtain ⟨hn, _, _, _, h, hk⟩ := h
  exact ⟨hn, cycOk_sound (S := fun d => d ∣ n) (fun _ _ hd he => Nat.dvd_trans he hd)
    (fun _ hd => Nat.pos_of_dvd_of_pos hd hn)
    fun d hd => List.all_eq_true.1 h d (mem_divisors.2 ⟨hn, hd⟩), hk⟩

/-! ## Fields -/

section Field

variable {p : Nat} [IsPrime p]

theorem element_eq_iff {P a b : List Int} {n : Nat} (hP : MonicOf (polyMod p P) n) (ha : List Int)
    (h : Adj.proj (polyMod p P) (polyMod p ha) = element p P a) (hl : ha.length ≤ n) (hb : b.length ≤ n) :
    leq p ha b = true ↔ element p P a = element p P b := by
  rw [leq_iff (reads_mod p), ← h]
  constructor
  · intro e; exact congrArg (Adj.proj (polyMod p P)) e
  · intro e
    obtain ⟨c, hc⟩ := Adj.proj_eq.1 e
    have h1 : DegLt (c * polyMod p P) n := by
      rw [CommSemiring.mul_comm, ← hc]; exact (degLt_toPoly _ hl).sub (degLt_toPoly _ hb)
    rw [eq_zero_of_mul_monic hP h1, Semiring.mul_zero] at hc
    exact eq_of_sub_eq_zero hc

theorem powmod_length {P a : List Int} {n : Nat} (hn : 1 ≤ n) (hP : MonicOf (polyMod p P) n) (f e : Nat) :
    (powmod p P n a f e).length ≤ n := by
  have hm : ∀ x y, (mulmod p P n x y).length ≤ n := fun x y => (lmod_spec (reads_mod p) hP _).1
  cases f with
  | zero => exact hn
  | succ f =>
    cases e with
    | zero => exact hn
    | succ e => rw [powmod]; dsimp only; split <;> exact hm _ _

theorem powmod_element {P a : List Int} {n : Nat} (hP : MonicOf (polyMod p P) n) {e : Nat} (he : e < 1024) :
    Adj.proj (polyMod p P) (polyMod p (powmod p P n a 10 e)) = element p P a ^ e :=
  powmod_cls (reads_mod p) hP a 10 e he

/-- Comparing a computed power with an element. -/
theorem pow_eq_iff {P a b : List Int} {n : Nat} (hn : 1 ≤ n) (hP : MonicOf (polyMod p P) n) {e : Nat}
    (he : e < 1024) (hb : b.length ≤ n) :
    leq p (powmod p P n a 10 e) b = true ↔ element p P a ^ e = element p P b := by
  have h := element_eq_iff (a := powmod p P n a 10 e) (b := b) hP _ rfl (powmod_length hn hP 10 e) hb
  rw [h, ← powmod_element hP he]; rfl

theorem element_one (P : List Int) : element p P [1] = 1 := by
  show Adj.proj _ (toPoly _ [1]) = 1
  rw [toPoly_one, Hom.map_one]

end Field

theorem order_sound {p n m : Nat} {P g rs : List Int} (h : checkOrder p n m P g rs = .ok) :
    ∃ _ : IsPrime p, FieldPoly p n P ∧ IsOrder (element p P g) m := by
  rw [checkOrder] at h
  obtain ⟨⟨hp, hP⟩, h⟩ := withField_ok h
  have h := withElement_ok h
  rw [ensure_ok, ensure_ok, ensure_ok, ensure_ok, ensure_ok, ensure_ok, decide_eq_true_iff, decide_eq_true_iff] at h
  obtain ⟨_, hm, hm', _, h1, h2, _⟩ := h
  have hn : 1 ≤ n := hP.1.deg_eq ▸ hP.2.deg_pos
  refine ⟨hp, hP, isOrder_of_primes hm ?_ fun r hr hrm e => ?_⟩
  · rw [← element_one P]; exact (pow_eq_iff (b := [1]) hn hP.1 (by omega) hn).1 h1
  · have h3 := List.all_eq_true.1 h2 r ((mem_primeDivs hm).2 ⟨hrm, hr⟩)
    have h4 : m / r ≤ m := Nat.div_le_self m r
    rw [← element_one P] at e
    rw [(pow_eq_iff (b := [1]) hn hP.1 (by omega) hn).2 e] at h3
    cases h3

/-- **Minimal polynomials.** If `M` is monic of degree `d`, `M(x) = 0`, and `d` is the length of the orbit
of `x` under the Frobenius map, then `M` is irreducible and divides every polynomial with root `x`. -/
theorem minimal_polynomial {F : Type u} [Fld F] [Fintype F] {K : Type v} [Fld K] (φ : Hom F K) {x : K} {M : Poly F}
    {d : Nat} (hM : MonicOf M d) (h0 : eval₂ φ x M = 0) (ho : ∀ j, 0 < j → j < d → x ^ size F ^ j ≠ x) :
    Irred M ∧ ∀ f, eval₂ φ x f = 0 ↔ M ∣ f := by
  have hM0 := hM.ne_zero DivRing.one_ne_zero
  obtain ⟨l, hl, e⟩ := exists_factorisation ⟨d, hM⟩
  have h1 : ∃ Q, Q ∈ l ∧ eval₂ φ x Q = 0 := by
    have : ∀ l : List (Poly F), eval₂ φ x (lprod l fun q => q) = 0 → ∃ Q, Q ∈ l ∧ eval₂ φ x Q = 0 := by
      intro l
      induction l with
      | nil => intro h; rw [lprod_nil, Hom.map_one] at h; exact absurd h DivRing.one_ne_zero
      | cons a l ih =>
        intro h
        rw [lprod_cons, Hom.map_mul] at h
        rcases mul_eq_zero_or h with h | h
        · exact ⟨a, .head _, h⟩
        · obtain ⟨Q, hQ, h⟩ := ih h; exact ⟨Q, .tail _ hQ, h⟩
    exact this l (by rw [e]; exact h0)
  obtain ⟨Q, hQ, hx⟩ := h1
  obtain ⟨hi, j, hj⟩ := hl Q hQ
  have hdvd : Q ∣ M := by obtain ⟨c, hc⟩ := lprod_mem hQ fun q => q; exact ⟨c, e.symm.trans hc⟩
  have h2 := deg_le_of_dvd hM0 hdvd
  rw [hj.deg_eq, hM.deg_eq] at h2
  have hj0 : 0 < j := hj.deg_eq ▸ hi.deg_pos
  have h3 : x ^ size F ^ j = x := by
    obtain ⟨c, hc⟩ := (irred_dvd_iff hi hj j).2 (Nat.dvd_refl j)
    have h4 := congrArg (eval₂ φ x) hc
    rw [Hom.map_sub, Hom.map_pow, eval₂_X, Hom.map_mul, hx, Semiring.zero_mul] at h4
    exact eq_of_sub_eq_zero h4
  have hjd : j = d := by
    apply Classical.byContradiction
    intro hne
    exact ho j hj0 (by omega) h3
  have hQM : Q = M := by
    obtain ⟨c, hc⟩ := hdvd
    have hc0 : c ≠ 0 := by rintro rfl; exact hM0 (hc.trans (Semiring.mul_zero Q))
    have h4 := deg_mul hi.ne_zero hc0
    rw [← hc, hM.deg_eq, hj.deg_eq] at h4
    have h5 := eq_C_of_degLt (p := c) (degLt_iff.2 (.inr (by omega)))
    rw [h5, CommSemiring.mul_comm] at hc
    have h6 := monic_eq_of_smul hj (hc ▸ hM)
    rw [hc, h6, ← one_def, Semiring.one_mul]
  subst hQM
  refine ⟨hi, fun f => ⟨fun hf => Classical.byContradiction fun hn => ?_, fun ⟨c, hc⟩ => by
    rw [hc, Hom.map_mul, h0, Semiring.zero_mul]⟩⟩
  obtain ⟨u, v, h4⟩ := hi.coprime hn
  have h5 := congrArg (eval₂ φ x) h4
  rw [Hom.map_add, Hom.map_mul, Hom.map_mul, h0, hf, Hom.map_one] at h5
  exact DivRing.one_ne_zero (h5.symm.trans (by grind))

theorem minimal_sound {p n d : Nat} {P a M : List Int} (h : checkMinimal p n d P a M = .ok) :
    ∃ _ : IsPrime p, FieldPoly p n P ∧ FieldPoly p d M ∧
      (∀ f, eval₂ (Adj.embed (polyMod p P)) (element p P a) f = 0 ↔ polyMod p M ∣ f) ∧
      element p P a ^ p ^ d = element p P a ∧
      ∀ j, 0 < j → j < d → element p P a ^ p ^ j ≠ element p P a := by
  rw [checkMinimal] at h
  obtain ⟨⟨hp, hP⟩, h⟩ := withField_ok h
  rw [withElement, ensure_ok, ensure_ok, ensure_ok, ensure_ok, decide_eq_true_iff, decide_eq_true_iff,
    Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h
  obtain ⟨hl, _, hd, ⟨_, hpd⟩, h⟩ := h
  obtain ⟨hM, h⟩ := withMonic_ok h
  rw [ensure_ok, ensure_ok, ensure_ok] at h
  obtain ⟨h1, h2, h3, _⟩ := h
  have hn : 1 ≤ n := hP.1.deg_eq ▸ hP.2.deg_pos
  haveI : IsIrred (polyMod p P) := ⟨hP.2⟩
  have h4 : eval₂ (Adj.embed (polyMod p P)) (element p P a) (polyMod p M) = 0 := by
    have h5 := evalmod_cls (reads_mod p) hP.1 a M
    rw [(lzero_iff (reads_mod p) _).1 h1, Hom.map_zero] at h5
    exact h5.symm
  have h6 : ∀ j, 0 < j → j < d → element p P a ^ p ^ j ≠ element p P a := by
    intro j hj hjd e
    have h7 := List.all_eq_true.1 h3 j (List.mem_range'_1.2 (by omega))
    have h8 := Nat.pow_le_pow_right hp.out.pos (Nat.le_of_lt hjd)
    rw [(pow_eq_iff hn hP.1 (by omega) hl).2 e] at h7
    cases h7
  have h9 := minimal_polynomial (Adj.embed (polyMod p P)) hM h4 (by rw [size_fin]; exact h6)
  exact ⟨hp, hP, ⟨hM, h9.1⟩, h9.2, (pow_eq_iff hn hP.1 (by omega) hl).1 h2, h6⟩

theorem count_sound {p n m : Nat} (h : checkCount p n m = .ok) : ∃ _ : IsPrime p, irrCount (Fin p) n = m := by
  rw [checkCount] at h
  obtain ⟨hp, h⟩ := withPrime_ok h
  rw [ensure_ok, ensure_ok, ensure_ok, decide_eq_true_iff, decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨hn, hn', h, _⟩ := h
  refine ⟨hp, ?_⟩
  have h1 := irrCount_mobius (F := Fin p) hn
  rw [lsum_congr (g := fun d => mobiusB 7 (n / d) * ((p ^ d : Nat) : Int)) fun d hd => ?_, ← h] at h1
  · have h2 := Int.eq_of_mul_eq_mul_left (show (n : Int) ≠ 0 by omega) h1
    exact Int.ofNat_inj.1 h2
  · have hd := (mem_divisors.1 hd).2
    have hd0 := Nat.pos_of_dvd_of_pos hd hn
    have h3 := Nat.div_le_self n d
    rw [mobiusB_eq 7 (n / d) (Nat.div_pos (Nat.le_of_dvd hn hd) hd0) (by omega), size_fin, Int.natCast_pow]

theorem isomorphism_sound {p n : Nat} {P Q r : List Int} (h : checkIsomorphism p n P Q r = .ok) :
    ∃ _ : IsPrime p, FieldPoly p n P ∧ FieldPoly p n Q ∧
      ∃ φ : Hom (Adj (polyMod p P)) (Adj (polyMod p Q)), φ (Adj.root (polyMod p P)) = element p Q r ∧
        (∀ a b, φ a = φ b → a = b) ∧ ∀ s, ∃ a, φ a = s := by
  rw [checkIsomorphism] at h
  obtain ⟨⟨hp, hP⟩, h⟩ := withField_ok h
  obtain ⟨⟨_, hQ⟩, h⟩ := withField_ok h
  have h := withElement_ok h
  rw [ensure_ok] at h
  haveI : IsIrred (polyMod p P) := ⟨hP.2⟩
  haveI : IsIrred (polyMod p Q) := ⟨hQ.2⟩
  have h1 := evalmod_cls (reads_mod p) hQ.1 r P
  rw [(lzero_iff (reads_mod p) _).1 h.1, Hom.map_zero] at h1
  let φ : Hom (Adj (polyMod p P)) (Adj (polyMod p Q)) :=
    Adj.lift (Adj.embed (polyMod p Q)) (element p Q r) h1.symm
  have hi : ∀ a b, φ a = φ b → a = b := fun a b e => φ.injective DivRing.one_ne_zero e
  refine ⟨hp, hP, hQ, φ, eval₂_X _ _, hi, fun s => ?_⟩
  letI : Fintype (Adj (polyMod p P)) := adjFintype hP.1
  letI : Fintype (Adj (polyMod p Q)) := adjFintype hQ.1
  have h2 := subset_of_length_le (l := (Fintype.elems (α := Adj (polyMod p P))).map φ)
    (nodup_map_of_inj Fintype.nodup fun a b _ _ => hi a b) (fun x _ => Fintype.complete x)
    (by
      rw [List.length_map]
      show size (Adj (polyMod p Q)) ≤ size (Adj (polyMod p P))
      rw [size_adj hP.1, size_adj hQ.1]; exact Nat.le_refl _) s (Fintype.complete s)
  obtain ⟨a, _, e⟩ := List.mem_map.1 h2
  exact ⟨a, e⟩

/-! ## Matrices and quaternions -/

theorem matMul_sound {p : Nat} [IsPrime p] {A B : List Int} (hA : A.length = 4) (hB : B.length = 4) :
    matOf p (checkMatrices.matMul p A B) = matOf p A * matOf p B ∧ (checkMatrices.matMul p A B).length = 4 := by
  match A, B, hA, hB with
  | [a, b, c, d], [a', b', c', d'], _, _ =>
    refine ⟨?_, rfl⟩
    simp only [checkMatrices.matMul, matOf, Mat.mul_def, (reads_mod p).emod, Hom.map_add, Hom.map_mul]

theorem matOf_eq_iff {p : Nat} [IsPrime p] {A B : List Int} (hA : A.length = 4) (hB : B.length = 4) :
    leq p A B = true ↔ matOf p A = matOf p B := by
  rw [leq_iff (reads_mod p)]
  match A, B, hA, hB with
  | [a, b, c, d], [a', b', c', d'], _, _ =>
    constructor
    · intro e
      have key := fun i => congrArg (fun f => Poly.coeff f i) e
      simp only [coeff_toPoly] at key
      exact Mat.ext (key 0) (key 1) (key 2) (key 3)
    · intro e
      have e1 := congrArg Mat.a e
      have e2 := congrArg Mat.b e
      have e3 := congrArg Mat.c e
      have e4 := congrArg Mat.d e
      simp only [matOf] at e1 e2 e3 e4
      simp only [toPoly, e1, e2, e3, e4]

theorem matOf_zero_iff {p : Nat} [IsPrime p] {A : List Int} (hA : A.length = 4) :
    lzero p A = true ↔ matOf p A = 0 := by
  have h0 : toPoly (modHom p) [0, 0, 0, 0] = 0 := toPoly_replicate (φ := modHom p) 4
  have h1 : matOf p [0, 0, 0, 0] = 0 := by simp only [matOf, Hom.map_zero]; rfl
  rw [lzero_iff (reads_mod p), ← h0, ← leq_iff (reads_mod p), matOf_eq_iff hA rfl, h1]

theorem matrices_sound {p : Nat} {A B C D : List Int} (h : checkMatrices p A B C D = .ok) :
    ∃ _ : IsPrime p, matOf p A * matOf p B ≠ matOf p B * matOf p A ∧
      matOf p C ≠ 0 ∧ matOf p D ≠ 0 ∧ matOf p C * matOf p D = 0 := by
  rw [checkMatrices] at h
  obtain ⟨hp, h⟩ := withPrime_ok h
  rw [ensure_ok, ensure_ok, ensure_ok, ensure_ok, ensure_ok] at h
  obtain ⟨hl, _, h1, h2, h3, _⟩ := h
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hl
  obtain ⟨hA, hB, hC, hD⟩ := hl
  simp only [Bool.not_eq_true', Bool.and_eq_true] at h1 h2
  have mAB := matMul_sound (p := p) hA hB
  have mBA := matMul_sound (p := p) hB hA
  have mCD := matMul_sound (p := p) hC hD
  refine ⟨hp, fun e => ?_, fun e => ?_, fun e => ?_, ?_⟩
  · rw [← mAB.1, ← mBA.1, ← matOf_eq_iff mAB.2 mBA.2] at e
    rw [e] at h1; cases h1
  · rw [(matOf_zero_iff hC).2 e] at h2; cases h2.1
  · rw [(matOf_zero_iff hD).2 e] at h2; cases h2.2
  · rw [← mCD.1]; exact (matOf_zero_iff mCD.2).1 h3

theorem quaternions_sound {N : Nat} {x y : List Int} (h : checkQuaternions N x y = .ok) :
    quatOf x * quatOf y ≠ quatOf y * quatOf x ∧ Quat.norm (quatOf x) = N ∧ quatOf x * (quatOf x)⁻¹ = 1 := by
  rw [checkQuaternions, ensure_ok, ensure_ok, ensure_ok, ensure_ok] at h
  obtain ⟨hl, _, h1, h2, _⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hl h2
  have key : ∀ a b : Int, ((a : Rat) = (b : Rat)) → a = b := fun a b => Rat.intCast_inj.1
  match x, y, hl with
  | [a, b, c, d], [a', b', c', d'], _ =>
    have hne : quatOf [a, b, c, d] * quatOf [a', b', c', d'] ≠ quatOf [a', b', c', d'] * quatOf [a, b, c, d] := by
      intro e
      have e1 := congrArg Quat.b e
      have e2 := congrArg Quat.c e
      have e3 := congrArg Quat.d e
      simp only [quatOf, Quat.mul_def] at e1 e2 e3
      have t1 : c * d' = d * c' := key _ _ (by rw [Rat.intCast_mul, Rat.intCast_mul]; grind)
      have t2 : d * b' = b * d' := key _ _ (by rw [Rat.intCast_mul, Rat.intCast_mul]; grind)
      have t3 : b * c' = c * b' := key _ _ (by rw [Rat.intCast_mul, Rat.intCast_mul]; grind)
      simp [checkQuaternions.cross, t1, t2, t3] at h1
    refine ⟨hne, ?_, DivRing.mul_inv _ fun h0 => hne ?_⟩
    · simp only [checkQuaternions.sumSq] at h2
      have h3 := congrArg (fun n : Int => (n : Rat)) h2
      simp only [Rat.intCast_add, Rat.intCast_mul] at h3
      show (a : Rat) * a + b * b + c * c + d * d = _
      have h4 : (((N : Nat) : Int) : Rat) = (N : Rat) := Rat.intCast_natCast N
      have h5 : ((0 : Int) : Rat) = 0 := rfl
      rw [← h4, ← h3, h5]; grind
    · rw [h0, Semiring.zero_mul, Semiring.mul_zero]

/-! ## Separability -/

theorem separable_sound {p : Nat} {f a b : List Int} (h : checkSeparable p f a b = .ok) :
    ∃ _ : IsPrime p, Poly.gcd (polyMod p f) (deriv (polyMod p f)) = 1 := by
  rw [checkSeparable] at h
  obtain ⟨hp, h⟩ := withPrime_ok h
  rw [ensure_ok, ensure_ok, ensure_ok] at h
  obtain ⟨_, _, h, _⟩ := h
  have h1 := (leq_iff (reads_mod p) _ _).1 h
  rw [toPoly_ladd (reads_mod p), toPoly_lmul (reads_mod p), toPoly_lmul (reads_mod p), toPoly_lderiv (reads_mod p),
    toPoly_one] at h1
  exact ⟨hp, gcd_eq_one_iff.2 ⟨_, _, h1⟩⟩

theorem inseparable_sound {p : Nat} {f q c : List Int} (h : checkInseparable p f q c = .ok) :
    ∃ _ : IsPrime p, Poly.gcd (polyMod p f) (deriv (polyMod p f)) ≠ 1 := by
  rw [checkInseparable] at h
  obtain ⟨hp, h⟩ := withPrime_ok h
  rw [ensure_ok, ensure_ok, ensure_ok, ensure_ok, ensure_ok, decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨_, _, hl, hm, h, _⟩ := h
  have h1 := (leq_iff (reads_mod p) _ _).1 h
  rw [toPoly_lmul (reads_mod p), toPoly_lmul (reads_mod p)] at h1
  have hq : MonicOf (polyMod p q) (q.length - 1) := monicOf_toPoly _ (by omega) hm
  refine ⟨hp, fun e => ?_⟩
  obtain ⟨u, v, e⟩ := gcd_eq_one_iff.1 e
  obtain ⟨w, hw⟩ := squarefree_of_coprime e (q := polyMod p q) ⟨_, h1.symm⟩
  have h2 := deg_le_of_dvd poly_one_ne_zero (p := polyMod p q) ⟨w, hw.symm⟩
  rw [monicOf_one.deg_eq, hq.deg_eq] at h2
  omega

/-! ## The complete factorisation of `x^(p^n) - x` -/

theorem splitting_sound {p n : Nat} {l : List (List Int)} (h : checkSplitting p n l = .ok) :
    ∃ _ : IsPrime p, (l.map (polyMod p)).Nodup ∧
      (∀ Q, Q ∈ l.map (polyMod p) ↔ Irred Q ∧ ∃ d, MonicOf Q d ∧ d ∣ n) ∧
      lprod l (polyMod p) = X ^ p ^ n - X := by
  rw [checkSplitting] at h
  obtain ⟨hp, h⟩ := withPrime_ok h
  rw [ensure_ok, ensure_ok, decide_eq_true_iff] at h
  obtain ⟨hn, _, h⟩ := h
  obtain ⟨hl, h⟩ := withFactors_ok h
  rw [ensure_ok, ensure_ok] at h
  obtain ⟨_, h, _⟩ := h
  have hpn := two_le_pow hp.out.1 hn
  have h1 := (leq_iff (reads_mod p) _ _).1 h
  rw [toPoly_lprodL (reads_mod p), toPoly_xPowSubX hpn] at h1
  -- compare with the list of all irreducible polynomials of degree dividing `n`
  let L := (divisors n).flatMap (irrList (Fin p))
  have hL : L.Nodup := by
    refine List.pairwise_flatMap.2 ⟨fun d _ => nodup_irrList d, ?_⟩
    refine (nodup_divisors n).imp fun {d e} hne P hP Q hQ he => hne ?_
    subst he
    exact (mem_irrList.1 hP).2.deg_unique DivRing.one_ne_zero (mem_irrList.1 hQ).2
  have hm : ∀ Q, Q ∈ L ↔ Irred Q ∧ ∃ d, MonicOf Q d ∧ d ∣ n := by
    intro Q
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨d, hd, h⟩
      have h := mem_irrList.1 h
      exact ⟨h.1, d, h.2, (mem_divisors.1 hd).2⟩
    · rintro ⟨h, d, h1, h2⟩
      exact ⟨d, mem_divisors.2 ⟨hn, h2⟩, mem_irrList.2 ⟨h, h1⟩⟩
  have h2 := prod_irreducible_list hn hL hm
  rw [size_fin] at h2
  have hperm : (l.map (polyMod p)).Perm L := by
    refine factorisation_unique (fun q hq => ?_) (fun q hq => ?_) ?_
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
      exact ⟨(hl a ha).1, _, (hl a ha).2⟩
    · have := (hm q).1 hq
      obtain ⟨h1, d, h2, _⟩ := this
      exact ⟨h1, d, h2⟩
    · rw [lprod_map, h2]; exact h1
  exact ⟨hp, hperm.nodup_iff.2 hL, fun Q => (hperm.mem_iff).trans (hm Q), h1⟩

/-! ## Soundness -/

/-- **An accepted certificate states a true theorem.** -/
theorem check_sound (c : CertPkg) (h : check c = .ok) : Valid c := by
  obtain ⟨kind, nums, data⟩ := c
  unfold check at h
  unfold Valid
  dsimp only at h ⊢
  split at h
  · split at h
    · exact (withField_ok h).1
    · cases h
  · split at h
    · rename_i p f l
      rw [checkFactorisation] at h
      obtain ⟨hp, h⟩ := withPrime_ok h
      rw [ensure_ok, ensure_ok] at h
      obtain ⟨_, h⟩ := withMonic_ok h.2.2
      obtain ⟨h1, h⟩ := withFactors_ok h
      rw [ensure_ok, leq_iff (reads_mod p), toPoly_lprodL (reads_mod p)] at h
      exact ⟨hp, fun q hq => ⟨(h1 q hq).1, _, (h1 q hq).2⟩, h.1.symm⟩
    · cases h
  · split at h
    · exact order_sound h
    · cases h
  · split at h
    · exact minimal_sound h
    · cases h
  · split at h
    · have h := withCyclotomic_ok h
      exact ⟨h.1, h.2.1⟩
    · cases h
  · split at h
    · obtain ⟨hn, h1, h⟩ := withCyclotomic_ok h
      rw [ensure_ok, ensure_ok, beq_iff_eq, decide_eq_true_iff] at h
      refine ⟨?_, by omega⟩
      rw [h1 _ (Nat.dvd_refl _), polyInt, coeff_toPoly]; exact h.1
    · cases h
  · split at h
    · exact count_sound h
    · cases h
  · split at h
    · exact isomorphism_sound h
    · cases h
  · split at h
    · exact matrices_sound h
    · cases h
  · split at h
    · exact quaternions_sound h
    · cases h
  · split at h
    · exact separable_sound h
    · cases h
  · split at h
    · exact inseparable_sound h
    · cases h
  · split at h
    · rename_i table n a r
      obtain ⟨hn, h1, h⟩ := withCyclotomic_ok h
      rw [ensure_ok, ensure_ok, ensure_ok, ensure_ok, primeB_iff, beq_iff_eq, bne_iff_ne] at h
      obtain ⟨_, hr, h2, h3, _⟩ := h
      have h4 : (r : Int) ∣ eval (a : Int) (Phi n) := by
        rw [h1 n (Nat.dvd_refl n), polyInt, ← evalInt_eq]; exact Int.dvd_of_emod_eq_zero h2
      exact ⟨hr, h4, prime_dvd_Phi hn hr h4 fun hd => h3 (Nat.mod_eq_zero_of_dvd hd)⟩
    · cases h
  · split at h
    · rename_i table n q v
      rw [checkValue, ensure_ok, ensure_ok, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h
      obtain ⟨⟨hn, hq⟩, _, h⟩ := h
      obtain ⟨_, h1, h⟩ := withCyclotomic_ok h
      rw [ensure_ok, beq_iff_eq] at h
      have h2 : eval (q : Int) (Phi n) = v := by
        rw [h1 n (Nat.dvd_refl n), polyInt, ← evalInt_eq]; exact h.1
      have h3 := Phi_ge hn (q := (q : Int)) (by omega)
      exact ⟨h2, by omega⟩
    · cases h
  · split at h
    · exact splitting_sound h
    · cases h
  · cases h

theorem code_eq_zero {r : CheckResult} : r.code = 0 ↔ r = .ok := by
  cases r with
  | ok => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | fault c => constructor <;> intro h <;> cases c <;> cases h

/-- Different faults have different codes. -/
theorem code_injective (a b : FaultCode) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

end FiniteFieldsCyclotomy
