import Ising.PaperII.DifferentialAlgebra.Closure.DFinite

set_option autoImplicit false

/-!
# Paper II, Appendix I: the elimination for jointly D-finite integrands (stage P2R)

Source: `appendices/I-differential-transcendence.tex`, l.389-421 (first half of the proof of
lem:period, audit entry I.45).

For a convention of angular integration `S` and an integrand `Φ` whose mixed derivatives span a
finite-dimensional space over `E(ξ, z)`, put `g = Φ/(z_1 ⋯ z_m)`. The file proves the
displayed relation `Σ_γ L_γ(ξ, ∂_ξ) ∂_z^γ g = 0` with at least one nonzero operator `L_γ`
(`p2R_elimination`). The steps are those of the paper:

* a finite family `(g_j)` of mixed derivatives spanning the space, and a common denominator `d`
  of the matrices of the derivations and of the coordinates of `g` (`p2R_exists_system`);
* after multiplication by `d^n`, an expression with `n - 1` derivatives has coordinates that are
  polynomials of degree `≤ n c` (`p2R_Cleared`, `p2R_cleared_D`);
* for `q` large the `(q+1)^{m+2}` expressions `ξ^a ∂_ξ^b ∂_z^γ g`, `0 ≤ a, b, γ_j ≤ q`, lie in a
  space of smaller dimension `O(q^{m+1})`, hence are linearly dependent over `E`.
-/

open MvPolynomial

namespace Ising3D

noncomputable section

universe u

variable {E : Type u} [Field E] {𝒦 : p2R_GermField E} {m : ℕ}

/-! ## Polynomials in the coordinates -/

/-- The polynomials in `ξ, z_1, …, z_m` among the integrands. -/
def p2R_ev (S : p2R_TorusInt 𝒦 m) : MvPolynomial (Option (Fin m)) E →ₐ[E] S.H :=
  MvPolynomial.aeval S.v

/-- The derivations of the integrands extend the partial derivatives of polynomials. -/
theorem p2R_D_ev (S : p2R_TorusInt 𝒦 m) (i : Option (Fin m))
    (p : MvPolynomial (Option (Fin m)) E) : S.D i (p2R_ev S p) = p2R_ev S (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => rw [p2R_ev, MvPolynomial.aeval_C, Derivation.map_algebraMap, pderiv_C, map_zero]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p j ih =>
    have hX : p2R_ev S (X j) = S.v j := MvPolynomial.aeval_X _ _
    rw [map_mul, Derivation.leibniz, ih, pderiv_mul, map_add, map_mul, map_mul, hX, S.D_v,
      pderiv_X, smul_eq_mul, smul_eq_mul, Pi.single_apply]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte, map_one]
      ring
    · have h' : ¬ j = i := fun h0 ↦ h h0.symm
      simp only [h, h', ↓reduceIte, map_zero]
      ring

/-- A partial derivative lowers the total degree. -/
theorem p2R_totalDegree_pderiv (i : Option (Fin m)) (p : MvPolynomial (Option (Fin m)) E) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  refine Finset.sup_le fun s hs ↦ ?_
  rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hs
  have h1 : s + Finsupp.single i 1 ∈ p.support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hs)
  have h2 := MvPolynomial.le_totalDegree h1
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl] at h2
  omega

/-- The coordinates `ξ, z_1, …, z_m` are algebraically independent over `E`: a polynomial of
least degree that vanishes has vanishing partial derivatives. -/
theorem p2R_ev_injective [CharZero E] (S : p2R_TorusInt 𝒦 m) :
    Function.Injective (p2R_ev S) := by
  rw [injective_iff_map_eq_zero]
  have hbase : ∀ p : MvPolynomial (Option (Fin m)) E, p.totalDegree = 0 → p2R_ev S p = 0 →
      p = 0 := by
    intro p hp h0
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp
    rw [hp, p2R_ev, MvPolynomial.aeval_C] at h0
    have h1 : p.coeff 0 = 0 := (algebraMap E S.H).injective (by rw [h0, map_zero])
    rw [hp, h1, C_0]
  have hind : ∀ (n : ℕ) (p : MvPolynomial (Option (Fin m)) E), p.totalDegree ≤ n →
      p2R_ev S p = 0 → p = 0 := by
    intro n
    induction n with
    | zero => exact fun p hp h0 ↦ hbase p (Nat.le_zero.mp hp) h0
    | succ n ih =>
      intro p hp h0
      have hder : ∀ i, pderiv i p = 0 := fun i ↦ by
        refine ih _ ((p2R_totalDegree_pderiv i p).trans (by omega)) ?_
        rw [← p2R_D_ev, h0, map_zero]
      refine hbase p ?_ h0
      refine Nat.le_zero.mp (Finset.sup_le fun s hs ↦ ?_)
      by_contra hcon
      have hs0 : s ≠ 0 := fun h ↦ hcon (by rw [h]; exact le_of_eq Finsupp.sum_zero_index)
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hs0
      have hsi : s - Finsupp.single i 1 + Finsupp.single i 1 = s := by
        refine tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr ?_)
        exact Nat.one_le_iff_ne_zero.mpr hi
      have h1 := coeff_pderiv (i := i) p (s - Finsupp.single i 1)
      rw [hder i, hsi] at h1
      have h2 : p.coeff s = 0 := by
        refine (mul_eq_zero.mp h1.symm).resolve_right ?_
        exact Nat.cast_add_one_ne_zero (R := E) _
      exact MvPolynomial.mem_support_iff.mp hs h2
  exact fun p h0 ↦ hind _ p le_rfl h0

/-- The inclusion of the integrands in their field of fractions. -/
def p2R_fr (S : p2R_TorusInt 𝒦 m) : S.H →ₐ[E] FractionRing S.H :=
  IsScalarTower.toAlgHom E S.H (FractionRing S.H)

/-- The inclusion in the field of fractions is injective. -/
theorem p2R_fr_injective (S : p2R_TorusInt 𝒦 m) : Function.Injective (p2R_fr S) :=
  IsFractionRing.injective S.H (FractionRing S.H)

/-- Polynomials in the coordinates lie in `E(ξ, z)`. -/
theorem p2R_ev_mem (S : p2R_TorusInt 𝒦 m) (p : MvPolynomial (Option (Fin m)) E) :
    p2R_fr S (p2R_ev S p) ∈ p2R_angRat S := by
  have h1 : p2R_fr S (p2R_ev S p) = MvPolynomial.aeval (fun i ↦ p2R_fr S (S.v i)) p :=
    MvPolynomial.comp_aeval_apply S.v (p2R_fr S) p
  rw [h1]
  exact (IntermediateField.mem_adjoin_range_iff E _ _).mpr ⟨p, 1, by
    rw [map_one, div_one]
    rfl⟩

/-- A finite family of elements of `E(ξ, z)` has a common denominator in `E[ξ, z]`. -/
theorem p2R_angRat_common_denominator [CharZero E] (S : p2R_TorusInt 𝒦 m) {ι : Type*}
    (s : Finset ι) (a : ι → p2R_angRat S) :
    ∃ (q : MvPolynomial (Option (Fin m)) E) (p : ι → MvPolynomial (Option (Fin m)) E), q ≠ 0 ∧
      ∀ i ∈ s, p2R_fr S (p2R_ev S q) * (a i : FractionRing S.H) = p2R_fr S (p2R_ev S (p i)) := by
  classical
  have h0 : ∀ p, p2R_fr S (p2R_ev S p) = MvPolynomial.aeval (fun i ↦ p2R_fr S (S.v i)) p :=
    fun p ↦ MvPolynomial.comp_aeval_apply S.v (p2R_fr S) p
  have h1 : ∀ i, ∃ p q : MvPolynomial (Option (Fin m)) E, q ≠ 0 ∧
      p2R_fr S (p2R_ev S q) * (a i : FractionRing S.H) = p2R_fr S (p2R_ev S p) := by
    intro i
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_range_iff E
      (fun i ↦ p2R_fr S (S.v i)) (a i : FractionRing S.H)).mp (a i).2
    rw [← h0, ← h0] at hpq
    by_cases hq : p2R_fr S (p2R_ev S q) = 0
    · exact ⟨0, 1, one_ne_zero, by rw [hpq, hq, div_zero, mul_zero, map_zero, map_zero]⟩
    · refine ⟨p, q, fun h ↦ hq (by rw [h, map_zero, map_zero]), ?_⟩
      rw [hpq, mul_div_cancel₀ _ hq]
  choose p q hq hpq using h1
  refine ⟨∏ i ∈ s, q i, fun i ↦ p i * ∏ j ∈ s.erase i, q j,
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq i, fun i hi ↦ ?_⟩
  rw [← Finset.mul_prod_erase s q hi, map_mul, map_mul, map_mul, map_mul, ← hpq i]
  ring

/-! ## Mixed derivatives -/

/-- In a monoid, a commuting factor of an ordered product raises the exponent of its own
power. -/
theorem p2R_mul_listProd {M : Type*} [Monoid M] {ι : Type*} [DecidableEq ι] (f : ι → M)
    (hf : ∀ i j, Commute (f i) (f j)) (j : ι) (e : ι → ℕ) (l : List ι) (hl : l.Nodup)
    (hj : j ∈ l) :
    f j * (l.map fun i ↦ f i ^ e i).prod =
      (l.map fun i ↦ f i ^ (e + Pi.single j 1 : ι → ℕ) i).prod := by
  induction l with
  | nil => simp at hj
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    by_cases ha : a = j
    · subst ha
      have h1 : (l.map fun i ↦ f i ^ (e + Pi.single a 1 : ι → ℕ) i) = l.map fun i ↦ f i ^ e i := by
        refine List.map_congr_left fun i hi ↦ ?_
        have hne : i ≠ a := fun h ↦ hl.1 (h ▸ hi)
        rw [Pi.add_apply, Pi.single_eq_of_ne hne, add_zero]
      rw [h1, Pi.add_apply, Pi.single_eq_same, ← mul_assoc, ← pow_succ']
    · have hjl : j ∈ l := (List.mem_cons.mp hj).resolve_left fun h ↦ ha h.symm
      rw [← mul_assoc, ((hf j a).pow_right (e a)).eq, mul_assoc, ih hl.2 hjl, Pi.add_apply,
        Pi.single_eq_of_ne ha, add_zero]

/-- The partial derivatives as commuting endomorphisms. -/
theorem p2R_D_commute (S : p2R_TorusInt 𝒦 m) (i j : Option (Fin m)) :
    Commute (S.D i).toLinearMap (S.D j).toLinearMap :=
  LinearMap.ext fun h ↦ S.D_comm i j h

/-- A partial derivative of a mixed derivative is a mixed derivative. -/
theorem p2R_D_mixed (S : p2R_TorusInt 𝒦 m) (i : Option (Fin m)) (a : Option (Fin m) → ℕ)
    (h : S.H) : ∃ b : Option (Fin m) → ℕ, S.D i (p2R_mixed S a h) = p2R_mixed S b h := by
  classical
  rcases i with _ | j
  · refine ⟨a + Pi.single none 1, ?_⟩
    change ((S.D none).toLinearMap * p2R_mixed S a) h = _
    congr 1
    rw [p2R_mixed, p2R_mixed, ← mul_assoc, ← pow_succ', Pi.add_apply, Pi.single_eq_same]
    congr 3
  · refine ⟨a + Pi.single (some j) 1, ?_⟩
    change ((S.D (some j)).toLinearMap * p2R_mixed S a) h = _
    congr 1
    rw [p2R_mixed, p2R_mixed, ← mul_assoc,
      ((p2R_D_commute S (some j) none).pow_right (a none)).eq, mul_assoc,
      p2R_mul_listProd (fun j ↦ (S.D (some j)).toLinearMap)
        (fun i j ↦ p2R_D_commute S (some i) (some j)) j (fun j ↦ a (some j)) _
        (List.nodup_finRange m) (List.mem_finRange j), Pi.add_apply,
      Pi.single_eq_of_ne (Option.some_ne_none j).symm, add_zero]
    congr 3
    funext i
    congr 1
    rw [Pi.add_apply, Pi.add_apply]
    congr 1
    by_cases hij : i = j
    · subst hij
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne fun h0 ↦ hij (Option.some_injective _ h0)]

/-! ## A basis and its differential system -/

/-- **The differential system of a jointly D-finite integrand** (l.394-404). There are finitely
many integrands `g_j` (mixed derivatives of `Φ`), a nonzero polynomial `d` and polynomials
`M_{i,j,l}`, `p_l` in `ξ, z` with `d ∂_i g_j = Σ_l M_{i,j,l} g_l`, and `d g = Σ_l p_l g_l` for any
prescribed integrand `g` that is a multiple `r Φ` by a rational function `r ∈ E(ξ, z)`. -/
theorem p2R_exists_system [CharZero E] (S : p2R_TorusInt 𝒦 m) (Φ : S.H)
    (hΦ : p2R_JointDFin S Φ) (g : S.H) (r : p2R_angRat S)
    (hg : p2R_fr S g = r * p2R_fr S Φ) :
    ∃ (κ : Type u) (_ : Fintype κ) (G : κ → S.H) (d : MvPolynomial (Option (Fin m)) E)
      (M : Option (Fin m) → κ → κ → MvPolynomial (Option (Fin m)) E)
      (p : κ → MvPolynomial (Option (Fin m)) E), d ≠ 0 ∧
      (∀ i j, p2R_ev S d * S.D i (G j) = ∑ l, p2R_ev S (M i j l) * G l) ∧
      p2R_ev S d * g = ∑ l, p2R_ev S (p l) * G l := by
  classical
  -- finitely many mixed derivatives span
  obtain ⟨T, hT, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (Module.Finite.iff_fg.mp hΦ)
  choose! a ha using fun t (ht : t ∈ T) ↦ hT ht
  set G : T → S.H := fun t ↦ p2R_mixed S (a t) Φ with hG
  have hGt : ∀ t : T, p2R_fr S (G t) = t := fun t ↦ ha t t.2
  have hmem : ∀ b, p2R_fr S (p2R_mixed S b Φ) ∈ Submodule.span (p2R_angRat S) (T : Set _) := by
    intro b
    rw [← hspan]
    exact Submodule.subset_span ⟨b, rfl⟩
  have hcoord : ∀ x ∈ Submodule.span (p2R_angRat S) (T : Set (FractionRing S.H)),
      ∃ c : T → p2R_angRat S, x = ∑ l, (c l : FractionRing S.H) * p2R_fr S (G l) := by
    intro x hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_finset' (s := T)).mp hx
    refine ⟨c, ?_⟩
    rw [← hc]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hGt l, Algebra.smul_def]
    rfl
  -- coordinates of the derivatives and of `g`
  have hD : ∀ (i : Option (Fin m)) (j : T), ∃ c : T → p2R_angRat S,
      p2R_fr S (S.D i (G j)) = ∑ l, (c l : FractionRing S.H) * p2R_fr S (G l) := by
    intro i j
    obtain ⟨b, hb⟩ := p2R_D_mixed S i (a j) Φ
    refine hcoord _ ?_
    rw [hG, hb]
    exact hmem b
  choose c hc using hD
  obtain ⟨c', hc'⟩ : ∃ c' : T → p2R_angRat S,
      p2R_fr S g = ∑ l, (c' l : FractionRing S.H) * p2R_fr S (G l) := by
    refine hcoord _ ?_
    rw [hg]
    have h0 : p2R_fr S Φ ∈ Submodule.span (p2R_angRat S) (T : Set (FractionRing S.H)) := by
      have h1 := hmem 0
      have h2 : p2R_mixed S 0 Φ = Φ := by
        rw [p2R_mixed]
        simp
      rwa [h2] at h1
    exact Submodule.smul_mem _ r h0
  -- a common denominator
  obtain ⟨d, p, hd, hp⟩ := p2R_angRat_common_denominator S
    (Finset.univ : Finset (Option (Option (Fin m) × T × T) ⊕ T))
    (fun x ↦ Sum.elim (fun y ↦ y.elim 0 fun y ↦ c y.1 y.2.1 y.2.2) c' x)
  refine ⟨T, inferInstance, G, d, fun i j l ↦ p (Sum.inl (some (i, j, l))),
    fun l ↦ p (Sum.inr l), hd, fun i j ↦ ?_, ?_⟩
  · apply p2R_fr_injective S
    rw [map_mul, hc, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, ← hp (Sum.inl (some (i, j, l))) (Finset.mem_univ _), mul_assoc]
    rfl
  · apply p2R_fr_injective S
    rw [map_mul, hc', map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, ← hp (Sum.inr l) (Finset.mem_univ _), mul_assoc]
    rfl

/-! ## Growth of denominators and degrees -/

section Growth

variable (S : p2R_TorusInt 𝒦 m) {κ : Type u} [Fintype κ] (G : κ → S.H)
  (d : MvPolynomial (Option (Fin m)) E)

/-- After multiplication by `d^n` the integrand `h` is a combination of the `g_j` with
polynomial coefficients of degree at most `e`. -/
def p2R_Cleared (n e : ℕ) (h : S.H) : Prop :=
  ∃ p : κ → MvPolynomial (Option (Fin m)) E, (∀ j, (p j).totalDegree ≤ e) ∧
    p2R_ev S d ^ n * h = ∑ j, p2R_ev S (p j) * G j

variable {S G d}

/-- One more power of the denominator raises the degree by at most `c ≥ deg d`. -/
theorem p2R_cleared_succ {c n e : ℕ} (hd : d.totalDegree ≤ c) {h : S.H}
    (hh : p2R_Cleared S G d n e h) : p2R_Cleared S G d (n + 1) (e + c) h := by
  obtain ⟨p, hp, hsum⟩ := hh
  refine ⟨fun j ↦ d * p j, fun j ↦ (totalDegree_mul _ _).trans ?_, ?_⟩
  · have := hp j
    omega
  · rw [pow_succ', mul_assoc, hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc]

/-- Multiplication by `ξ^a` raises the degree by `a`. -/
theorem p2R_cleared_xi {n e : ℕ} {h : S.H} (hh : p2R_Cleared S G d n e h) (a : ℕ) :
    p2R_Cleared S G d n (e + a) (S.v none ^ a * h) := by
  obtain ⟨p, hp, hsum⟩ := hh
  refine ⟨fun j ↦ X none ^ a * p j, fun j ↦ (totalDegree_mul _ _).trans ?_, ?_⟩
  · have h1 := hp j
    have h2 : ((X none : MvPolynomial (Option (Fin m)) E) ^ a).totalDegree ≤ a := by
      refine (totalDegree_pow _ _).trans ?_
      rw [totalDegree_X, mul_one]
    omega
  · rw [mul_left_comm, hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow, mul_assoc]
    congr 2
    exact (MvPolynomial.aeval_X _ _).symm

/-- **One derivative** raises the denominator exponent by one and the degree of the coordinates
by at most `c` (l.404-410: the quotient rule for the coordinates and the matrix rule for the
basis). -/
theorem p2R_cleared_D {c n e : ℕ} (hd : d.totalDegree ≤ c)
    {M : Option (Fin m) → κ → κ → MvPolynomial (Option (Fin m)) E}
    (hM : ∀ i j l, (M i j l).totalDegree ≤ c)
    (hG : ∀ i j, p2R_ev S d * S.D i (G j) = ∑ l, p2R_ev S (M i j l) * G l) {h : S.H}
    (hh : p2R_Cleared S G d n e h) (i : Option (Fin m)) :
    p2R_Cleared S G d (n + 1) (e + c) (S.D i h) := by
  classical
  obtain ⟨p, hp, hsum⟩ := hh
  refine ⟨fun l ↦ d * pderiv i (p l) - (n : MvPolynomial (Option (Fin m)) E) * pderiv i d * p l +
    ∑ j, p j * M i j l, fun l ↦ ?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have h1 := p2R_totalDegree_pderiv i (p l)
      have h2 := hp l
      omega
    · refine (totalDegree_mul _ _).trans ?_
      have h1 : ((n : MvPolynomial (Option (Fin m)) E) * pderiv i d).totalDegree ≤ c := by
        refine (totalDegree_mul _ _).trans ?_
        have h3 : (n : MvPolynomial (Option (Fin m)) E).totalDegree = 0 := by
          rw [← map_natCast (C : E →+* MvPolynomial (Option (Fin m)) E), totalDegree_C]
        have h4 := p2R_totalDegree_pderiv i d
        omega
      have h2 := hp l
      omega
    · refine totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul _ _).trans ?_
      have h1 := hp j
      have h2 := hM i j l
      omega
  · have h1 : p2R_ev S d * S.D i (p2R_ev S d ^ n) =
        (n : S.H) * p2R_ev S (pderiv i d) * p2R_ev S d ^ n := by
      rw [Derivation.leibniz_pow, p2R_D_ev]
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, pow_succ]
        ring
    have h2 := congrArg (S.D i) hsum
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_sum] at h2
    have h3 : p2R_ev S d ^ (n + 1) * S.D i h =
        p2R_ev S d * (∑ j, S.D i (p2R_ev S (p j) * G j)) -
          (n : S.H) * p2R_ev S (pderiv i d) * ∑ j, p2R_ev S (p j) * G j := by
      rw [← h2, ← hsum]
      linear_combination (-h) * h1
    rw [h3]
    have h4 : p2R_ev S d * (∑ j, S.D i (p2R_ev S (p j) * G j)) =
        ∑ l, p2R_ev S (d * pderiv i (p l)) * G l +
          ∑ l, p2R_ev S (∑ j, p j * M i j l) * G l := by
      have h5 : ∑ l, p2R_ev S (∑ j, p j * M i j l) * G l =
          ∑ j, p2R_ev S (p j) * (p2R_ev S d * S.D i (G j)) := by
        simp only [hG, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      rw [h5, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Derivation.leibniz, p2R_D_ev, smul_eq_mul, smul_eq_mul, map_mul]
      ring
    rw [h4, Finset.mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_add, map_sub, map_mul, map_mul (p2R_ev S) (_ * _) (p l), map_mul, map_natCast]
    ring

/-- `n` powers of the denominator and degree `n c` are enough also for more powers. -/
theorem p2R_cleared_add {c n : ℕ} (hd : d.totalDegree ≤ c) {h : S.H}
    (hh : p2R_Cleared S G d n (n * c) h) (k : ℕ) :
    p2R_Cleared S G d (n + k) ((n + k) * c) h := by
  induction k with
  | zero => exact hh
  | succ k ih =>
    have h1 := p2R_cleared_succ hd ih
    rwa [show (n + k) * c + c = (n + (k + 1)) * c by ring] at h1

/-- A power of a partial derivative. -/
theorem p2R_cleared_pow {c n : ℕ} (hd : d.totalDegree ≤ c)
    {M : Option (Fin m) → κ → κ → MvPolynomial (Option (Fin m)) E}
    (hM : ∀ i j l, (M i j l).totalDegree ≤ c)
    (hG : ∀ i j, p2R_ev S d * S.D i (G j) = ∑ l, p2R_ev S (M i j l) * G l) {h : S.H}
    (hh : p2R_Cleared S G d n (n * c) h) (i : Option (Fin m)) (k : ℕ) :
    p2R_Cleared S G d (n + k) ((n + k) * c) (((S.D i).toLinearMap ^ k) h) := by
  induction k with
  | zero => exact hh
  | succ k ih =>
    have h1 := p2R_cleared_D hd hM hG ih i
    rw [show (n + k) * c + c = (n + (k + 1)) * c by ring] at h1
    rw [pow_succ']
    exact h1

/-- **Mixed derivatives**: if `h` is cleared by `d^n` with degree `n c`, then `∂^a h` is cleared
by `d^{n + |a|}` with degree `(n + |a|) c` (l.404-410). -/
theorem p2R_cleared_mixed {c n : ℕ} (hd : d.totalDegree ≤ c)
    {M : Option (Fin m) → κ → κ → MvPolynomial (Option (Fin m)) E}
    (hM : ∀ i j l, (M i j l).totalDegree ≤ c)
    (hG : ∀ i j, p2R_ev S d * S.D i (G j) = ∑ l, p2R_ev S (M i j l) * G l) {h : S.H}
    (hh : p2R_Cleared S G d n (n * c) h) (a : Option (Fin m) → ℕ) :
    p2R_Cleared S G d (n + ∑ i, a i) ((n + ∑ i, a i) * c) (p2R_mixed S a h) := by
  have hlist : ∀ l : List (Fin m), p2R_Cleared S G d (n + (l.map fun j ↦ a (some j)).sum)
      ((n + (l.map fun j ↦ a (some j)).sum) * c)
      ((l.map fun j ↦ (S.D (some j)).toLinearMap ^ a (some j)).prod h) := by
    intro l
    induction l with
    | nil => exact hh
    | cons j l ih =>
      have h1 := p2R_cleared_pow hd hM hG ih (some j) (a (some j))
      rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons]
      rwa [show n + (l.map fun j ↦ a (some j)).sum + a (some j) =
        n + (a (some j) + (l.map fun j ↦ a (some j)).sum) by ring] at h1
  have h2 := p2R_cleared_pow hd hM hG (hlist (List.finRange m)) none (a none)
  rw [← Fin.sum_univ_def, show n + ∑ j : Fin m, a (some j) + a none = n + ∑ i, a i by
    rw [Fintype.sum_option]; ring] at h2
  exact h2

end Growth

/-! ## Counting -/

/-- **A dimension count** (l.411-413): polynomials of degree at most `e` in `m + 1` variables form
a space of dimension at most `(e+1)^{m+1}`, so a larger family of vectors of such polynomials is
linearly dependent. -/
theorem p2R_exists_dependence {J κ : Type*} [Fintype J] [Fintype κ] (e : ℕ)
    (p : J → κ → MvPolynomial (Option (Fin m)) E) (hp : ∀ x j, (p x j).totalDegree ≤ e)
    (hcard : Fintype.card κ * (e + 1) ^ (m + 1) < Fintype.card J) :
    ∃ c : J → E, c ≠ 0 ∧ ∀ j, ∑ x, C (c x) * p x j = 0 := by
  classical
  let f : (J → E) →ₗ[E] (κ → (Option (Fin m) → Fin (e + 1)) → E) :=
    { toFun := fun c j s ↦ ∑ x, c x *
        (p x j).coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (s i : ℕ))
      map_add' := fun c c' ↦ by
        funext j s
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        funext j s
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply, mul_assoc] }
  have hker : LinearMap.ker f ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_pi_fintype]
    simp only [Module.finrank_fintype_fun_eq_card, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_option, smul_eq_mul]
    exact hcard
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp hker
  refine ⟨c, hc0, fun j ↦ ?_⟩
  ext s
  simp only [coeff_sum, coeff_C_mul]
  by_cases hs : ∀ i, s i < e + 1
  · have h1 := congrFun (congrFun (LinearMap.mem_ker.mp hc) j) fun i ↦ ⟨s i, hs i⟩
    have h2 : (Finsupp.equivFunOnFinite.symm fun i ↦ s i) = s := Finsupp.ext fun _ ↦ rfl
    have h3 : ∑ x, c x * (p x j).coeff (Finsupp.equivFunOnFinite.symm fun i ↦ s i) = 0 := h1
    rw [h2] at h3
    rw [h3]
    rfl
  · push Not at hs
    obtain ⟨i, hi⟩ := hs
    refine (Finset.sum_eq_zero fun x _ ↦ ?_).trans rfl
    rw [coeff_eq_zero_of_totalDegree_lt, mul_zero]
    refine lt_of_le_of_lt (hp x j) (lt_of_lt_of_le hi ?_)
    refine Finset.single_le_sum (f := fun i ↦ s i) (fun _ _ ↦ Nat.zero_le _) ?_
    rw [Finsupp.mem_support_iff]
    omega

/-- The multi-index `(b, γ)` of `∂_ξ^b ∂_z^γ`. -/
def p2R_idx {q : ℕ} (b : Fin (q + 1)) (γ : Fin m → Fin (q + 1)) : Option (Fin m) → ℕ :=
  fun o ↦ o.elim (b : ℕ) fun j ↦ (γ j : ℕ)

/-- **The elimination** (audit I.45; l.404-421, the display `Σ_γ L_γ(ξ, ∂_ξ) ∂_z^γ g = 0`). Let
`Φ` be jointly D-finite and `g = r Φ` with `r ∈ E(ξ, z)`. For some `q` the expressions
`ξ^a ∂_ξ^b ∂_z^γ g` with `0 ≤ a, b, γ_1, …, γ_m ≤ q` satisfy a nontrivial linear relation with
coefficients in `E`. The operator `L_γ` is `Σ_{a, b} c(a, b, γ) ξ^a ∂_ξ^b`. -/
theorem p2R_elimination [CharZero E] (S : p2R_TorusInt 𝒦 m) (Φ : S.H)
    (hΦ : p2R_JointDFin S Φ) (g : S.H) (r : p2R_angRat S)
    (hg : p2R_fr S g = r * p2R_fr S Φ) :
    ∃ (q : ℕ) (c : Fin (q + 1) × Fin (q + 1) × (Fin m → Fin (q + 1)) → E), c ≠ 0 ∧
      ∑ x, c x • (S.v none ^ (x.1 : ℕ) * p2R_mixed S (p2R_idx x.2.1 x.2.2) g) = 0 := by
  classical
  obtain ⟨κ, _, G, d, M, p₀, hd0, hM, hp₀⟩ := p2R_exists_system S Φ hΦ g r hg
  -- one bound for all degrees
  obtain ⟨c, hdc, hMc, hpc⟩ : ∃ c : ℕ, d.totalDegree ≤ c ∧
      (∀ i j l, (M i j l).totalDegree ≤ c) ∧ ∀ l, (p₀ l).totalDegree ≤ c := by
    refine ⟨d.totalDegree +
      (Finset.univ.sup fun x : Option (Fin m) × κ × κ ↦ (M x.1 x.2.1 x.2.2).totalDegree) +
      Finset.univ.sup fun l ↦ (p₀ l).totalDegree, by omega, fun i j l ↦ ?_, fun l ↦ ?_⟩
    · have h1 := Finset.le_sup (f := fun x : Option (Fin m) × κ × κ ↦
        (M x.1 x.2.1 x.2.2).totalDegree) (Finset.mem_univ (i, j, l))
      dsimp only at h1
      omega
    · have h1 := Finset.le_sup (f := fun l ↦ (p₀ l).totalDegree) (Finset.mem_univ l)
      omega
  have hstart : p2R_Cleared S G d 1 (1 * c) g :=
    ⟨p₀, fun j ↦ (hpc j).trans (by omega), by rw [pow_one]; exact hp₀⟩
  set C₀ : ℕ := c * (m + 1) + 1 with hC₀
  set q : ℕ := Fintype.card κ * C₀ ^ (m + 1) with hq
  set N : ℕ := 1 + (q + m * q) with hN
  -- the family, cleared by `d^N`
  have hfam : ∀ x : Fin (q + 1) × Fin (q + 1) × (Fin m → Fin (q + 1)),
      p2R_Cleared S G d N (N * c + q)
        (S.v none ^ (x.1 : ℕ) * p2R_mixed S (p2R_idx x.2.1 x.2.2) g) := by
    intro x
    have h1 := p2R_cleared_mixed hdc hMc hM hstart (p2R_idx x.2.1 x.2.2)
    have hsum : ∑ i, p2R_idx x.2.1 x.2.2 i ≤ q + m * q := by
      rw [Fintype.sum_option]
      refine add_le_add (Nat.lt_succ_iff.mp x.2.1.2) ?_
      refine (Finset.sum_le_card_nsmul _ _ q fun j _ ↦ Nat.lt_succ_iff.mp (x.2.2 j).2).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hsum
    have h2 := p2R_cleared_add hdc h1 k
    rw [show 1 + ∑ i, p2R_idx x.2.1 x.2.2 i + k = N by omega] at h2
    obtain ⟨p, hp, hps⟩ := p2R_cleared_xi h2 (x.1 : ℕ)
    exact ⟨p, fun j ↦ (hp j).trans (by have := x.1.2; omega), hps⟩
  choose p hp hps using hfam
  have hcard : Fintype.card κ * (N * c + q + 1) ^ (m + 1) <
      Fintype.card (Fin (q + 1) × Fin (q + 1) × (Fin m → Fin (q + 1))) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h1 : N * c + q + 1 ≤ C₀ * (q + 1) := by
      rw [hN, hC₀]
      nlinarith [Nat.zero_le (c * m)]
    calc Fintype.card κ * (N * c + q + 1) ^ (m + 1)
        ≤ Fintype.card κ * (C₀ * (q + 1)) ^ (m + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
      _ = q * (q + 1) ^ (m + 1) := by rw [hq, mul_pow, mul_assoc]
      _ < (q + 1) * (q + 1) ^ (m + 1) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self q) (Nat.pow_pos (Nat.succ_pos q))
      _ = (q + 1) * ((q + 1) * (q + 1) ^ m) := by rw [pow_succ' (q + 1) m]
  obtain ⟨b, hb0, hb⟩ := p2R_exists_dependence (N * c + q) p hp hcard
  refine ⟨q, b, hb0, ?_⟩
  have hdN : p2R_ev S d ^ N ≠ 0 := pow_ne_zero _ fun h0 ↦
    hd0 (p2R_ev_injective S (by rw [h0, map_zero]))
  refine (mul_eq_zero.mp ?_).resolve_left hdN
  rw [Finset.mul_sum]
  calc ∑ x, p2R_ev S d ^ N *
        (b x • (S.v none ^ (x.1 : ℕ) * p2R_mixed S (p2R_idx x.2.1 x.2.2) g))
      = ∑ x, ∑ j, p2R_ev S (C (b x) * p x j) * G j := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [mul_smul_comm, hps x, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, Algebra.smul_def, mul_assoc]
        congr 1
        exact (MvPolynomial.aeval_C _ _).symm
    _ = ∑ j, p2R_ev S (∑ x, C (b x) * p x j) * G j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_sum, Finset.sum_mul]
    _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hb j, map_zero, zero_mul]

end

end Ising3D
