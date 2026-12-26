/- Reading edition
Develops ultrapower germs over a hyperfilter with coordinate representatives, proving the
coordinate maps are eventually ring homomorphisms and that polynomial coefficient slices
preserve homogeneity, divisibility, units and primality.
-/

import P.AdditionalResults.H.HomogeneousMapsAndJacobianIteration
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace SupplementaryConditions.TraceForms
open MvPolynomial ArithmeticBackground
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
noncomputable section

abbrev hyperfilterNat : Filter ℕ := hyperfilter ℕ
def germRep {X : Type} (a : Germ hyperfilterNat X) : ℕ → X := Quotient.out a
section
variable {X : Type}
theorem out_coe_eq (a : Germ hyperfilterNat X) : ((germRep a : ℕ → X) : Germ hyperfilterNat X) = a := Quotient.out_eq' a
theorem eventually_out_coe (f : ℕ → X) : ∀ᶠ n in hyperfilterNat, germRep (f : Germ hyperfilterNat X) n = f n := Germ.coe_eq.1 (out_coe_eq _)
theorem germ_eq_iff_eventually {a b : Germ hyperfilterNat X} : a = b ↔ ∀ᶠ n in hyperfilterNat, germRep a n = germRep b n :=
  ⟨fun h => h ▸ .of_forall fun _ => rfl, fun h => (out_coe_eq a).symm.trans ((Germ.coe_eq.2 h).trans (out_coe_eq b))⟩
theorem eventually_ge (c : ℕ) : ∀ᶠ n in hyperfilterNat, c ≤ n := (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le) (eventually_ge_atTop c)
theorem eventually_not_of_not {p : ℕ → Prop} (h : ¬ ∀ᶠ n in hyperfilterNat, p n) : ∀ᶠ n in hyperfilterNat, ¬ p n := Ultrafilter.eventually_not.2 h
theorem eventually_const_of_bounded {m : ℕ → ℕ} {b : ℕ} (h : ∀ᶠ n in hyperfilterNat, m n ≤ b) : ∃ e ≤ b, ∀ᶠ n in hyperfilterNat, m n = e := by
  obtain ⟨e, h1, h2⟩ := (Ultrafilter.eventually_exists_mem_iff (f := hyperfilter ℕ) (P := fun e n => m n = e)
    (Set.finite_Iic b)).1 (h.mono fun n h => ⟨_, h, rfl⟩)
  exact ⟨e, h1, h2⟩
theorem eventually_forall_of_forall_seq {p : ℕ → X → Prop} (h : ∀ x : ℕ → X, ∀ᶠ n in hyperfilterNat, p n (x n)) : ∀ᶠ n in hyperfilterNat, ∀ x, p n x := by
  by_contra e
  obtain ⟨x, hx⟩ := ((eventually_not_of_not e).mono fun _ => not_forall.1).choice
  obtain ⟨n, a, b⟩ := (hx.and (h x)).exists
  exact a b
def germFamilyRep {τ : Type} (n : ℕ) (y : τ → Germ hyperfilterNat X) : τ → X := fun i => germRep (y i) n
theorem exists_germ_vector {τ : Type} [Finite τ] (x : ℕ → τ → X) : ∃ y : τ → Germ hyperfilterNat X, ∀ᶠ n in hyperfilterNat, germFamilyRep n y = x n :=
  ⟨fun i => (fun n => x n i : ℕ → X), (eventually_all.2 fun i => eventually_out_coe fun n => x n i).mono fun _ => _root_.funext⟩
theorem eventually_forall_of_germ {τ : Type} [Finite τ] {p : ℕ → (τ → X) → Prop} (h : ∀ y : τ → Germ hyperfilterNat X, ∀ᶠ n in hyperfilterNat, p n (germFamilyRep n y)) :
    ∀ᶠ n in hyperfilterNat, ∀ x, p n x := eventually_forall_of_forall_seq fun x => (exists_germ_vector x).elim fun y e => (e.and (h y)).mono fun _ a => a.1 ▸ a.2
end

variable {K τ τ' : Type} [Field K]
abbrev germRingHom4 (K : Type) [Field K] : (ℕ → K) →+* Germ hyperfilterNat K := Germ.coeRingHom hyperfilterNat
abbrev constAlgebra (K : Type) [Field K] : Algebra K (Germ hyperfilterNat K) := ((germRingHom4 K).comp (Pi.constRingHom ℕ K)).toAlgebra
instance [CharZero K] : CharZero (Germ hyperfilterNat K) := ((germRingHom4 K).comp (Pi.constRingHom ℕ K)).charZero_iff
  (RingHom.injective _) |>.1 inferInstance
instance [IsAlgClosed K] : IsAlgClosed (Germ hyperfilterNat K) := .of_exists_root _ fun p hm hi => by
  obtain ⟨P, rfl, h1, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := germRingHom4 K) Quot.mk_surjective p) hm
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (Pi.evalRingHom (fun _ => K) i))
    (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [h2.natDegree_map, h1]; exact hi.natDegree_pos)).ne'
  refine ⟨germRingHom4 K x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval x = 0 from _root_.funext fun i =>
    (Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ => K) i) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx i)),
    map_zero]
theorem eventually_out_of_eq {a : Germ hyperfilterNat K} {f : ℕ → K} (h : a = f) : ∀ᶠ n in hyperfilterNat, germRep a n = f n := h ▸ eventually_out_coe f
theorem eventually_rep_zero : ∀ᶠ n in hyperfilterNat, germRep (0 : Germ hyperfilterNat K) n = 0 := eventually_out_coe fun _ => 0
theorem eventually_out_one : ∀ᶠ n in hyperfilterNat, germRep (1 : Germ hyperfilterNat K) n = 1 := eventually_out_coe fun _ => 1
theorem eventually_out_add (a b : Germ hyperfilterNat K) : ∀ᶠ n in hyperfilterNat, germRep (a + b) n = germRep a n + germRep b n :=
  eventually_out_of_eq (f := germRep a + germRep b) (by rw [Germ.coe_add, out_coe_eq, out_coe_eq])
theorem eventually_out_mul (a b : Germ hyperfilterNat K) : ∀ᶠ n in hyperfilterNat, germRep (a * b) n = germRep a n * germRep b n :=
  eventually_out_of_eq (f := germRep a * germRep b) (by rw [Germ.coe_mul, out_coe_eq, out_coe_eq])
theorem eventually_out_neg (a : Germ hyperfilterNat K) : ∀ᶠ n in hyperfilterNat, germRep (-a) n = -germRep a n := eventually_out_of_eq (f := -germRep a) (by rw [Germ.coe_neg, out_coe_eq])
theorem eventually_out_inv (a : Germ hyperfilterNat K) : ∀ᶠ n in hyperfilterNat, germRep a⁻¹ n = (germRep a n)⁻¹ := eventually_out_of_eq (f := (germRep a)⁻¹) (by rw [Germ.coe_inv, out_coe_eq])
theorem eventually_out_div (a b : Germ hyperfilterNat K) : ∀ᶠ n in hyperfilterNat, germRep (a / b) n = germRep a n / germRep b n :=
  eventually_out_of_eq (f := germRep a / germRep b) (by rw [Germ.coe_div, out_coe_eq, out_coe_eq])
theorem eq_zero_iff_eventually {a : Germ hyperfilterNat K} : a = 0 ↔ ∀ᶠ n in hyperfilterNat, germRep a n = 0 :=
  ⟨fun h => h ▸ eventually_rep_zero, fun h => (out_coe_eq a).symm.trans (Germ.coe_eq.2 h)⟩
theorem eventually_out_ne_zero {a : Germ hyperfilterNat K} (h : a ≠ 0) : ∀ᶠ n in hyperfilterNat, germRep a n ≠ 0 := eventually_not_of_not (mt eq_zero_iff_eventually.2 h)
theorem eventually_component_ne_zero {y : τ → Germ hyperfilterNat K} (h : y ≠ 0) : ∀ᶠ n in hyperfilterNat, germFamilyRep n y ≠ 0 :=
  (Function.ne_iff.1 h).elim fun i hi => (eventually_out_ne_zero hi).mono fun _ a => Function.ne_iff.2 ⟨i, a⟩
def germSubfield (E : ℕ → Subfield K) : Subfield (Germ hyperfilterNat K) where
  carrier := {a | ∀ᶠ n in hyperfilterNat, germRep a n ∈ E n}
  mul_mem' {a b} h h' := by filter_upwards [h, h', eventually_out_mul a b] with n x y z using z ▸ mul_mem x y
  one_mem' := eventually_out_one.mono fun _ h => by rw [h]; exact one_mem _
  add_mem' {a b} h h' := by filter_upwards [h, h', eventually_out_add a b] with n x y z using z ▸ add_mem x y
  zero_mem' := eventually_rep_zero.mono fun _ h => by rw [h]; exact zero_mem _
  neg_mem' {a} h := by filter_upwards [h, eventually_out_neg a] with n x z using z ▸ neg_mem x
  inv_mem' a h := by filter_upwards [h, eventually_out_inv a] with n x z using z ▸ inv_mem x

def composeLeft (n : ℕ) (A : MvPolynomial τ (Germ hyperfilterNat K)) : MvPolynomial τ K := ∑ α ∈ A.support, monomial α (germRep (A.coeff α) n)
variable {A B : MvPolynomial τ (Germ hyperfilterNat K)}
open Classical in
theorem slice_coeff (n : ℕ) (α : τ →₀ ℕ) : (composeLeft n A).coeff α = if α ∈ A.support then germRep (A.coeff α) n else 0 := by
  simp only [composeLeft, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
theorem eventually_slice_coeff : ∀ᶠ n in hyperfilterNat, ∀ (A : MvPolynomial τ (Germ hyperfilterNat K)) α, (composeLeft n A).coeff α = germRep (A.coeff α) n :=
  (eventually_rep_zero (K := K)).mono fun n h A α => by
    rw [slice_coeff]
    split_ifs with e
    exacts [rfl, by rw [notMem_support_iff.1 e, h]]
theorem coeff_ne_zero_of_component {n : ℕ} {α : τ →₀ ℕ} (h : (composeLeft n A).coeff α ≠ 0) : A.coeff α ≠ 0 := fun e =>
  h (by rw [slice_coeff, if_neg (notMem_support_iff.2 e)])
theorem slice_weightedHomogeneous {M : Type} [AddCommMonoid M] {w : τ → M} {e : M} (h : A.IsWeightedHomogeneous w e) (n : ℕ) :
    (composeLeft n A).IsWeightedHomogeneous w e := fun _ a => h (coeff_ne_zero_of_component a)
theorem slice_isHomogeneous2 {e : ℕ} (h : A.IsHomogeneous e) (n : ℕ) : (composeLeft n A).IsHomogeneous e := slice_weightedHomogeneous h n
theorem eventually_slice_support (A : MvPolynomial τ (Germ hyperfilterNat K)) : ∀ᶠ n in hyperfilterNat, (composeLeft n A).support = A.support := by
  filter_upwards [eventually_slice_coeff (τ := τ) (K := K), (eventually_all_finset A.support).2 fun α h => eventually_out_ne_zero (mem_support_iff.1 h)]
    with n a b
  exact Finset.ext fun α => ⟨fun h => mem_support_iff.2 (coeff_ne_zero_of_component (mem_support_iff.1 h)),
    fun h => mem_support_iff.2 ((a A α).trans_ne (b α h))⟩
theorem eventually_slice_totalDegree (A : MvPolynomial τ (Germ hyperfilterNat K)) : ∀ᶠ n in hyperfilterNat, (composeLeft n A).totalDegree = A.totalDegree :=
  (eventually_slice_support A).mono fun _ h => by rw [totalDegree, h, totalDegree]
theorem isHomogeneous_of_slice {e : ℕ} (h : ∀ᶠ n in hyperfilterNat, (composeLeft n A).IsHomogeneous e) : A.IsHomogeneous e :=
  (h.and (eventually_slice_support A)).exists.elim fun _ a _ b => a.1 (mem_support_iff.1 (a.2.ge (mem_support_iff.2 b)))
theorem eq_iff_eventually_slice : A = B ↔ ∀ᶠ n in hyperfilterNat, composeLeft n A = composeLeft n B := ⟨fun h => h ▸ .of_forall fun _ => rfl, fun h =>
  MvPolynomial.ext _ _ fun α => germ_eq_iff_eventually.2 ((h.and eventually_slice_coeff).mono fun _ a => by rw [← a.2, ← a.2, a.1])⟩
theorem slice_zero2 (n : ℕ) : composeLeft n (0 : MvPolynomial τ (Germ hyperfilterNat K)) = 0 := by simp [composeLeft]
theorem eventually_slice_ne_zero (h : A ≠ 0) : ∀ᶠ n in hyperfilterNat, composeLeft n A ≠ 0 := eventually_not_of_not fun e => h (eq_iff_eventually_slice.2 (e.mono fun n a => a.trans (slice_zero2 n).symm))
theorem eventually_slice_coord (h : CoordDual A) : ∀ᶠ n in hyperfilterNat, CoordDual (composeLeft n A) :=
  (eventually_slice_ne_zero h.1).mono fun n a => (CoordDual.of_homogeneous_ne_zero (slice_isHomogeneous2 h.2 n) a).1
theorem slice_map_coe (P : MvPolynomial τ (ℕ → K)) : ∀ᶠ n in hyperfilterNat, composeLeft n (map (germRingHom4 K) P) = map (Pi.evalRingHom (fun _ => K) n) P := by
  filter_upwards [eventually_slice_coeff (τ := τ) (K := K), (eventually_all_finset P.support).2 fun α _ => eventually_out_coe (P.coeff α),
    eventually_rep_zero (K := K)] with n a b c
  ext α
  rw [a, coeff_map, coeff_map]
  by_cases e : α ∈ P.support
  exacts [b α e, by rw [notMem_support_iff.1 e, map_zero, c, map_zero]]
theorem exists_lift_poly (A : MvPolynomial τ (Germ hyperfilterNat K)) : ∃ P, map (germRingHom4 K) P = A := map_surjective _ Quot.mk_surjective A
theorem slice_const (P : MvPolynomial τ K) : ∀ᶠ n in hyperfilterNat, composeLeft n (map ((germRingHom4 K).comp (Pi.constRingHom ℕ K)) P) = P :=
  (slice_map_coe (map (Pi.constRingHom ℕ K) P)).mono fun _ h => by rw [← map_map, h, map_map]; exact map_id P
theorem slice_bind [Finite τ] (F : τ → MvPolynomial τ' (Germ hyperfilterNat K)) (A : MvPolynomial τ (Germ hyperfilterNat K)) :
    ∀ᶠ n in hyperfilterNat, composeLeft n (bind₁ F A) = bind₁ (fun i => composeLeft n (F i)) (composeLeft n A) := by
  obtain ⟨A, rfl⟩ := exists_lift_poly A
  choose G e using fun i => exists_lift_poly (F i)
  obtain rfl := _root_.funext e
  filter_upwards [slice_map_coe A, slice_map_coe (bind₁ G A), eventually_all.2 fun i => slice_map_coe (G i)] with n a b c
  rw [← map_bind₁, a, b, map_bind₁, _root_.funext c]
theorem eventually_component_add (A B : MvPolynomial τ (Germ hyperfilterNat K)) : ∀ᶠ n in hyperfilterNat, composeLeft n (A + B) = composeLeft n A + composeLeft n B := by
  obtain ⟨A, rfl⟩ := exists_lift_poly A
  obtain ⟨B, rfl⟩ := exists_lift_poly B
  filter_upwards [slice_map_coe A, slice_map_coe B, slice_map_coe (A + B)] with n a b c
  rw [← map_add, a, b, c, map_add]
theorem slice_mul (A B : MvPolynomial τ (Germ hyperfilterNat K)) : ∀ᶠ n in hyperfilterNat, composeLeft n (A * B) = composeLeft n A * composeLeft n B := by
  obtain ⟨A, rfl⟩ := exists_lift_poly A
  obtain ⟨B, rfl⟩ := exists_lift_poly B
  filter_upwards [slice_map_coe A, slice_map_coe B, slice_map_coe (A * B)] with n a b c
  rw [← map_mul, a, b, c, map_mul]
theorem slice_C (c : Germ hyperfilterNat K) : ∀ᶠ n in hyperfilterNat, composeLeft n (C c : MvPolynomial τ _) = C (germRep c n) :=
  (slice_map_coe (C (germRep c) : MvPolynomial τ _)).mono fun _ h => by
    rw [map_C, map_C, show germRingHom4 K (germRep c) = c from out_coe_eq c] at h; exact h
theorem slice_X (i : τ) : ∀ᶠ n in hyperfilterNat, composeLeft n (X i : MvPolynomial τ (Germ hyperfilterNat K)) = X i :=
  (slice_map_coe (X i : MvPolynomial τ (ℕ → K))).mono fun _ h => by rwa [map_X, map_X] at h
theorem slice_pderiv (i : τ) (A : MvPolynomial τ (Germ hyperfilterNat K)) : ∀ᶠ n in hyperfilterNat, composeLeft n (pderiv i A) = pderiv i (composeLeft n A) := by
  obtain ⟨A, rfl⟩ := exists_lift_poly A
  filter_upwards [slice_map_coe A, slice_map_coe (pderiv i A)] with n a b
  rw [pderiv_map, a, b, pderiv_map]
theorem slice_eval (y : τ → Germ hyperfilterNat K) (A : MvPolynomial τ (Germ hyperfilterNat K)) :
    ∀ᶠ n in hyperfilterNat, germRep (eval y A) n = eval (germFamilyRep n y) (composeLeft n A) := by
  obtain ⟨A, rfl⟩ := exists_lift_poly A
  filter_upwards [slice_map_coe A, eventually_out_of_eq (a := eval y (map (germRingHom4 K) A)) (f := eval (fun i => germRep (y i)) A) (by
    refine Eq.trans ?_ (eval₂_comp (germRingHom4 K) (fun i => germRep (y i)) A).symm
    rw [eval_map]
    exact congrArg (eval₂ _ · A) (_root_.funext fun i => (out_coe_eq (y i)).symm))] with n a b
  rw [a, b, eval_map]
  exact eval₂_comp (Pi.evalRingHom (fun _ => K) n) _ A
theorem eval_eq_zero_iff_eventually2 {y : τ → Germ hyperfilterNat K} : eval y A = 0 ↔ ∀ᶠ n in hyperfilterNat, eval (germFamilyRep n y) (composeLeft n A) = 0 :=
  eq_zero_iff_eventually.trans (eventually_congr ((slice_eval y A).mono fun _ h => by rw [h]))

variable [Finite τ]
theorem exists_slice_eq (P : ℕ → MvPolynomial τ K) {b : ℕ} (h : ∀ᶠ n in hyperfilterNat, (P n).totalDegree ≤ b) :
    ∃ A, ∀ᶠ n in hyperfilterNat, composeLeft n A = P n := by
  classical
  refine ⟨_, ((slice_map_coe (∑ α ∈ (Finsupp.finite_of_degree_le (σ := τ) b).toFinset,
    monomial α fun n => (P n).coeff α)).and h).mono fun n a => a.1.trans (MvPolynomial.ext _ _ fun α => ?_)⟩
  simp only [coeff_map, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with e
  · rfl
  · exact (map_zero _).trans (notMem_support_iff.1 fun q => e ((Set.Finite.mem_toFinset _).2
      ((le_totalDegree q).trans a.2))).symm
theorem dvd_iff_eventually : A ∣ B ↔ ∀ᶠ n in hyperfilterNat, composeLeft n A ∣ composeLeft n B := by
  refine ⟨fun ⟨c, h⟩ => (slice_mul A c).mono fun n a => ⟨_, h ▸ a⟩, fun h => ?_⟩
  rcases eq_or_ne B 0 with rfl | b
  · exact dvd_zero A
  obtain ⟨c, hc⟩ := h.choice
  obtain ⟨c', e⟩ := exists_slice_eq c (b := B.totalDegree) (by
    filter_upwards [hc, eventually_slice_ne_zero b, eventually_slice_totalDegree B] with n x y z
    exact z ▸ totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ x.symm) y)
  exact ⟨c', eq_iff_eventually_slice.2 (by filter_upwards [hc, e, slice_mul A c'] with n x y z using by rw [z, y, x])⟩
theorem isUnit_iff_eventually : IsUnit A ↔ ∀ᶠ n in hyperfilterNat, IsUnit (composeLeft n A) := by
  rw [isUnit_iff_dvd_one, dvd_iff_eventually]
  exact eventually_congr ((slice_const (1 : MvPolynomial τ K)).mono fun _ h => by
    rw [map_one] at h; rw [h, isUnit_iff_dvd_one])
theorem prime_iff_eventually : Prime A ↔ ∀ᶠ n in hyperfilterNat, Prime (composeLeft n A) := by
  simp only [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨fun h => ?_, fun h => ⟨fun u => ((isUnit_iff_eventually.1 u).and h).exists.elim fun _ a => a.2.not_isUnit a.1,
    fun b c e => ?_⟩⟩
  · filter_upwards [eventually_not_of_not (mt isUnit_iff_eventually.2 h.not_isUnit), eventually_forall_of_forall_seq (p := fun n (x : _ × _) => composeLeft n A = x.1 * x.2 →
      IsUnit x.1 ∨ IsUnit x.2) fun x => by
        by_cases e : ∀ᶠ n in hyperfilterNat, composeLeft n A = (x n).1 * (x n).2
        · obtain ⟨b, hb⟩ := exists_slice_eq (fun n => (x n).1) (b := A.totalDegree) (by
            filter_upwards [e, eventually_slice_ne_zero h.ne_zero, eventually_slice_totalDegree A] with n x y z
            exact z ▸ totalDegree_le_of_dvd_of_isDomain (Dvd.intro _ x.symm) y)
          obtain ⟨c, hc⟩ := exists_slice_eq (fun n => (x n).2) (b := A.totalDegree) (by
            filter_upwards [e, eventually_slice_ne_zero h.ne_zero, eventually_slice_totalDegree A] with n x y z
            exact z ▸ totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ x.symm) y)
          rcases h.isUnit_or_isUnit (eq_iff_eventually_slice.2 (by
            filter_upwards [e, hb, hc, slice_mul b c] with n x y z w using by rw [w, y, z, x])) with u | u
          exacts [((isUnit_iff_eventually.1 u).and hb).mono fun _ a _ => .inl (a.2 ▸ a.1),
            ((isUnit_iff_eventually.1 u).and hc).mono fun _ a _ => .inr (a.2 ▸ a.1)]
        · exact (eventually_not_of_not e).mono fun _ a b => (a b).elim] with n a b
    exact ⟨a, fun x y => b (x, y)⟩
  · exact (Ultrafilter.eventually_or.1 ((h.and (slice_mul b c)).mono fun _ a => a.1.isUnit_or_isUnit (e ▸ a.2))).imp
      isUnit_iff_eventually.2 isUnit_iff_eventually.2

theorem transfer [IsAlgClosed K] {Z : Set (MvPolynomial τ K)} {H : MvPolynomial τ K}
    (h : ∀ y, (∀ G ∈ Z, eval y G = 0) → eval y H = 0) {L : Type} [Field L] [Algebra K L] (y : τ → L)
    (hy : ∀ G ∈ Z, aeval y G = 0) : aeval y H = 0 := by
  obtain ⟨n, hn⟩ : H ∈ (Ideal.span Z).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff]
    exact fun x hx => h x fun G e => hx G (Ideal.subset_span e)
  exact eq_zero_of_pow_eq_zero ((map_pow _ _ _).symm.trans
    ((Ideal.span_le (I := RingHom.ker (aeval y : MvPolynomial τ K →ₐ[K] L))).2 hy hn))

end
end SupplementaryConditions.TraceForms
