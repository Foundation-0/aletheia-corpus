import ZilberPink.Siegel.AuxiliaryFunction.Defs

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.ScaleAuxiliaryFunction
open MvPolynomial

variable {σ L : Type} [Field L]

theorem mem_IC_iff_forall_valuationSubring {s : Set L} {a : L} : a ∈ IC s ↔ ∀ O : ValuationSubring L, (∀ x ∈ s, x ∈ O) → a ∈ O := by
  rw [IC, ← iInf_valuationSubring_superset, Subring.mem_iInf]
  exact ⟨fun h O hO => h ⟨O, hO⟩, fun h O => h O.1 O.2⟩

theorem mem_IC_range_iff_isIntegralElem {R : Type} [CommRing R] (j : R →+* L) {a : L} :
    a ∈ IC (Set.range j) ↔ j.IsIntegralElem a := by
  have e : Subring.closure (Set.range j) = j.range := by rw [← RingHom.coe_range, Subring.closure_eq]
  unfold IC; rw [e]
  have hc : (algebraMap j.range L).comp j.rangeRestrict = j := rfl
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨q, hq, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := j.rangeRestrict)
      ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ j.rangeRestrict_surjective p)) hp
    refine ⟨q, hm, ?_⟩
    rw [← hq, Polynomial.eval₂_map, hc] at h
    exact h
  · rintro ⟨p, hp, h⟩
    exact ⟨p.map j.rangeRestrict, hp.map _, by rw [Polynomial.eval₂_map, hc]; exact h⟩

theorem int_iff {R : Type} [CommRing R] (j : R →+* L) {a : L} :
    j.IsIntegralElem a ↔ ∀ O : ValuationSubring L, (∀ x, j x ∈ O) → a ∈ O := by
  rw [← mem_IC_range_iff_isIntegralElem, mem_IC_iff_forall_valuationSubring]; simp only [Set.forall_mem_range]

theorem mem_integralClosureInt {T : σ → L} {a : L} : a ∈ AZ T ↔ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → a ∈ O := by
  rw [AZ, mem_IC_iff_forall_valuationSubring]; simp only [Set.forall_mem_range]

theorem mem_integralClosureRat {T : σ → L} {a : L} :
    a ∈ IntegralClosureRat T ↔ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → (∀ q : ℚ, (q : L) ∈ O) → a ∈ O := by
  rw [IntegralClosureRat, mem_IC_iff_forall_valuationSubring]
  refine forall_congr' fun O => ⟨fun h h1 h2 => h ?_, fun h h1 => h (fun i => h1 _ (.inl ⟨i, rfl⟩)) fun q => h1 _ (.inr ⟨q, rfl⟩)⟩
  rintro x (⟨i, rfl⟩ | ⟨q, rfl⟩)
  exacts [h1 i, h2 q]

theorem mem_AQ_of_mem_AZ {T : σ → L} {a : L} (h : a ∈ AZ T) : a ∈ IntegralClosureRat T := mem_integralClosureRat.2 fun O h1 _ => mem_integralClosureInt.1 h O h1
theorem apply_mem_integralClosureInt (T : σ → L) (i : σ) : T i ∈ AZ T := mem_integralClosureInt.2 fun _ h => h i
theorem apply_mem_integralClosureRat (T : σ → L) (i : σ) : T i ∈ IntegralClosureRat T := mem_AQ_of_mem_AZ (apply_mem_integralClosureInt T i)
theorem ratCast_mem_integralClosureRat (T : σ → L) (q : ℚ) : (q : L) ∈ IntegralClosureRat T := mem_integralClosureRat.2 fun _ _ h => h q

theorem aeval_mem {S : Type} [SetLike S L] [SubringClass S L] (A : S) {x : σ → L} (hx : ∀ i, x i ∈ A)
    (f : MvPolynomial σ ℤ) : aeval x f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem A a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hx i)

@[simp] theorem jZ_eq_aeval (T : σ → L) (f : MvPolynomial σ ℤ) : intPolyEval T f = aeval T f := rfl

theorem mem_integralClosureInt_iff_isIntegralElem {T : σ → L} {a : L} : a ∈ AZ T ↔ (intPolyEval T).IsIntegralElem a := by
  rw [mem_integralClosureInt, int_iff]
  exact forall_congr' fun O => ⟨fun h h1 => h fun i => by simpa using h1 (X i), fun h h1 => h fun f => aeval_mem O h1 f⟩

theorem root_mem_O (O : ValuationSubring L) {p : Polynomial L} (hp : p.Monic) (hc : ∀ k, p.coeff k ∈ O) {a : L}
    (h : p.eval a = 0) : a ∈ O := by
  have : O.subtype.IsIntegralElem a := by
    obtain ⟨q, hq, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := O.subtype)
      ((Polynomial.lifts_iff_coeff_lifts p).2 fun k => ⟨⟨_, hc k⟩, rfl⟩) hp
    exact ⟨q, hm, by rw [← Polynomial.eval_map, hq, h]⟩
  exact (int_iff _).1 this O fun x => x.2

theorem root_mem_integralClosure {s : Set L} {p : Polynomial L} (hp : p.Monic) (hc : ∀ k, p.coeff k ∈ IC s) {a : L}
    (h : p.eval a = 0) : a ∈ IC s :=
  mem_IC_iff_forall_valuationSubring.2 fun O hO => root_mem_O O hp (fun k => mem_IC_iff_forall_valuationSubring.1 (hc k) O hO) h

theorem map_mem_integralClosureInt {T : σ → L} (g : L →+* L) (hg : ∀ i, g (T i) = T i) {a : L} (h : a ∈ AZ T) : g a ∈ AZ T :=
  mem_integralClosureInt.2 fun O h1 => ValuationSubring.mem_comap.1 <| mem_integralClosureInt.1 h (O.comap g) fun i =>
    ValuationSubring.mem_comap.2 (by rw [hg]; exact h1 i)

theorem map_mem_integralClosureRat {T : σ → L} (g : L →+* L) (hg : ∀ i, g (T i) = T i) {a : L} (h : a ∈ IntegralClosureRat T) : g a ∈ IntegralClosureRat T :=
  mem_integralClosureRat.2 fun O h1 h2 => ValuationSubring.mem_comap.1 <| mem_integralClosureRat.1 h (O.comap g)
    (fun i => ValuationSubring.mem_comap.2 (by rw [hg]; exact h1 i))
    fun q => ValuationSubring.mem_comap.2 (by rw [map_ratCast]; exact h2 q)

section val
variable {F : Type} [Field F] {A : Subring L} (φ : A →+* F) {a b : L}
theorem val_of (h : a ∈ A) : val φ a = φ ⟨a, h⟩ := dif_pos h
@[simp] theorem val_coe (x : A) : val φ (x : L) = φ x := dif_pos x.2
theorem val_add (ha : a ∈ A) (hb : b ∈ A) : val φ (a + b) = val φ a + val φ b := by
  rw [val_of φ ha, val_of φ hb, ← map_add]; exact val_of φ (add_mem ha hb)
theorem val_mul (ha : a ∈ A) (hb : b ∈ A) : val φ (a * b) = val φ a * val φ b := by
  rw [val_of φ ha, val_of φ hb, ← map_mul]; exact val_of φ (mul_mem ha hb)
theorem val_sub (ha : a ∈ A) (hb : b ∈ A) : val φ (a - b) = val φ a - val φ b := by
  rw [val_of φ ha, val_of φ hb, ← map_sub]; exact val_of φ (sub_mem ha hb)
theorem val_neg (ha : a ∈ A) : val φ (-a) = -val φ a := by
  rw [val_of φ ha, ← map_neg]; exact val_of φ (neg_mem ha)
theorem val_pow (ha : a ∈ A) (n : ℕ) : val φ (a ^ n) = val φ a ^ n := by
  rw [val_of φ ha, ← map_pow]; exact val_of φ (pow_mem ha n)
@[simp] theorem val_zero : val φ 0 = 0 := by rw [← map_zero φ]; exact val_of φ (zero_mem A)
@[simp] theorem val_one : val φ 1 = 1 := by rw [← map_one φ]; exact val_of φ (one_mem A)
@[simp] theorem val_intCast (n : ℤ) : val φ (n : L) = n := by
  rw [← map_intCast φ n]; exact val_of φ (intCast_mem A n)
@[simp] theorem val_natCast (n : ℕ) : val φ (n : L) = n := by
  rw [← map_natCast φ n]; exact val_of φ (natCast_mem A n)
theorem val_sum {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, f i ∈ A) :
    val φ (∑ i ∈ s, f i) = ∑ i ∈ s, val φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h' : ∀ k ∈ s, f k ∈ A := fun k hk => h k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, val_add φ (h i (Finset.mem_insert_self _ _)) (sum_mem h'), ih h']
theorem val_prod {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, f i ∈ A) :
    val φ (∏ i ∈ s, f i) = ∏ i ∈ s, val φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h' : ∀ k ∈ s, f k ∈ A := fun k hk => h k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, val_mul φ (h i (Finset.mem_insert_self _ _)) (prod_mem h'), ih h']
theorem val_aeval {x : σ → L} (hx : ∀ i, x i ∈ A) (f : MvPolynomial σ ℤ) :
    val φ (aeval x f) = aeval (fun i => val φ (x i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, val_add φ (aeval_mem A hx p) (aeval_mem A hx q), hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, aeval_X, aeval_X, val_mul φ (aeval_mem A hx p) (hx i), hp]
end val

theorem bd_mono {x B B' ρ : ℝ} {D D' : ℕ} (h0 : 0 ≤ x) (h : x ≤ B * ρ ^ D) (hρ : 1 ≤ ρ) (hD : D ≤ D') (hB : B ≤ B') :
    x ≤ B' * ρ ^ D' := by
  have hp : 0 < ρ ^ D := pow_pos (by linarith) D
  have hB0 : 0 ≤ B := by
    by_contra hn
    have := mul_neg_of_neg_of_pos (not_le.1 hn) hp
    linarith
  exact h.trans (mul_le_mul hB (pow_le_pow_right₀ hρ hD) hp.le (hB0.trans hB))

theorem bd_mul {x y : ℂ} {B B' ρ : ℝ} {D D' : ℕ} (h : ‖x‖ ≤ B * ρ ^ D) (h' : ‖y‖ ≤ B' * ρ ^ D') :
    ‖x * y‖ ≤ B * B' * ρ ^ (D + D') := by
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h)

namespace PS
variable {f g : MvPolynomial σ ℤ} {D D' : ℕ} {B B' : ℝ}
theorem mono (h : PS f D B) (hD : D ≤ D') (hB : B ≤ B') : PS f D' B' :=
  fun t ρ h1 h2 => bd_mono (norm_nonneg _) (h t ρ h1 h2) h1 hD hB
theorem nonneg (h : PS f D B) : 0 ≤ B := by
  have := (norm_nonneg _).trans (h 0 1 le_rfl (by simp)); simpa using this
theorem add (h : PS f D B) (h' : PS g D B') : PS (f + g) D (B + B') := fun t ρ h1 h2 => by
  rw [map_add, add_mul]; exact (norm_add_le _ _).trans (add_le_add (h t ρ h1 h2) (h' t ρ h1 h2))
theorem sub (h : PS f D B) (h' : PS g D B') : PS (f - g) D (B + B') := fun t ρ h1 h2 => by
  rw [map_sub, add_mul]; exact (norm_sub_le _ _).trans (add_le_add (h t ρ h1 h2) (h' t ρ h1 h2))
theorem mul (h : PS f D B) (h' : PS g D' B') : PS (f * g) (D + D') (B * B') := fun t ρ h1 h2 => by
  rw [map_mul]; exact bd_mul (h t ρ h1 h2) (h' t ρ h1 h2)
theorem X (i : σ) : PS (X i) 1 1 := fun t ρ _ h2 => by simpa using h2 i
theorem C (n : ℤ) : PS (C n : MvPolynomial σ ℤ) 0 |(n : ℝ)| := fun t ρ _ _ => by simp
theorem one : PS (1 : MvPolynomial σ ℤ) 0 1 := fun t ρ _ _ => by simp
theorem pow (h : PS f D B) (n : ℕ) : PS (f ^ n) (n * D) (B ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact ih.mul h
theorem sum {ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ s, PS (f i) D B) :
    PS (∑ i ∈ s, f i) D (s.card * B) := fun t ρ h1 h2 => by
  rw [map_sum, mul_assoc, ← nsmul_eq_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi => h i hi t ρ h1 h2)
theorem comp {τ : Type} {x : σ → MvPolynomial τ ℤ} {E : ℕ} {W : ℝ} (h : PS f D B) (hW : 1 ≤ W)
    (hx : ∀ i, PS (x i) E W) : PS (aeval x f) (E * D) (B * W ^ D) := fun t ρ h1 h2 => by
  have := h (fun i => aeval t (x i)) (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ h1))
    fun i => hx i t ρ h1 h2
  rw [mul_pow, ← pow_mul, ← mul_assoc, ← comp_aeval_apply] at this
  exact this
end PS

namespace HasPolyHouseBound
variable {T : σ → L} {a b : L} {D D' : ℕ} {B B' : ℝ}
theorem aq (h : HasPolyHouseBound T a D B) : a ∈ IntegralClosureRat T := mem_AQ_of_mem_AZ h.1
theorem mono (h : HasPolyHouseBound T a D B) (hD : D ≤ D') (hB : B ≤ B') : HasPolyHouseBound T a D' B' :=
  ⟨h.1, fun φ ρ h1 h2 => bd_mono (norm_nonneg _) (h.2 φ ρ h1 h2) h1 hD hB⟩
theorem add (h : HasPolyHouseBound T a D B) (h' : HasPolyHouseBound T b D B') : HasPolyHouseBound T (a + b) D (B + B') :=
  ⟨add_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [val_add φ h.aq h'.aq, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2))⟩
theorem sub (h : HasPolyHouseBound T a D B) (h' : HasPolyHouseBound T b D B') : HasPolyHouseBound T (a - b) D (B + B') :=
  ⟨sub_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [val_sub φ h.aq h'.aq, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2))⟩
theorem neg (h : HasPolyHouseBound T a D B) : HasPolyHouseBound T (-a) D B :=
  ⟨neg_mem h.1, fun φ ρ h1 h2 => by rw [val_neg φ h.aq, norm_neg]; exact h.2 φ ρ h1 h2⟩
theorem mul (h : HasPolyHouseBound T a D B) (h' : HasPolyHouseBound T b D' B') : HasPolyHouseBound T (a * b) (D + D') (B * B') :=
  ⟨mul_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [val_mul φ h.aq h'.aq]; exact bd_mul (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2)⟩
theorem one : HasPolyHouseBound T 1 0 1 := ⟨one_mem _, fun φ ρ _ _ => by simp⟩
theorem intCast (n : ℤ) : HasPolyHouseBound T (n : L) 0 |(n : ℝ)| := ⟨intCast_mem _ n, fun φ ρ _ _ => by simp⟩
theorem natCast (n : ℕ) : HasPolyHouseBound T (n : L) 0 n := ⟨natCast_mem _ n, fun φ ρ _ _ => by simp⟩
theorem var (i : σ) : HasPolyHouseBound T (T i) 1 1 := ⟨apply_mem_integralClosureInt T i, fun φ ρ _ h2 => by simpa using h2 i⟩
theorem pow (h : HasPolyHouseBound T a D B) (n : ℕ) : HasPolyHouseBound T (a ^ n) (n * D) (B ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact ih.mul h
theorem sum {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, HasPolyHouseBound T (f i) D B) :
    HasPolyHouseBound T (∑ i ∈ s, f i) D (s.card * B) :=
  ⟨sum_mem fun i hi => (h i hi).1, fun φ ρ h1 h2 => by
    rw [val_sum φ s fun i hi => (h i hi).aq, mul_assoc, ← nsmul_eq_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2 φ ρ h1 h2)⟩
theorem prod {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, HasPolyHouseBound T (f i) D B) :
    HasPolyHouseBound T (∏ i ∈ s, f i) (s.card * D) (B ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ', Nat.succ_mul, add_comm]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
theorem comp {τ : Type} {f : MvPolynomial τ ℤ} {x : τ → L} {E : ℕ} {W : ℝ} (h : PS f D B) (hW : 1 ≤ W)
    (hx : ∀ i, HasPolyHouseBound T (x i) E W) : HasPolyHouseBound T (aeval x f) (E * D) (B * W ^ D) :=
  ⟨aeval_mem _ (fun i => (hx i).1) f, fun φ ρ h1 h2 => by
    have := h (fun i => val φ (x i)) (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ h1))
      fun i => (hx i).2 φ ρ h1 h2
    rw [mul_pow, ← pow_mul, ← mul_assoc] at this
    rw [val_aeval φ fun i => (hx i).aq]
    exact this⟩
theorem poly {f : MvPolynomial σ ℤ} (h : PS f D B) : HasPolyHouseBound T (aeval T f) D B := by
  simpa using comp h le_rfl (var (T := T))
theorem map (h : HasPolyHouseBound T a D B) (g : L →+* L) (hg : ∀ i, g (T i) = T i) : HasPolyHouseBound T (g a) D B := by
  refine ⟨map_mem_integralClosureInt g hg h.1, fun φ ρ h1 h2 => ?_⟩
  have e : ∀ b ∈ IntegralClosureRat T, val (φ.comp (g.restrict (IntegralClosureRat T) (IntegralClosureRat T) fun x hx => map_mem_integralClosureRat g hg hx)) b = val φ (g b) :=
    fun b hb => by rw [val_of _ hb, val_of _ (map_mem_integralClosureRat g hg hb)]; rfl
  rw [← e a h.aq]
  exact h.2 _ ρ h1 fun i => by rw [e _ (apply_mem_integralClosureRat T i), hg]; exact h2 i
end HasPolyHouseBound

section
variable [CharZero L] {T : σ → L}
theorem T_K0 (T : σ → L) (i : σ) : T i ∈ K0 T := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
theorem aut_T (g : L ≃ₐ[K0 T] L) (i : σ) : g (T i) = T i := g.commutes ⟨T i, T_K0 T i⟩
theorem HasPolyHouseBound.aut {a : L} {D : ℕ} {B : ℝ} (h : HasPolyHouseBound T a D B) (g : L ≃ₐ[K0 T] L) : HasPolyHouseBound T (g a) D B :=
  h.map (g : L →+* L) (aut_T g)
theorem jZ_injective (h : AlgebraicIndependent ℚ T) : Function.Injective (intPolyEval T) :=
  algebraicIndependent_iff_injective_aeval.1 (h.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int)
end

end SiegelZilberPink.ScaleAuxiliaryFunction
