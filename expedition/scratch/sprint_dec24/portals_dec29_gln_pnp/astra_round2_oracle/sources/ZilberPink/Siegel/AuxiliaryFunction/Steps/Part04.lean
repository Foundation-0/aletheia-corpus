import ZilberPink.Siegel.AuxiliaryFunction.Steps.Part03
import ZilberPink.Siegel.AuxiliaryFunction.Statement

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.ScaleAuxiliaryFunction
open Polynomial

variable {K L Γ R : Type} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ] [CommRing R]

theorem over_holds : ValuationOverPrime := by
  intro R L _ _ j π hj hπ
  let A : Subring L :=
    { carrier := {a | ∃ x y, ¬ π ∣ y ∧ a * j y = j x}
      mul_mem' := by
        rintro a b ⟨x, y, h, e⟩ ⟨x', y', h', e'⟩
        exact ⟨x * x', y * y', fun d => (hπ.dvd_or_dvd d).elim h h', by rw [map_mul, map_mul, ← e, ← e']; ring⟩
      one_mem' := ⟨1, 1, hπ.not_dvd_one, by simp⟩
      add_mem' := by
        rintro a b ⟨x, y, h, e⟩ ⟨x', y', h', e'⟩
        exact ⟨x * y' + x' * y, y * y', fun d => (hπ.dvd_or_dvd d).elim h h', by
          rw [map_add, map_mul, map_mul, map_mul, ← e, ← e']; ring⟩
      zero_mem' := ⟨0, 1, hπ.not_dvd_one, by simp⟩
      neg_mem' := by
        rintro a ⟨x, y, h, e⟩
        exact ⟨-x, y, h, by rw [map_neg, ← e]; ring⟩ }
  have hA : ∀ x, j x ∈ A := fun x => ⟨x, 1, hπ.not_dvd_one, by simp⟩
  obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {(⟨j π, hA π⟩ : A)}) (by
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton']
    rintro ⟨⟨a, x, y, h, e⟩, ha⟩
    have ha' : a * j π = 1 := congrArg Subtype.val ha
    exact h ⟨x, hj (by rw [map_mul, ← e]; linear_combination (-j y) * ha')⟩)
  have hp : O.valuation (j π) < 1 := O.mem_nonunits_iff.1 (h2 ⟨_, Ideal.subset_span rfl, rfl⟩)
  refine ⟨O, fun x => ⟨h1 (hA x), fun h => ?_, ?_⟩⟩
  · by_contra hn
    have h0 : j x ≠ 0 := fun e => hn (by rw [hj (e.trans (map_zero j).symm)]; exact dvd_zero π)
    rcases O.mem_nonunits_iff_or.1 (O.mem_nonunits_iff.2 h) with e | e
    exacts [h0 e, e (h1 ⟨1, x, hn, by rw [inv_mul_cancel₀ h0, map_one]⟩)]
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (h1 (hA y)))) hp

structure Frac (K : Type) [Field K] [Algebra K L] (j : R →+* L) : Prop where
  inj : Function.Injective j
  mem : ∀ x, ∃ b : K, j x = algebraMap K L b
  frac : ∀ b : K, ∃ x y, y ≠ 0 ∧ algebraMap K L b * j y = j x

variable {j : R →+* L} {π : R} {O : ValuationSubring L}

theorem Over.le (h : Over j π O) (x : R) : O.valuation (j x) ≤ 1 := (O.valuation_le_one_iff _).2 (h x).1
theorem Over.unit (h : Over j π O) {x : R} (hx : ¬ π ∣ x) : O.valuation (j x) = 1 :=
  (h.le x).eq_or_lt.resolve_right fun l => hx ((h x).2.1 l)
theorem mem_of_mul {a w : L} (hw : O.valuation w = 1) (h : w * a ∈ O) : a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rwa [map_mul, hw, one_mul] at h
theorem Frac.ne (hF : Frac K j) {x : R} (h : x ≠ 0) : j x ≠ 0 := fun e => h (hF.inj (e.trans (map_zero j).symm))
theorem Frac.aut (hF : Frac K j) (g : L ≃ₐ[K] L) (x : R) : g (j x) = j x := by
  obtain ⟨b, hb⟩ := hF.mem x; rw [hb, g.commutes]
theorem Frac.int_aut (hF : Frac K j) (g : L ≃ₐ[K] L) {a : L} (h : j.IsIntegralElem a) : j.IsIntegralElem (g a) :=
  (int_iff j).2 fun O hO => ValuationSubring.mem_comap.1 <| (int_iff j).1 h (O.comap (g : L →+* L)) fun x =>
    ValuationSubring.mem_comap.2 (by rw [RingHom.coe_coe, hF.aut]; exact hO x)

section ufd
variable [IsDomain R] [UniqueFactorizationMonoid R]

theorem Frac.red (hF : Frac K j) (b : K) : ∃ x y, y ≠ 0 ∧ algebraMap K L b * j y = j x ∧
    ∀ (π : R) (O : ValuationSubring L), Prime π → Over j π O → algebraMap K L b ∈ O → ¬ π ∣ y := by
  obtain ⟨x, y, hy, e⟩ := hF.frac b
  obtain ⟨x, y, c, hr, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' x y hy
  have e' : algebraMap K L b * j y = j x := mul_left_cancel₀ (hF.ne (left_ne_zero_of_mul hy)) (by
    rw [map_mul, map_mul] at e; linear_combination e)
  refine ⟨x, y, right_ne_zero_of_mul hy, e', fun π O hπ hO hb d => hπ.not_isUnit (hr ((hO x).2.1 ?_) d)⟩
  rw [← e', map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hb)) ((hO y).2.2 d)

theorem Frac.mem_of (hF : Frac K j) {b : K} (h : ∀ π, Prime π → ∃ O, Over j π O ∧ algebraMap K L b ∈ O) :
    ∃ x, j x = algebraMap K L b := by
  obtain ⟨x, y, hy, e, hr⟩ := hF.red b
  have hu : IsUnit y := by
    by_contra hn
    obtain ⟨π, hπ, d⟩ := WfDvdMonoid.exists_irreducible_factor hn hy
    obtain ⟨O, hO, hb⟩ := h π hπ.prime
    exact hr π O hπ.prime hO hb d
  obtain ⟨y', hy'⟩ := hu.exists_right_inv
  exact ⟨x * y', by rw [map_mul, ← e, mul_assoc, ← map_mul, hy', map_one, mul_one]⟩

theorem Frac.mem_of_int (hF : Frac K j) {b : K} (h : j.IsIntegralElem (algebraMap K L b)) :
    ∃ x, j x = algebraMap K L b := hF.mem_of fun π hπ => by
  obtain ⟨O, hO⟩ := over_holds R L j π hF.inj hπ
  exact ⟨O, hO, (int_iff j).1 h O fun x => (hO x).1⟩

theorem Over.same (hF : Frac K j) (hπ : Prime π) (h : Over j π O) {O' : ValuationSubring L} (h' : Over j π O') {b : K}
    (hb : algebraMap K L b ∈ O) : algebraMap K L b ∈ O' := by
  obtain ⟨x, y, -, e, hr⟩ := hF.red b
  exact mem_of_mul (h'.unit (hr π O hπ h hb)) (by rw [mul_comm, e]; exact (h' x).1)

theorem Over.disc (hF : Frac K j) (hπ : Prime π) (h : Over j π O) (hn : ∀ n : ℕ, n ≠ 0 → ¬ π ∣ n) {q : K}
    (hq : j π = algebraMap K L q) : Disc O.valuation q := by
  have h0 : O.valuation (j π) ≠ 0 := O.valuation.ne_zero_iff.2 (hF.ne hπ.ne_zero)
  have key : ∀ x : R, x ≠ 0 → ∃ n : ℕ, O.valuation (j x) = O.valuation (j π) ^ n := fun x hx => by
    obtain ⟨n, a, ha, rfl⟩ := WfDvdMonoid.max_power_factor hx hπ.irreducible
    exact ⟨n, by rw [map_mul, map_mul, h.unit ha, mul_one, map_pow, map_pow]⟩
  refine ⟨fun e => hF.ne hπ.ne_zero (by rw [hq, e, map_zero]), hq ▸ (h π).2.2 dvd_rfl,
    fun n h0 => by rw [← map_natCast j, h.unit (hn n h0)], fun b hb => ?_⟩
  obtain ⟨x, y, hy, e⟩ := hF.frac b
  have hx : x ≠ 0 := by
    rintro rfl
    exact mul_ne_zero ((_root_.map_ne_zero _).2 hb) (hF.ne hy) (e.trans (map_zero j))
  obtain ⟨n, h1⟩ := key x hx
  obtain ⟨m, h2⟩ := key y hy
  refine ⟨n - m, ?_⟩
  rw [← hq, zpow_sub₀ h0, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ h0), ← h1, ← h2, ← e, map_mul]

theorem valuation_derivation_mul_le {v : Valuation L Γ} (δ : Derivation ℤ L L) {a b : L} (ha : v (δ a) ≤ v a) (hb : v (δ b) ≤ v b) :
    v (δ (a * b)) ≤ v (a * b) := by
  rw [δ.leibniz, smul_eq_mul, smul_eq_mul]
  refine v.map_add_le ?_ ?_ <;> rw [v.map_mul, v.map_mul]
  exacts [mul_le_mul' le_rfl hb, (mul_comm _ _).trans_le (mul_le_mul' ha le_rfl)]

theorem Over.log (hF : Frac K j) (hπ : Prime π) (h : Over j π O) (δ : Derivation ℤ L L) (h1 : ∀ x, δ (j x) ∈ O)
    (h2 : O.valuation (δ (j π)) ≤ O.valuation (j π)) (b : K) :
    O.valuation (δ (algebraMap K L b)) ≤ O.valuation (algebraMap K L b) := by
  have key : ∀ x : R, O.valuation (δ (j x)) ≤ O.valuation (j x) := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨n, a, ha, rfl⟩ := WfDvdMonoid.max_power_factor hx hπ.irreducible
    rw [map_mul j, map_pow]
    refine valuation_derivation_mul_le δ ?_ (by rw [h.unit ha]; exact (O.valuation_le_one_iff _).2 (h1 a))
    clear hx
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact valuation_derivation_mul_le δ ih h2
  obtain ⟨x, y, hy, e⟩ := hF.frac b
  have h0 : O.valuation (j y) ≠ 0 := O.valuation.ne_zero_iff.2 (hF.ne hy)
  rw [(eq_mul_inv_iff_mul_eq₀ (hF.ne hy)).2 e]
  refine valuation_derivation_mul_le δ (key x) ?_
  rw [δ.leibniz_inv, smul_eq_mul, map_mul, Valuation.map_neg, map_pow, map_inv₀, sq, mul_assoc]
  exact mul_le_of_le_one_right' ((mul_le_mul' le_rfl (key y)).trans_eq (inv_mul_cancel₀ h0))

theorem Over.log_lt (hF : Frac K j) (hπ : Prime π) (h : Over j π O) (δ : Derivation ℤ L L)
    (h1 : ∀ x, O.valuation (δ (j x)) < 1) (b : K) (hb : O.valuation (algebraMap K L b) ≤ 1) :
    O.valuation (δ (algebraMap K L b)) < 1 := by
  obtain ⟨x, y, -, e, hr⟩ := hF.red b
  have hu := h.unit (hr π O hπ h ((O.valuation_le_one_iff _).1 hb))
  have e' : j y * δ (algebraMap K L b) = δ (j x) - algebraMap K L b * δ (j y) := by
    rw [← e, δ.leibniz, smul_eq_mul, smul_eq_mul]; ring
  rw [← one_mul (O.valuation (δ _)), ← hu, ← map_mul, e', hu]
  exact O.valuation.map_sub_lt (h1 x) (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hb) (h1 y))
end ufd

theorem Frac.der (hF : Frac K j) (δ : Derivation ℤ L L) (h : ∀ x, ∃ y, δ (j x) = j y) (b : K) :
    ∃ c, δ (algebraMap K L b) = algebraMap K L c := by
  obtain ⟨x, y, hy, e⟩ := hF.frac b
  obtain ⟨x', hx'⟩ := h x
  obtain ⟨y', hy'⟩ := h y
  choose k hk using hF.mem
  refine ⟨(k x' - b * k y') / k y, ?_⟩
  rw [map_div₀, map_sub, map_mul, ← hk, ← hk, ← hk, ← hx', ← hy', eq_div_iff (hF.ne hy), ← e, δ.leibniz,
    smul_eq_mul, smul_eq_mul]
  ring

section closure
variable [IsAlgClosed L] [Algebra.IsAlgebraic K L]

theorem normalL : Normal K L := by
  haveI : IsAlgClosure K L := ⟨inferInstance, inferInstance⟩
  infer_instance

theorem lift_aut (E : IntermediateField K L) (ι : E →ₐ[K] L) : ∃ g : L ≃ₐ[K] L, ∀ a : E, g a = ι a := by
  haveI := normalL (K := K) (L := L)
  exact ⟨AlgEquiv.ofBijective (ι.liftNormal L) (AlgHom.normal_bijective K L L _), fun a => ι.liftNormal_commutes L a⟩

theorem coeff_mem (S : Subring L) {a : L} (h : ∀ g : L ≃ₐ[K] L, g a ∈ S) (i : ℕ) :
    algebraMap K L ((minpoly K a).coeff i) ∈ S := by
  haveI := normalL (K := K) (L := L)
  have hi : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have hm := (minpoly.monic hi).map (algebraMap K L)
  have := (IsAlgClosed.splits _).mem_lift_of_roots_mem_range hm S.subtype fun x hx => by
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' (x := x) hi.isAlgebraic (by
      rw [← eval_map_algebraMap]; exact (mem_roots hm.ne_zero).1 hx)
    exact ⟨⟨_, h g⟩, rfl⟩
  obtain ⟨y, hy⟩ := (lifts_iff_coeff_lifts _).1 this i
  rw [← coeff_map, ← hy]; exact y.2

theorem mem_of_coeff (O : ValuationSubring L) {a : L} (h : ∀ i, algebraMap K L ((minpoly K a).coeff i) ∈ O) : a ∈ O :=
  root_mem_O O ((minpoly.monic (Algebra.IsIntegral.isIntegral a)).map (algebraMap K L))
    (fun i => by rw [coeff_map]; exact h i) (by rw [eval_map_algebraMap, minpoly.aeval])

theorem Frac.int_of [IsDomain R] [UniqueFactorizationMonoid R] (hF : Frac K j) {a : L} (w : R) (n : ℕ)
    (hw : j.IsIntegralElem (j w ^ n * a))
    (h : ∀ π, Prime π → π ∣ w → ∃ O, Over j π O ∧ ∀ g : L ≃ₐ[K] L, g a ∈ O) : j.IsIntegralElem a := by
  refine (int_iff j).2 fun O' hO' => mem_of_coeff (K := K) O' fun i => ?_
  obtain ⟨x, hx⟩ := hF.mem_of (b := (minpoly K a).coeff i) fun π hπ => by
    by_cases d : π ∣ w
    · obtain ⟨O, hO, hg⟩ := h π hπ d
      exact ⟨O, hO, coeff_mem O.toSubring hg i⟩
    · obtain ⟨O, hO⟩ := over_holds R L j π hF.inj hπ
      refine ⟨O, hO, coeff_mem O.toSubring (fun g => ?_) i⟩
      have := (int_iff j).1 (hF.int_aut g hw) O fun x => (hO x).1
      rw [map_mul, map_pow, hF.aut] at this
      exact mem_of_mul (by rw [map_pow, hO.unit d, one_pow]) this
  rw [← hx]; exact hO' x

theorem Over.assoc {π' : R} (h : Over j π O) (hπ : Prime π) (hπ' : Prime π') (d : π' ∣ π) [IsDomain R] :
    Over j π' O := fun x => ⟨(h x).1, (h x).2.trans (hπ'.associated_of_dvd hπ d).dvd_iff_dvd_left.symm⟩
end closure

section approx
variable {E : Type} [Field E] [Algebra K E] {v : Valuation L Γ} {q : K}

theorem Disc.comap (h : Disc v q) (ι : E →ₐ[K] L) : Disc (v.comap (ι : E →+* L)) q :=
  ⟨h.ne, by simpa using h.lt, fun n hn => by simpa using h.nat n hn, fun b hb => by simpa using h.zp b hb⟩

theorem Disc.incomp {Γ' : Type} [LinearOrderedCommGroupWithZero Γ'] [Algebra.IsAlgebraic K L] {v' : Valuation L Γ'}
    (h : Disc v q) (h' : Disc v' q) (hi : ∀ a, v' a ≤ 1 → v a ≤ 1) {a : L} (ha : v a ≤ 1) : v' a ≤ 1 := by
  by_contra hn
  have h0 : a ≠ 0 := by rintro rfl; simp at hn
  have h1 : v' a⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 hn)
  have h2 := h'.pow_le (Algebra.IsIntegral.isIntegral _) h1 le_rfl
  set N := (minpoly K a⁻¹).natDegree
  have hz : algebraMap K L q ≠ 0 := (_root_.map_ne_zero _).2 h.ne
  have h3 := hi (a⁻¹ ^ N / algebraMap K L q) (by rw [map_div₀, map_pow]; exact div_le_one_of_le₀ h2 zero_le)
  have e : a⁻¹ ^ N / algebraMap K L q * a ^ N * algebraMap K L q = 1 := by rw [inv_pow]; field_simp
  have := congrArg v e
  rw [v.map_mul, v.map_mul, v.map_pow, v.map_one] at this
  exact (lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one' h3 (pow_le_one₀ zero_le ha))) h.lt).ne this

variable [FiniteDimensional K E]

theorem inv_shift (h : ∀ n : ℕ, n ≠ 0 → v n = 1) (a : E) : ∃ m : ℕ, ∀ σ : E →ₐ[K] L,
    (v (σ a) ≤ 1 → v (σ (a - m)⁻¹) = 1) ∧ (¬ v (σ a) ≤ 1 → v (σ (a - m)⁻¹) < 1) := by
  obtain ⟨m, hm⟩ := avoid (fun (σ : E →ₐ[K] L) m => v (σ a - m * 1) < 1) fun σ m m' => shift_uniq h v.map_one
  refine ⟨m, fun σ => ?_⟩
  simp only [map_inv₀, map_sub, map_natCast]
  refine ⟨fun l => inv_eq_one.2 (le_antisymm (v.map_sub_le l (v_nat_le v m)) (by simpa using not_lt.1 (hm σ))),
    fun l => ?_⟩
  rw [v.map_sub_eq_of_lt_left ((v_nat_le v m).trans_lt (not_le.1 l))]
  exact inv_lt_one_of_one_lt₀ (not_le.1 l)

theorem v_prod_lt {ι : Type} {s : Finset ι} {f : ι → Γ} (h : ∀ i ∈ s, f i ≤ 1) {k : ι} (hk : k ∈ s) (l : f k < 1) :
    ∏ i ∈ s, f i < 1 := by
  classical
  rw [← Finset.mul_prod_erase s f hk]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (Finset.prod_le_one' fun i hi => h i (Finset.mem_of_mem_erase hi))) l

theorem sep_set (h : ∀ n : ℕ, n ≠ 0 → v n = 1) (B B' : Finset (E →ₐ[K] L))
    (hs : ∀ ι ∈ B, ∀ ι' ∈ B', ∃ a, v (ι a) ≤ 1 ∧ ¬ v (ι' a) ≤ 1) :
    ∃ α : E, (∀ σ : E →ₐ[K] L, v (σ α) ≤ 1) ∧ (∀ ι ∈ B, v (ι α) = 1) ∧ ∀ ι ∈ B', v (ι α) < 1 := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | insert ι B _ ih =>
    obtain ⟨α, a1, a2, a3⟩ := ih fun i hi => hs i (Finset.mem_insert_of_mem hi)
    have : ∀ ι' : E →ₐ[K] L, ∃ s : E, (∀ σ : E →ₐ[K] L, v (σ s) ≤ 1) ∧ v (ι s) = 1 ∧ (ι' ∈ B' → v (ι' s) < 1) := by
      intro ι'
      by_cases hι' : ι' ∈ B'
      · obtain ⟨a, h1, h2⟩ := hs ι (Finset.mem_insert_self _ _) ι' hι'
        obtain ⟨m, hm⟩ := inv_shift (K := K) h a
        exact ⟨_, fun σ => (em _).elim (fun l => ((hm σ).1 l).le) fun l => ((hm σ).2 l).le, (hm ι).1 h1,
          fun _ => (hm ι').2 h2⟩
      · exact ⟨1, by simp, by simp, fun l => absurd l hι'⟩
    choose s s1 s2 s3 using this
    let x : E := ∏ i ∈ B', s i
    have hx : ∀ σ : E →ₐ[K] L, v (σ x) = ∏ i ∈ B', v (σ (s i)) := fun σ => by simp only [x, map_prod]
    have x1 : ∀ σ : E →ₐ[K] L, v (σ x) ≤ 1 := fun σ => (hx σ).trans_le (Finset.prod_le_one' fun i _ => s1 i σ)
    have x2 : v (ι x) = 1 := (hx ι).trans (Finset.prod_eq_one fun i _ => s2 i)
    have hm : ∀ (σ : E →ₐ[K] L) (m : ℕ), v (m * σ α) ≤ v (σ α) := fun σ m => by
      rw [v.map_mul]; exact mul_le_of_le_one_left' (v_nat_le v m)
    obtain ⟨m, hm'⟩ := avoid (fun (σ : E →ₐ[K] L) m => v (σ α) = 1 ∧ v (σ x - m * σ α) < 1)
      fun σ m m' l l' => shift_uniq h l.1 l.2 l'.2
    have e : ∀ σ : E →ₐ[K] L, σ (x - m * α) = σ x - m * σ α := fun σ => by rw [map_sub, map_mul, map_natCast]
    have b1 : ∀ σ : E →ₐ[K] L, v (σ (x - m * α)) ≤ 1 := fun σ => by
      rw [e]; exact v.map_sub_le (x1 σ) ((hm σ m).trans (a1 σ))
    have b2 : ∀ σ : E →ₐ[K] L, v (σ α) = 1 → v (σ (x - m * α)) = 1 := fun σ l =>
      (b1 σ).eq_or_lt.resolve_right fun l' => hm' σ ⟨l, e σ ▸ l'⟩
    refine ⟨x - m * α, b1, fun i hi => ?_, fun i hi => ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · rcases (a1 i).eq_or_lt with l | l
        · exact b2 i l
        · rw [e, v.map_sub_eq_of_lt_left (x2 ▸ (hm i m).trans_lt l), x2]
      · exact b2 i (a2 i hi)
    · rw [e]
      exact v.map_sub_lt ((hx i).trans_lt (v_prod_lt (fun k _ => s1 k i) hi (s3 i hi))) ((hm i m).trans_lt (a3 i hi))

theorem Disc.rat [CharZero K] [IsAlgClosed L] (h : Disc O.valuation q) {B : Finset (E →ₐ[K] L)} (hB : Sat O B)
    (M : ℕ) (f : E) (hf : ∀ σ : E →ₐ[K] L, σ f ∈ O) : ∃ b : K,
    O.valuation (∑ ι ∈ B, ι f - algebraMap K L b) ≤ O.valuation (algebraMap K L q) ^ M := by
  classical
  set v := O.valuation
  have ns : ∀ ι ι' : E →ₐ[K] L, (¬ ∃ a, v (ι a) ≤ 1 ∧ ¬ v (ι' a) ≤ 1) → ∀ a, ι a ∈ O ↔ ι' a ∈ O := fun ι ι' hn a => by
    have h1 : ∀ a, v (ι a) ≤ 1 → v (ι' a) ≤ 1 := fun a l => by_contra fun l' => hn ⟨a, l, l'⟩
    rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff]
    exact ⟨h1 a, (h.comap ι').incomp (h.comap ι) h1⟩
  obtain ⟨α, -, a2, a3⟩ := sep_set h.nat B Bᶜ fun ι hι ι' hι' => by_contra fun hn =>
    Finset.mem_compl.1 hι' (hB ι hι ι' (ns ι ι' hn))
  obtain ⟨β, -, b2, b3⟩ := sep_set h.nat Bᶜ B fun ι hι ι' hι' => by_contra fun hn =>
    Finset.mem_compl.1 hι (hB ι' hι' ι fun a => (ns ι ι' hn a).symm)
  set n := Module.finrank K E * (M + 1)
  have small : ∀ (σ : E →ₐ[K] L) (x y : E), v (σ x) < 1 → v (σ y) = 1 → x ^ n + y ^ n ≠ 0 ∧
      v (σ (x ^ n / (x ^ n + y ^ n))) ≤ v (algebraMap K L q) ^ M := fun σ x y hx hy => by
    have h1 : v (σ x) ^ Module.finrank K E ≤ v (algebraMap K L q) := by
      simpa using (h.comap σ).pow_le (Algebra.IsIntegral.isIntegral x) hx (minpoly.natDegree_le x)
    have h2 : v (σ x) ^ n ≤ v (algebraMap K L q) ^ (M + 1) := by rw [pow_mul]; exact pow_le_pow_left' h1 _
    have h3 : v (σ (x ^ n + y ^ n)) = 1 := by
      rw [map_add, v.map_add_eq_of_lt_right] <;> simp only [map_pow, hy, one_pow]
      exact h2.trans_lt (pow_lt_one₀ zero_le h.lt (by omega))
    refine ⟨fun e => by simp [e] at h3, ?_⟩
    rw [map_div₀, map_div₀, h3, div_one, map_pow, map_pow]
    exact h2.trans (pow_le_pow_of_le_one zero_le h.lt.le (by omega))
  refine ⟨Algebra.trace K E (α ^ n / (α ^ n + β ^ n) * f), ?_⟩
  rw [trace_eq_sum_embeddings L, ← Finset.sum_add_sum_compl B, ← sub_sub, ← Finset.sum_sub_distrib]
  refine v.map_sub_le (v.map_sum_le fun ι hι => ?_) (v.map_sum_le fun ι hι => ?_)
  · obtain ⟨h0, h1⟩ := small ι β α (b3 ι hι) (a2 ι hι)
    have e : f - α ^ n / (α ^ n + β ^ n) * f = β ^ n / (β ^ n + α ^ n) * f := by
      rw [add_comm (α ^ n)]; field_simp; ring
    rw [← map_sub, e, map_mul, map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hf ι))).trans h1
  · rw [map_mul, map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hf ι))).trans (small ι α β (a3 ι hι) (b2 ι hι)).2
end approx

end SiegelZilberPink.ScaleAuxiliaryFunction
