import PCurvature.ZeroEstimate.Exponents.LocalExponents

noncomputable section
namespace PCurvatureTheory.Zero.Expo
open Polynomial Matrix Finset
open scoped PowerSeries

variable {κ ι : Type} [Field κ] [Fintype ι] [DecidableEq ι]
  {q l f g : κ[X]} {G : ℕ → Matrix ι ι κ[X]} {Y : Matrix ι ι κ[X]} {p d N B M D i j : ℕ} {s : Option κ} {r r' : κ}

theorem dvd_of_unit (h : g.coeff 0 ≠ 0) (e : X ^ M ∣ g * f) : X ^ M ∣ f :=
  prime_X.pow_dvd_of_dvd_mul_left M (mt X_dvd_iff.1 h) e

theorem dvd_of_degree (h : g ≠ 0) (e : X ^ N ∣ g * f) (le : g.natDegree + M ≤ N) : X ^ M ∣ f := by
  obtain ⟨u, e', hu⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g h 0
  generalize g.rootMultiplicity 0 = k at e'
  rw [map_zero, sub_zero] at e' hu
  have : k ≤ g.natDegree := by simpa using natDegree_le_of_dvd ⟨u, e'⟩ h
  refine dvd_of_unit (mt X_dvd_iff.2 hu) ((mul_dvd_mul_iff_left (pow_ne_zero k X_ne_zero)).1 ?_)
  rw [← pow_add, ← mul_assoc, ← e']
  exact (pow_dvd_pow _ (by omega)).trans e

def Res (q : κ[X]) (s : Option κ) (i : ℕ) (l : κ[X]) (r : κ) : Prop := Van s (i * ord s q + 1) (par s ^ i * l - C r * q ^ i)

theorem van_C_mul : Van s (i * ord s q) (C r * q ^ i) := by simpa using (van_ord s (C r)).mul (van_pow s q i)

theorem Res.van (h : Res q s i l r) : Van s (i * ord s q) (par s ^ i * l) := by
  simpa using (Van.mono h (le_add_of_nonneg_right zero_le_one)).add (van_C_mul (r := r))

theorem Res.mul (h : Res q s i l r) (h' : Res q s j f r') : Res q s (i + j) (l * f) (r * r') := by
  unfold Res
  convert (Van.mul h h'.van).add (((van_C_mul (q := q) (i := i) (r := r)).mul h').mono (by omega)) using 1 <;> simp <;> ring

theorem le_of_van {n : ℤ} (h : Van s n (par s ^ i * l)) (l0 : l ≠ 0) : n ≤ i * sgn s + ord s l := by
  have : par s ≠ 0 := X_sub_C_ne_zero _
  simpa [Van, this, l0, ord_mul, ord_pow, ord_par] using h

theorem Res.eq_zero (h : Res q none i l r) (hi : 0 < i) (q0 : q ≠ 0) (split : q.Splits)
    (van : ∀ t, q.IsRoot t → l ≠ 0 → i * ord (some t) q ≤ ord (some t) l) : l = 0 := by
  classical
  by_contra l0
  have a := natDegree_le_of_dvd ((split.pow i).dvd_of_roots_le_roots (pow_ne_zero i q0) (Multiset.le_iff_count.2 fun t => by
    rw [roots_pow, Multiset.count_nsmul, count_roots, count_roots l]
    by_cases c : q.IsRoot t
    · exact Int.ofNat_le.1 (van t c l0)
    · simp [rootMultiplicity_eq_zero c])) l0
  have b := le_of_van h.van l0
  simp only [ord, sgn, Option.elim, natDegree_pow] at a b
  linarith

def residues (q : κ[X]) (p M : ℕ) : AddSubmonoid (Option κ → ℕ) where
  carrier := {n | ∃ (l : ℕ → κ[X]) (φ : κ[X]), φ.coeff 0 ≠ 0 ∧ ∀ i ≤ p, X ^ M ∣ φ * l i - q ^ i * hasseDeriv i φ ∧
    ∀ s, (∀ t ∈ s, q.IsRoot t) → Res q s i (l i) ((n s).choose i)}
  zero_mem' := ⟨Pi.single 0 1, 1, by simp, fun i _ => by cases i <;> simp [Res, van_zero, hasseDeriv_apply_one]⟩
  add_mem' := by
    rintro n n' ⟨l, φ, h0, h⟩ ⟨l', φ', h0', h'⟩
    refine ⟨fun i => ∑ k ∈ antidiagonal i, l k.1 * l' k.2, φ * φ', by simp [h0, h0'], fun i hi => ?_⟩
    simp only [Res, Pi.add_apply, Nat.add_choose_eq, Nat.cast_sum, Nat.cast_mul, map_sum, hasseDeriv_mul, Finset.mul_sum, Finset.sum_mul,
      ← sum_sub_distrib]
    refine ⟨dvd_sum fun ⟨a, b⟩ hk => ?_, fun s hs => .sum fun ⟨a, b⟩ hk => ?_⟩ <;> obtain rfl : a + b = i := by simpa using hk
    · convert dvd_add ((h a (by omega)).1.mul_right (φ' * l' b)) ((h' b (by omega)).1.mul_left (q ^ a * hasseDeriv a φ)) using 1; ring
    · exact ((h a (by omega)).2 s hs).mul ((h' b (by omega)).2 s hs)

theorem root_mem_residues [DecidableEq κ] (q0 : q.coeff 0 ≠ 0) {t : κ} (h : q.IsRoot t) :
    (fun s => s.elim 1 fun s => if s = t then 1 else 0) ∈ residues q p M := by
  obtain ⟨f, rfl⟩ := dvd_iff_isRoot.2 h
  have f0 : f ≠ 0 := by rintro rfl; simp at q0
  refine ⟨fun | 0 => 1 | 1 => f | _ => 0, X - C t, left_ne_zero_of_mul (by rwa [mul_coeff_zero] at q0), ?_⟩
  rintro (_ | _ | i) -
  · simp [Res, van_zero]
  · refine ⟨by simp, ?_⟩
    rintro (_ | s) -
    · unfold Res
      convert (van_ord none (C t)).mul (van_ord none f) using 1
      · rw [ord_mul (X_sub_C_ne_zero t) f0]; simp [ord]
      · simp [par]; ring
    · by_cases c : s = t
      · simp [Res, c, par, van_zero]
      · simp [Res, c, par, Van, ord_mul (X_sub_C_ne_zero _) f0]
        simp [ord, rootMultiplicity_X_sub_C, c, add_comm]
  · rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ (by simp)]
    refine ⟨by simp, fun s _ => ?_⟩
    rw [Nat.choose_eq_zero_of_lt (by cases s <;> grind)]
    simp [Res, van_zero]

variable [CharP κ p]

theorem residue_zero (hp : p.Prime) (q0 : q.coeff 0 ≠ 0) (split : q.Splits) (big : p * q.natDegree < M) {n : Option κ → ℕ}
    (h : n ∈ residues q p (M + p)) (hn : ∀ t, q.IsRoot t → p ^ 2 ∣ n t) : p ^ 2 ∣ n none := by
  have := Fact.mk hp
  obtain ⟨l, φ, φ0, h⟩ := h
  have hq : q ≠ 0 := by rintro rfl; simp at q0
  have le (i) (hi : i = 1 ∨ i = p) (t) (ht : q.IsRoot t) : l i ≠ 0 → i * ord (some t) q + 1 ≤ i * 1 + ord (some t) (l i) := by
    have : ((n t).choose i : κ) = 0 := by
      obtain ⟨k, e⟩ := hn t ht
      rw [CharP.cast_eq_zero_iff κ p, e, sq, mul_assoc]
      obtain rfl | rfl := hi
      · simp
      · simp [Choose.choose_modEq_choose_mod_mul_choose_div_nat.dvd_iff (dvd_refl i), hp.pos]
    exact le_of_van (s := some t) (by simpa [Res, this] using (h i (by have := hp.pos; omega)).2 t (by simpa using ht))
  have inf (i hi) := (h i hi).2 none (by simp)
  have l1 : l 1 = 0 := (inf 1 hp.pos).eq_zero one_pos hq split fun t ht l0 => by have := le 1 (.inl rfl) t ht l0; omega
  have a : X ^ (M + p) ∣ derivative φ := dvd_of_unit q0 (by simpa [l1] using (h 1 hp.pos).1)
  have b : X ^ M ∣ derivative (l p) := by
    have e : derivative (hasseDeriv p φ) = hasseDeriv p (derivative φ) := by
      simpa using congr($((hasseDeriv_comp (R := κ) 1 p).trans (by rw [Nat.choose_symm_add, add_comm]) |>.trans (hasseDeriv_comp p 1).symm) φ)
    refine dvd_of_unit φ0 ?_
    convert ((dvd_hasseDeriv (n := M) (i := 1) ((pow_dvd_pow _ (Nat.add_le_add_left hp.pos M)).trans (h p le_rfl).1)).add
      ((dvd_hasseDeriv a).mul_left (q ^ p))).sub (((pow_dvd_pow _ (M.le_add_right p)).trans a).mul_right (l p)) using 1
    simp [derivative_pow, e]
  have lp : l p = 0 := (inf p le_rfl).eq_zero hp.pos hq split fun t ht l0 => by
    have deg := le_of_van (inf p le_rfl).van l0
    simp only [ord, sgn, Option.elim] at deg
    have e := eq_zero_of_dvd_of_natDegree_lt b ((natDegree_derivative_le _).trans_lt ((Nat.sub_le _ _).trans_lt (by rw [natDegree_X_pow]; linarith)))
    obtain ⟨k, hk⟩ : (p : ℤ) ∣ ord (some t) (l p) := by
      simpa [e, theta, sgn, coeff_germ_ne_zero _ l0, CharP.intCast_eq_zero_iff κ p] using congr(($(theta_germ (some t) (l p))).coeff (ord (some t) (l p)))
    have := le p (.inr rfl) t ht l0
    rw [hk] at this ⊢
    exact mul_le_mul_of_nonneg_left (by by_contra! c; nlinarith [p.cast_nonneg (α := ℤ)]) p.cast_nonneg
  refine sq_dvd (κ := κ) hp fun i hi => eq_zero_of_van (s := none) (i := i) hq ?_
  have : l i = 0 := by obtain rfl | rfl := hi <;> assumption
  simpa only [Res, this, mul_zero] using inf i (by have := hp.pos; omega)

theorem residue_sum [DecidableEq κ] (hp : p.Prime) (q0 : q.coeff 0 ≠ 0) (split : q.Splits) (big : p * q.natDegree < M) {n : Option κ → ℕ}
    (h : n ∈ residues q p (M + p)) : (p : ℤ) ^ 2 ∣ n none - ∑ t ∈ q.roots.toFinset, (n t : ℤ) := by
  have hq : q ≠ 0 := by rintro rfl; simp at q0
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one.2 (pow_pos hp.pos 2)
  have := residue_zero hp q0 split big (add_mem h (nsmul_mem (sum_mem fun t (ht : t ∈ q.roots.toFinset) =>
    nsmul_mem (root_mem_residues q0 (isRoot_of_mem_roots (Multiset.mem_toFinset.1 ht))) (n t)) k)) fun t ht => ⟨n t, by simp [hq, ht.eq_zero, hk]; ring⟩
  obtain ⟨m, e⟩ := this
  simp at e
  zify at e hk
  exact ⟨m - ∑ t ∈ q.roots.toFinset, (n t : ℤ), by linear_combination e + (∑ t ∈ q.roots.toFinset, (n t : ℤ)) * hk⟩

omit [CharP κ p] in
theorem Reduced.eigen (H : Reduced q G Y p d) {u v : ι → κ[X]} (prim : ∑ a, v a * u a = 1) (deg : ∀ a, (u a).natDegree ≤ D)
    {c : ι → κ} {φ : κ[X]} (φ0 : φ.coeff 0 ≠ 0) (h : ∀ a, X ^ (M + p) ∣ (u ᵥ* Y) a - c a • φ) (big : 2 * D + p * d < M) (small : M + p ≤ p ^ 2)
    (hi : i ≤ p) : ∃ l, (∀ a, Expo.divided q G i u a = l * u a) ∧ X ^ M ∣ φ * l - q ^ i * hasseDeriv i φ := by
  have le := H.natDegree_le i deg
  have div := H.divided hi u
  generalize Expo.divided q G i u = w at *
  have z (a) : X ^ M ∣ ((φ • w - (q ^ i * hasseDeriv i φ) • u) ᵥ* Y) a := by
    convert ((((pow_dvd_pow X (by omega : M ≤ _)).trans (div a)).add ((dvd_hasseDeriv (i := i) ((pow_dvd_pow X (by omega)).trans (h a))).mul_left (q ^ i))).mul_left φ).sub
      (((pow_dvd_pow X (by omega)).trans (h a)).mul_left (q ^ i * hasseDeriv i φ)) using 1
    simp only [sub_vecMul, smul_vecMul, map_sub, map_smul]
    simp [smul_eq_C_mul]; ring
  have z (a) : X ^ M ∣ φ * w a - q ^ i * hasseDeriv i φ * u a := by
    have det : Y.det.coeff 0 = 1 := ((constantCoeff (R := κ)).map_det Y).trans ((congrArg det H.Y_zero).trans det_one)
    have : X ^ M ∣ (_ ᵥ* Y ᵥ* Y.adjugate) a := dvd_sum fun b _ => (z b).mul_right _
    rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one] at this
    exact dvd_of_unit (g := Y.det) (by simp [det]) this
  have e (a b) : w a * u b = w b * u a := by
    refine sub_eq_zero.1 (eq_zero_of_dvd_of_natDegree_lt (dvd_of_unit (M := M) φ0 ?_) ?_)
    · convert ((z a).mul_right (u b)).sub ((z b).mul_right (u a)) using 1; ring
    · refine (natDegree_sub_le_of_le (natDegree_mul_le_of_le (le a) (deg b)) (natDegree_mul_le_of_le (le b) (deg a))).trans_lt ?_
      simp; nlinarith
  refine ⟨∑ b, v b * w b, fun a => ?_, ?_⟩
  · rw [← one_mul (w a), ← prim, sum_mul, sum_mul]
    exact sum_congr rfl fun b _ => by linear_combination v b * e a b
  · simpa only [mul_sub, sum_sub_distrib, mul_left_comm (v _), ← Finset.mul_sum, prim, mul_one] using dvd_sum fun b (_ : b ∈ univ) => (z b).mul_left (v b)

def Lines (Y : Matrix ι ι κ[X]) (p D B : ℕ) : Prop :=
  ∀ (u : ι → κ[X]) (c : ι → κ) (φ : κ[X]), u ≠ 0 → (∀ a, (u a).natDegree ≤ D) → (∀ a, X ^ p ^ 2 ∣ (u ᵥ* Y) a - c a • φ) →
    ∃ (g : κ[X]) (w : ι → κ[X]), u = g • w ∧ ∀ a, (w a).natDegree ≤ B

theorem Reduced.lines (H : Reduced q G Y p d) (hp : p.Prime) (split : q.Splits) (E : ∀ s, (∀ t ∈ s, q.IsRoot t) → Exponents q G p N B s)
    (N0 : 0 < N) (small : N * D + (d + 1) * B + 3 * D + p * d + 2 * p < p ^ 2) : Lines Y p D ((d + 1) * B) := by
  classical
  intro u c φ u0 deg h
  obtain ⟨a, ha⟩ := Function.ne_iff.1 u0
  obtain ⟨w, e, prim⟩ := extract_gcd u ⟨a, mem_univ a⟩
  generalize univ.gcd u = g at e
  obtain rfl : u = g • w := funext fun a => e a (mem_univ a)
  obtain ⟨v, prim⟩ : ∃ v : ι → κ[X], ∑ a, v a * w a = 1 := by simpa [prim, eq_comm, mul_comm] using univ.gcd_eq_sum_mul w
  refine ⟨g, w, rfl, ?_⟩
  have g0 : g ≠ 0 := left_ne_zero_of_mul ha
  have gD : g.natDegree ≤ D := (natDegree_le_of_dvd (dvd_mul_right g _) ha).trans (deg a)
  have deg (a) : (w a).natDegree ≤ D := by
    by_cases c : w a = 0
    · simp [c]
    · exact (natDegree_le_of_dvd (dvd_mul_left _ g) (mul_ne_zero g0 c)).trans (deg a)
  have root (t) : ∃ a, (w a).eval t ≠ 0 := by
    by_contra! c
    simpa [eval_finsetSum, c] using congrArg (eval t) prim
  obtain ⟨φ, h⟩ : ∃ φ : κ[X], ∀ a, X ^ (2 * D + p * d + 1 + p + p) ∣ (w ᵥ* Y) a - c a • φ := by
    simp only [smul_vecMul, Pi.smul_apply, smul_eq_mul] at h
    by_cases! c0 : ∀ b, c b = 0
    · exact ⟨0, fun a => dvd_of_degree (N := p ^ 2) g0 (by simpa [c0] using h a) (by omega)⟩
    obtain ⟨b, hb⟩ := c0
    exact ⟨(c b)⁻¹ • (w ᵥ* Y) b, fun a => dvd_of_degree (N := p ^ 2) g0
      (by simpa [smul_sub, mul_sub, hb] using (h a).sub (dvd_smul_of_dvd (c a) (dvd_smul_of_dvd (c b)⁻¹ (h b)))) (by omega)⟩
  have φ0 : φ.coeff 0 ≠ 0 := fun e => (root 0).elim fun a ha => ha <| by
    rw [← coeff_zero_eq_eval_zero]
    simpa [H.coeff_zero, e] using X_pow_dvd_iff.1 (h a) 0 (by omega)
  choose! l eig hl using fun i => H.eigen (i := i) prim deg φ0 h (by omega) (by omega)
  obtain ⟨a, ha, top⟩ := ({a | w a ≠ 0} : Finset ι).exists_max_image (fun a => (w a).natDegree) ⟨a, by simpa using right_ne_zero_of_mul ha⟩
  have top (b) : (w b).natDegree ≤ (w a).natDegree := by by_cases c : w b = 0 <;> simp [c, top]
  choose! n c hc hn res using fun s hs => E s hs w (s.elim (-(w a).natDegree) 0)
    (fun b => .inr (by cases s <;> simp [ord, top])) (by
      cases s with
      | none => exact ⟨a, by simpa [Van, ord] using ha⟩
      | some t => simpa [van_some, dvd_iff_isRoot] using root t)
  have sum := residue_sum (M := 2 * D + p * d + 1) (n := n) hp H.q_zero split (by grw [H.q_le]; omega)
    ⟨l, φ, φ0, fun i hi => ⟨hl i hi, fun s hs => res s hs i hi _ (by simp [eig i hi, van_zero])⟩⟩
  have sing (t) (ht : t ∈ q.roots.toFinset) : ∀ a ∈ some t, q.IsRoot a := by simp at ht; simp [ht]
  have le : |c none - ∑ t ∈ q.roots.toFinset, c t| ≤ (d + 1) * B := by
    grw [abs_sub, abs_sum_le_sum_abs, hc none (by simp), sum_le_card_nsmul _ _ _ fun t ht => hc _ (sing t ht), nsmul_eq_mul,
      Multiset.toFinset_card_le, card_roots', H.q_le]
    linarith
  have dvd : (p : ℤ) ^ 2 ∣ N * (w a).natDegree + (c none - ∑ t ∈ q.roots.toFinset, c t) := by
    convert ((sum.mul_left N).add (dvd_sum fun t ht => hn _ (sing t ht))).sub (hn none (by simp)) using 1
    simp [ord_par, sgn, ← Finset.mul_sum]; ring
  refine fun b => (top b).trans (not_lt.1 fun lt => ?_)
  have a1 := Nat.le_mul_of_pos_left (w a).natDegree N0
  have a2 := Nat.mul_le_mul_left N (deg a)
  rw [abs_le] at le
  have := Int.le_of_dvd (by linarith) dvd
  linarith [Nat.zero_le (3 * D + p * d + 2 * p)]

end PCurvatureTheory.Zero.Expo
