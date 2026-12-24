/- Reading edition
Constructs nested subrings of a p-adically complete coordinate ring via power-series
parametrisations, proves unit and divisibility criteria, integrality of the domain, and
closure properties of their union.
-/

import P.PureShimura.A.AdicCompletenessAndPowerSeriesDivision

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.PowerSeriesFrobeniusLifts
open MvPowerSeries

theorem isUnit_natCast_of_coprime_adic {B : Type} [CommRing B] {z : B} (h : IsAdicComplete (Ideal.span {z}) B) {p m : ℕ} (hp : p.Prime) (d : z ∣ p)
    (c : ¬ p ∣ m) : IsUnit (m : B) := by
  obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 c)).intCast (R := B)
  rw [Int.cast_natCast, Int.cast_natCast] at e
  exact isUnit_of_mul_isUnit_right (isUnit_of_dvd_sub_unit h (x := b * m) isUnit_one (by rw [← e, sub_add_cancel_right, dvd_neg]; exact d.mul_left a))
variable {p : ℕ} {e : Loc p}
theorem not_isUnit_iff_p_dvd (wt : boundedFiberWitnesses) (c : e.W) : ¬ IsUnit c ↔ (p : e.W) ∣ c := by
  obtain ⟨-, h, q⟩ := (wt.2 p e).1
  rw [show (⟨e.ϖ.1, h⟩ : e.W) = p from Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm)] at q
  rw [← Ideal.mem_span_singleton, ← q]; rfl
theorem wt2 (wt : boundedFiberWitnesses) (c : e.W) (h : ¬ (p : e.W) ∣ c) : IsUnit c := not_not.1 (mt (not_isUnit_iff_p_dvd wt c).1 h)
variable (r : IsRegularCoweight e) {d j : ℕ} {y : r.O}
def jacobianDiscrProduct (d : ℕ) : r.O := p * r.τ⁻¹.1 ^ d
theorem upperUnit_add_mul_pow (d k : ℕ) : jacobianDiscrProduct r (d + k) * r.τ.1 ^ k = jacobianDiscrProduct r d := by
  rw [jacobianDiscrProduct, jacobianDiscrProduct, pow_add, mul_assoc, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
theorem up (d : ℕ) : jacobianDiscrProduct r d * r.τ.1 ^ d = p := by rw [jacobianDiscrProduct, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
theorem exceptionRateNNReal (d : ℕ) : ∃ θ : FormalCoordinateData 1 (FormalCoordinateData 1 e.W) →+* r.O, (∀ s F, θ (C s + X 0 * F) = r.ι s + jacobianDiscrProduct r d * θ F) ∧ r.A d = θ.range :=
  let ⟨θ, a, b, c⟩ := r.mem d; ⟨θ, fun s F => by rw [map_add, map_mul, b, ← a]; rfl, c⟩
theorem iota_mem (d : ℕ) (s) : r.ι s ∈ r.A d := let ⟨_, a, b⟩ := exceptionRateNNReal r d; b ▸ ⟨_, (a s 0).trans (by simp)⟩
theorem hFixed8 (d : ℕ) : jacobianDiscrProduct r d ∈ r.A d := let ⟨_, a, b⟩ := exceptionRateNNReal r d; b ▸ ⟨_, (a 0 1).trans (by simp)⟩
theorem tau_pow_mem (d k : ℕ) : r.τ.1 ^ k ∈ r.A d := pow_mem (r.scale2.2.2 ▸ iota_mem r d _) k
theorem outputMatrix (h : y ∈ r.A d) : ∃ s, ∃ y' ∈ r.A d, y = r.ι s + jacobianDiscrProduct r d * y' := by
  obtain ⟨θ, a, b⟩ := exceptionRateNNReal r d
  rw [b] at h ⊢
  obtain ⟨F, rfl⟩ := h
  obtain ⟨F', q⟩ := exists_eq_C_add_X_mul F
  exact ⟨_, _, ⟨F', rfl⟩, (congrArg θ q).trans (a _ _)⟩
theorem mem_of_self_similar_set (T : Set r.O) (h : ∀ y ∈ T, ∃ s, ∃ y' ∈ T, y = r.ι s + jacobianDiscrProduct r d * y') (m : y ∈ T) : y ∈ r.A d := by
  obtain ⟨θ, a, b⟩ := exceptionRateNNReal r d
  choose s n hn q using h
  let nextPoint : T → T := fun y => ⟨n y y.2, hn y y.2⟩
  let F : T → FormalCoordinateData 1 (FormalCoordinateData 1 e.W) := fun y m => s _ (nextPoint^[m 0] y).2
  have cf : ∀ y k, coeff (Finsupp.single 0 k) (F y) = s _ (nextPoint^[k] y).2 := fun y k =>
    congrArg (fun k => s _ (nextPoint^[k] y).2) (Finsupp.single_eq_same (a := (0 : Fin 1)) (b := k))
  have hFRec : ∀ y, F y = C (s _ y.2) + X 0 * F (nextPoint y) := fun y => MvPowerSeries.ext fun m => by
    rw [show m = Finsupp.single 0 (m 0) from Finsupp.unique_single m, cf]
    rcases m 0 with _ | k
    · simp
    · rw [shift, cf]; rfl
  exact b ▸ ⟨F ⟨y, m⟩, (sub_eq_zero.1 (eq_zero_of_infinitely_divisible r.of_boundedStrip.1.2 (fun y : T => y.1 - θ (F y)) (fun y => ⟨r.τ⁻¹.1 ^ d, nextPoint y, by
    have := q _ y.2
    rw [hFRec y, a]
    linear_combination (norm := (rw [jacobianDiscrProduct]; ring1)) this⟩) ⟨y, m⟩)).symm⟩
theorem mono : Monotone r.A := fun d d' l y => mem_of_self_similar_set r (r.A d) fun y h => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨s, y', a, b⟩ := outputMatrix r h
  exact ⟨s, _, mul_mem (tau_pow_mem r d k) a, by rw [← mul_assoc, upperUnit_add_mul_pow, b]⟩
include r in
theorem univ2 (hOrderAux : PowerSeriesLiftProperties) (B : Type) [CommRing B] {z : B} (h : IsAdicComplete (Ideal.span {z}) B) (f : FormalCoordinateData 1 e.W →+* B) :
    ∃ g : FormalCoordinateData 1 (FormalCoordinateData 1 e.W) →+* B, ∀ s F, g (C s + X 0 * F) = f s + z * g F := by
  have a := hOrderAux p 1 e.W e.frobeniusOnValuationRing e.v.hp.1 r.scale2.1.1 r.scale2.1.2.1
  obtain ⟨g, ⟨b, c⟩, -⟩ := (hOrderAux p 1 _ r.φ₁ e.v.hp.1 a.2.2.1 (a.2.1 _ r.scale2.1)).2.2.2.2.1 B _ h f (fun _ => z)
    fun _ => Ideal.mem_span_singleton_self z
  exact ⟨g, fun s F => by rw [map_add, map_mul, c, ← b]; rfl⟩
theorem exists_eq_of_mem_zero (hOrderAux : PowerSeriesLiftProperties) (h : y ∈ r.A 0) : ∃ s, y = r.ι s := by
  obtain ⟨θ, a, b⟩ := exceptionRateNNReal r 0
  obtain ⟨g, c⟩ := univ2 r hOrderAux _ (hOrderAux p 1 e.W e.frobeniusOnValuationRing e.v.hp.1 r.scale2.1.1 r.scale2.1.2.1).2.2.1.2 (RingHom.id _)
  obtain ⟨F, rfl⟩ := b.le h
  refine ⟨g F, sub_eq_zero.1 (eq_zero_of_infinitely_divisible r.of_boundedStrip.1.2 (fun F => θ F - r.ι (g F)) (fun F => ?_) F)⟩
  obtain ⟨F', q⟩ := exists_eq_C_add_X_mul F
  exact ⟨1, F', by rw [q, a, c, map_add, map_mul, map_natCast, jacobianDiscrProduct, RingHom.id_apply]; ring⟩
theorem isAdicComplete_span_upperUnit (d : ℕ) : IsAdicComplete (Ideal.span {(⟨jacobianDiscrProduct r d, hFixed8 r d⟩ : r.A d)}) (r.A d) where
  haus' x h := Subtype.ext (eq_zero_of_forall_pow_dvd3 r.of_boundedStrip.1.2 fun n => (pow_dvd_pow_of_dvd (Dvd.intro _ rfl : (p : r.O) ∣ jacobianDiscrProduct r d) n).trans (by
    simpa using map_dvd (r.A d).subtype ((smodEq_span_pow_iff_dvd n x 0).1 (h n))))
  toIsPrecomplete := by
    obtain ⟨θ, -, a, b⟩ := r.mem d
    letI := (θ.codRestrict (r.A d) fun F => b.ge ⟨F, rfl⟩).toAlgebra
    have sj : Function.Surjective (Algebra.linearMap (FormalCoordinateData 1 (FormalCoordinateData 1 e.W)) (r.A d)) := fun y => (b.le y.2).imp fun _ => Subtype.ext
    have := (IsPrecomplete.map_algebraMap_iff (S := r.A d)).2 ((AdicCompletion.of_surjective_iff (M := r.A d)
      (I := Ideal.span (Set.range (X : _ → FormalCoordinateData 1 (FormalCoordinateData 1 e.W))))).1 fun x => by
        obtain ⟨x, rfl⟩ := AdicCompletion.map_surjective _ sj x
        obtain ⟨x, rfl⟩ := AdicCompletion.of_surjective _ _ x
        exact ⟨_, rfl⟩)
    rwa [Set.range_unique, Ideal.map_span, Set.image_singleton, show algebraMap _ (r.A d) (X default) = ⟨jacobianDiscrProduct r d, hFixed8 r d⟩ from
      Subtype.ext a] at this
theorem baseSubmodule2 (h : ¬ (p : r.O) ∣ y) : IsUnit y := by
  obtain ⟨z, i, a, b⟩ := r.of_boundedStrip.2.2.1.exists_inv (mt Ideal.mem_span_singleton.1 h)
  exact isUnit_of_mul_isUnit_right (isUnit_of_dvd_sub_unit r.of_boundedStrip.1.2 (x := z * y) isUnit_one (by
    rw [← b, sub_add_cancel_left, dvd_neg]; exact Ideal.mem_span_singleton.1 a))
theorem nu2 (h : IsUnit y) : ¬ (p : r.O) ∣ y := fun d =>
  r.of_boundedStrip.2.2.1.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton.2 d) h)
theorem branchSelector (h : y ≠ 0) : ∃ a v, y = (p : r.O) ^ a * v ∧ ¬ (p : r.O) ∣ v :=
  ⟨_, FiniteMultiplicity.exists_eq_pow_mul_and_not_dvd (by_contra fun n => h (eq_zero_of_forall_pow_dvd3 r.of_boundedStrip.1.2 (FiniteMultiplicity.not_iff_forall.1 n)))⟩
theorem reg2 (h : y ≠ 0) : IsRegular y := let ⟨a, _, b, c⟩ := branchSelector r h; b ▸ (r.of_boundedStrip.1.1.pow a).mul (baseSubmodule2 r c).isRegular
theorem hermitianDomain2 : IsDomain r.O :=
  have : Nontrivial r.O := ⟨1, 0, fun q => nu2 r isUnit_one (q ▸ dvd_zero _)⟩
  have : NoZeroDivisors r.O := ⟨fun {a b} q => or_iff_not_imp_left.2 fun n => (reg2 r n).left (q.trans (mul_zero a).symm)⟩
  NoZeroDivisors.to_isDomain _
theorem charZero_of_field : CharZero r.O := charZero_of_inj_zero fun n q => by_contra fun n0 => by
  have := hermitianDomain2 r
  obtain ⟨k, m, c, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p e.v.hp.1.ne_one
  rw [Nat.cast_mul, Nat.cast_pow] at q
  exact ((r.of_boundedStrip.1.1.pow k).mul (isUnit_natCast_of_coprime_adic r.of_boundedStrip.1.2 e.v.hp.1 dvd_rfl c).isRegular).ne_zero q
theorem exists_pow_mul_sub_dvd (y : r.O) : ∃ j s, (p : r.O) ∣ r.τ.1 ^ j * y - r.ι s := by
  obtain ⟨j, f, q⟩ := IsLocalization.Away.surj (PowerSeries.X : PowerSeries (IsLocalRing.ResidueField e.W)) (r.ρ y)
  exact ⟨j, (r.res.2.2.2 _).1 ⟨f, q.symm.trans (by
    rw [map_mul, map_pow, r.res.2.2.1, ← HahnSeries.ofPowerSeries_X, mul_comm]; rfl)⟩⟩
theorem hom_isSaturated {s z} (h : r.ι s = p * z) : ∃ s', z = r.ι s' := by
  obtain ⟨s', rfl⟩ := r.of_boundedStrip.2.2.2 s ⟨z, h⟩
  exact ⟨s', (r.of_boundedStrip.1.1.left (by simpa only [map_mul, map_natCast] using h)).symm⟩
theorem modular_uniform_below_budget {v : FormalCoordinateData 1 e.W} (h : IsUnit v) (m : y ∈ r.A d) : ∃ w : (r.A d)ˣ, w.1.1 = r.ι v + jacobianDiscrProduct r d * y :=
  (isUnit_of_dvd_sub_unit (isAdicComplete_span_upperUnit r d) (x := ⟨_, add_mem (iota_mem r d v) (mul_mem (hFixed8 r d) m)⟩) (h.map (r.ι.codRestrict _ (iota_mem r d)))
    ⟨⟨y, m⟩, Subtype.ext (add_sub_cancel_left _ _)⟩).imp fun _ => congrArg Subtype.val
theorem exists_unit_pow_mul_of_not_dvd (wt : boundedFiberWitnesses) (m : y ∈ r.A d) (h : ¬ (p : r.O) ∣ y) : ∃ i, ∃ w : (r.A (d + i))ˣ, y = r.τ.1 ^ i * w.1.1 := by
  obtain ⟨s, z, a, rfl⟩ := outputMatrix r m
  obtain ⟨i, v, s', u, rfl⟩ := weierstrass_decomp_of_not_dvd (wt2 wt) (s := s) fun q => h (dvd_add (by simpa only [map_natCast] using map_dvd r.ι q)
    ((Dvd.intro _ rfl : (p : r.O) ∣ jacobianDiscrProduct r d).mul_right z))
  obtain ⟨w, q⟩ := modular_uniform_below_budget r u (add_mem (mul_mem (tau_pow_mem r (d + i) d) (iota_mem r _ s')) (mono r le_self_add a))
  refine ⟨i, w, ?_⟩
  rw [q, map_natCast, map_add, map_mul, map_mul, map_pow, map_natCast, ← r.scale2.2.2, ← up r d, ← upperUnit_add_mul_pow r d i]
  ring
def localizedUnion (B : ℕ → Subring r.O) (m : Monotone B) (t : ∀ d, r.A d ≤ B d) : Subring r.O where
  carrier := {y | ∃ d j, r.τ.1 ^ j * y ∈ B d}
  mul_mem' := fun ⟨d, j, a⟩ ⟨d', j', b⟩ => ⟨d + d', j + j', by
    rw [pow_add, mul_mul_mul_comm]; exact mul_mem (m le_self_add a) (m le_add_self b)⟩
  one_mem' := ⟨0, 0, by simp⟩
  add_mem' := fun {x y} ⟨d, j, a⟩ ⟨d', j', b⟩ => ⟨d + d', j + j', by
    rw [show r.τ.1 ^ (j + j') * (x + y) = r.τ.1 ^ j' * (r.τ.1 ^ j * x) + r.τ.1 ^ j * (r.τ.1 ^ j' * y) by ring]
    exact add_mem (mul_mem (t _ (tau_pow_mem r _ _)) (m le_self_add a)) (mul_mem (t _ (tau_pow_mem r _ _)) (m le_add_self b))⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := fun ⟨d, j, a⟩ => ⟨d, j, by rw [mul_neg]; exact neg_mem a⟩
def LevelVector : Subring r.O := localizedUnion r r.A (mono r) fun _ => le_rfl
theorem mem_levelRing_of_p_pow_mul (a : ℕ) (h : (p : r.O) ^ a * y ∈ LevelVector r) : y ∈ LevelVector r := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    obtain ⟨d, j, h⟩ := h
    obtain ⟨s, z, m, q⟩ := outputMatrix r h
    obtain ⟨s', t⟩ := hom_isSaturated r (s := s) (z := r.τ.1 ^ j * (p ^ a * y) - r.τ⁻¹.1 ^ d * z) (by
      linear_combination (norm := (rw [jacobianDiscrProduct]; ring1)) -q)
    refine ih ⟨d, d + j, ?_⟩
    rw [pow_add, mul_assoc, sub_eq_iff_eq_add.1 t, mul_add, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
    exact add_mem (mul_mem (tau_pow_mem r d d) (iota_mem r d _)) m
theorem levelRing_inv_mem (wt : boundedFiberWitnesses) (m : y ∈ LevelVector r) (h : IsUnit y) : ∃ w ∈ LevelVector r, w * y = 1 := by
  obtain ⟨d, j, m⟩ := m
  obtain ⟨i, w, q⟩ := exists_unit_pow_mul_of_not_dvd r wt m (nu2 r ((r.τ.isUnit.pow j).mul h))
  obtain ⟨z, t⟩ := h.exists_left_inv
  have : w⁻¹.1.1 * w.1.1 = 1 := congrArg Subtype.val w.inv_mul
  exact ⟨z, ⟨d + i, i, (show r.τ.1 ^ i * z = r.τ.1 ^ j * w⁻¹.1.1 by
    linear_combination -(z * w⁻¹.1.1) * q + r.τ.1 ^ j * w⁻¹.1.1 * t - r.τ.1 ^ i * z * this) ▸ mul_mem (tau_pow_mem r _ j) w⁻¹.1.2⟩, t⟩
theorem exists_levelVector_add_pow_mul (k : ℕ) (y : r.O) : ∃ y₀ ∈ LevelVector r, ∃ w, y = y₀ + p ^ k * w := by
  induction k with
  | zero => exact ⟨0, zero_mem _, y, by simp⟩
  | succ k ih =>
    obtain ⟨y₀, m, w, rfl⟩ := ih
    obtain ⟨j, s, z, q⟩ := exists_pow_mul_sub_dvd r w
    refine ⟨y₀ + p ^ k * (w - jacobianDiscrProduct r j * z), add_mem m (mul_mem (pow_mem (natCast_mem _ p) k) ⟨0, j, ?_⟩), r.τ⁻¹.1 ^ j * z, by
      rw [jacobianDiscrProduct]; ring⟩
    exact (show r.τ.1 ^ j * (w - jacobianDiscrProduct r j * z) = r.ι s by linear_combination q - z * up r j) ▸ iota_mem r 0 s
theorem mem_levelVector_of_eq_add_mul {α β : r.O} (a : α ∈ LevelVector r) (b : β ∈ LevelVector r ⊔ Subring.closure {y}) (q : y = α + p * β) : y ∈ LevelVector r := by
  obtain ⟨d₀, j, a⟩ := a
  let B : ℕ → Subring r.O := fun d => r.A d ⊔ Subring.closure {r.τ.1 ^ j * y}
  have hBMono : Monotone B := fun _ _ l => sup_le_sup_right (mono r l) _
  have hALeB : ∀ d, r.A d ≤ B d := fun _ => le_sup_left
  have hTauMem : ∀ d, r.τ.1 ^ j * y ∈ B d := fun _ => le_sup_right (α := Subring r.O) (Subring.subset_closure rfl)
  obtain ⟨d₁, J, b⟩ := (sup_le (c := localizedUnion r B hBMono hALeB) (fun _ ⟨d, i, h⟩ => ⟨d, i, hALeB d h⟩)
    (Subring.closure_le.2 (Set.singleton_subset_iff.2 ⟨0, j, hTauMem 0⟩))) b
  generalize hd : d₀ + d₁ + J = d
  let Z : Subring r.O := {
    carrier := {x | ∃ a ∈ r.A d, ∃ z ∈ B d, x = a + jacobianDiscrProduct r d * z}
    mul_mem' := by
      rintro _ _ ⟨a, m, z, n, rfl⟩ ⟨a', m', z', n', rfl⟩
      exact ⟨_, mul_mem m m', _, add_mem (add_mem (mul_mem (hALeB d m) n') (mul_mem n (hALeB d m')))
        (mul_mem (hALeB d (hFixed8 r d)) (mul_mem n n')), by ring⟩
    one_mem' := ⟨1, one_mem _, 0, zero_mem _, by simp⟩
    add_mem' := by
      rintro _ _ ⟨a, m, z, n, rfl⟩ ⟨a', m', z', n', rfl⟩
      exact ⟨_, add_mem m m', _, add_mem n n', by ring⟩
    zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
    neg_mem' := by
      rintro _ ⟨a, m, z, n, rfl⟩
      exact ⟨_, neg_mem m, _, neg_mem n, by ring⟩ }
  have le : B d ≤ Z := sup_le (fun x m => ⟨x, m, 0, zero_mem _, by simp⟩) (Subring.closure_le.2 (Set.singleton_subset_iff.2
    ⟨_, mono r (by omega) a, _, mul_mem (hALeB d (tau_pow_mem r d (d₀ + d₁ + j))) (hBMono (by omega) b), by
      have := up r d
      rw [← hd] at this ⊢
      linear_combination r.τ.1 ^ j * q - r.τ.1 ^ j * β * this⟩))
  refine ⟨d, j, mem_of_self_similar_set r (B d) (fun x m => ?_) (hTauMem d)⟩
  obtain ⟨a, k, z, n, rfl⟩ := le m
  obtain ⟨s, a', m', rfl⟩ := outputMatrix r k
  exact ⟨s, _, add_mem (hALeB d m') n, by ring⟩

end PureShimura2.LatticeModel.PowerSeriesFrobeniusLifts
