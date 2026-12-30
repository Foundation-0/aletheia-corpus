import PCurvature.Frobenius.Semistability.Minors
import PCurvature.Frobenius.Semistability.Orders
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Pi.Interval

namespace PCurvatureTheory.Frob.Stable
open Polynomial Matrix Filter
open scoped LaurentSeries

variable {R k ι κ : Type} [CommRing R] [IsDomain R] [Algebra.IsAlgebraic ℤ R] [Field k] [Fintype ι] [DecidableEq ι] [Fintype κ] {m b n d p : ℕ}

def Vanish (T : Framed k ι κ m b) (w : (Fin n → ι) → k[X]) (a : Option κ) (c : ℚ) : Prop :=
  ∀ J, Ord (c - ∑ i, (T.e a (J i) / m : ℚ)) (((fun I => loc (a.map T.pt) (w I)) ᵥ* tensor n (T.H a)) J)

def Semistable (T : Framed k ι κ m b) (n d : ℕ) : Prop :=
  ∀ w : (Fin n → ι) → k[X], w ≠ 0 → (∀ I, (w I).natDegree ≤ d) → ∀ c : Option κ → ℚ, (∀ a, Vanish T w a (c a)) → ∑ a, c a ≤ 0

variable {T T' : Framed k ι κ m b} {G : Matrix ι ι k[X]} {w : (Fin n → ι) → k[X]} {a : Option κ} {c : ℚ}

theorem ord_tensor {v : (Fin n → ι) → k⸨X⸩} {M : Matrix ι ι k⸨X⸩} (ε : ι → ℚ) (γ : ℚ) (hv : ∀ J, Ord (c - ∑ i, ε (J i)) (v J))
    (hM : ∀ i j, Ord (γ + ε i) (M i j)) (I) : Ord (c + n * γ) ((v ᵥ* tensor n M) I) := by
  simp only [vecMul, dotProduct, tensor, of_apply]
  exact .sum fun J _ => ((hv J).mul (.prod (s := .univ) fun i _ => hM (J i) (I i))).mono (by simp [Finset.sum_add_distrib])

theorem sum_orders (T : Framed k ι κ m b) {P : k[X]} (hP : P ≠ 0) (ν : Option κ → ℚ) (h : ∀ a, Ord (ν a) (loc (a.map T.pt) P)) : ∑ a, ν a ≤ 0 := by
  obtain ⟨Z, -, hZ⟩ := exists_factor T.apart ν
  obtain ⟨u, rfl, hu⟩ := hZ P h
  exact le_of_add_le_of_nonneg_right (hu (right_ne_zero_of_mul hP)) (by positivity)

theorem sum_le [CharP k p] (hp : p ≠ 0) (h : Cartier p T T' G) (hG : G.det ≠ 0) (hw : w ≠ 0) {c : Option κ → ℚ} (hc : ∀ a, Vanish T' w a (c a)) :
    p * ∑ a, c a ≤ n * (Fintype.card ι - 1) * b * (Fintype.card κ + 1) := by
  obtain ⟨β, sβ, hβ⟩ := exists_orders h
  obtain ⟨d, hd, sd⟩ := T'.fuchs
  have hm : (m : ℚ) ≠ 0 := by simpa using T.m_pos.ne'
  replace sd : ∑ a, (d a + ∑ i, (T'.e a i / m : ℚ)) = 0 := mul_left_cancel₀ hm <| by
    simp only [Finset.mul_sum, mul_add, mul_div_cancel₀ _ hm, mul_zero]; exact_mod_cast sd
  obtain ⟨I, hI⟩ := Function.ne_iff.1 fun z : (fun I => expand k p (w I)) ᵥ* tensor n G.adjugate = 0 => hw <| funext fun I => by
    simpa [← tensor_mul, adjugate_mul, tensor_smul, tensor_one, vecMul_smul, hG, expand_eq_zero (Nat.pos_of_ne_zero hp)] using congr(($z ᵥ* tensor n G) I)
  let γ (a) : ℚ := (Fintype.card ι - 1) * β a - p * (d a + ∑ i, (T'.e a i / m : ℚ))
  have := sum_orders T hI (fun a => p * c a + n * γ a) fun a => by
    let φ := (stretch p : k⸨X⸩ →+* _).mapMatrix (m := ι)
    let g := (loc (a.map T.pt)).mapMatrix G
    have e : (T'.H a).map (stretch p) * (stretch p (T'.Hinv a).det • (g * φ (T'.H a)).adjugate) = G.adjugate.map (loc (a.map T.pt)) := by
      change φ _ * _ = _
      rw [adjugate_mul_distrib, Matrix.mul_smul, ← mul_assoc, mul_adjugate, Matrix.smul_mul, smul_smul, ← RingHom.map_det, ← map_mul,
        mul_comm (T'.Hinv a).det, ← det_mul, T'.mul_inverse_at, det_one, map_one, one_smul, one_mul, ← RingHom.map_adjugate]; rfl
    simp only [map_tensor, loc_cartier hp h]
    rw [← e, tensor_mul, ← vecMul_vecMul]
    refine ord_tensor (fun i => p * (T'.e a i / m)) _ (fun J => ?_) (fun i j => ?_) I
    · simpa only [map_tensor, mul_sub, Finset.mul_sum] using (hc a J).stretch hp
    · refine (((hd a).2.stretch hp).mul (ord_adjugate (hβ a) i j)).mono (le_of_eq ?_)
      simp [γ, ← Finset.mul_sum]; ring
  simp only [γ] at this
  rw [Finset.sum_add_distrib] at this
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, sβ, sd] at this
  linarith

theorem Vanish.le (h : Vanish T w a c) (hw : w ≠ 0) (deg : ∀ I, (w I).natDegree ≤ d) : c ≤ d + n * (b + 1) := by
  classical
  obtain ⟨I, hI⟩ := Function.ne_iff.1 hw
  have o := ord_tensor (fun i => T.e a i / m) (-b - 1) h (fun i j => (T.order_inverse_entry a i j).mono <| by
    have : (T.e a i / m : ℚ) ≤ 1 := div_le_one_of_le₀ (mod_cast (T.e_lt a i).le) (by positivity)
    linarith) I
  rw [vecMul_vecMul, ← tensor_mul, T.mul_inverse_at, tensor_one, vecMul_one] at o
  have := sum_orders T hI (fun a' => (if a' = a then c + n * (-b - 1) else 0) - if a' = none then (d : ℚ) else 0) fun a' => by
    by_cases e : a' = a
    · subst e; exact o.mono (by simp; positivity)
    · cases a' <;> simp [e, ord_loc_none, deg, Ord.loc_some]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  linarith

theorem Vanish.ceil (h : Vanish T w a c) : Vanish T w a (⌈c * m⌉ / m) := fun J z l => h J z <| by
  have hm : (0 : ℚ) < m := mod_cast T.m_pos
  rw [← Finset.sum_div, lt_sub_iff_add_lt, add_div' _ _ _ hm.ne'] at l ⊢
  rw [div_lt_div_iff_of_pos_right hm] at l
  rw [div_lt_iff₀ hm]
  exact_mod_cast Int.lt_ceil (z := z * m + ∑ i, T.e a (J i)) (a := c * m) |>.1 (mod_cast l)

theorem eventually_eq_zero (T : Framed R ι κ m b) (c : Option κ → ℚ) (f : R →+* k)
    (h : ∀ w : (Fin n → ι) → k[X], (∀ a, Vanish (T.map f) w a (c a)) → w = 0) (d : ℕ) :
    ∀ᶠ p in atTop, ∀ (k : Type) [Field k] [CharP k p] (f : R →+* k) (w : (Fin n → ι) → k[X]),
      (∀ I, (w I).natDegree ≤ d) → (∀ a, Vanish (T.map f) w a (c a)) → w = 0 := by
  let M : Matrix (Σ (a : Option κ) (J : Fin n → ι), {z : ℤ // z < c a - ∑ i, (T.e a (J i) / m : ℚ)}) ((Fin n → ι) × Fin (d + 1)) R :=
    .of fun e v => (loc (e.1.map T.pt) X ^ v.2.1 * tensor n (T.H e.1) v.1 e.2.1).coeff e.2.2
  have key {k : Type} [Field k] (f : R →+* k) (v) :
      M.map f *ᵥ v = 0 ↔ ∀ a, Vanish (T.map f) (fun I => ∑ l, C (v (I, l)) * X ^ l.1) a (c a) := by
    simp only [funext_iff, Sigma.forall, Subtype.forall]
    refine forall₄_congr fun a J z _ => Eq.congr_left ?_
    simp only [mulVec, vecMul, dotProduct, Fintype.sum_prod_type, map_sum, Finset.sum_mul, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, loc_C, mul_assoc, HahnSeries.coeff_single_zero_mul, mul_comm, map_apply]
    simp only [M, of_apply, ← coeff_lmap, map_mul, map_pow, lmap_loc, tensor, map_prod, map_X, Option.map_map]
    rfl
  filter_upwards [eventually_injective M f fun v hv => funext fun x => by
    simpa [Fin.val_inj] using congr(coeff ($(h _ ((key f v).1 hv)) x.1) x.2.1)] with p hp k _ _ f w deg hw
  have e (I) : ∑ l : Fin (d + 1), C ((w I).coeff l) * X ^ l.1 = w I := by
    rw [← Finset.sum_range fun l => C ((w I).coeff l) * X ^ l, ← as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (deg I))]
  have := hp k f (fun x => (w x.1).coeff x.2) ((key f _).2 (by simpa only [e] using hw))
  exact funext fun I => (e I).symm.trans (Finset.sum_eq_zero fun l _ => by simpa using congrFun this (I, l))

theorem eventually_semistable (T' : Framed R ι κ m b)
    (h : ∃ᶠ p in atTop, ∃ (k : Type) (_ : Field k) (_ : CharP k p) (f : R →+* k) (T : _) (G : _), Cartier p T (T'.map f) G ∧ G.det ≠ 0) (n d : ℕ) :
    ∀ᶠ p in atTop, ∀ (k : Type) [Field k] [CharP k p] (f : R →+* k), Semistable (T'.map f) n d := by
  classical
  have hm : (0 : ℚ) < m := mod_cast T'.m_pos
  let B : ℤ := (d + n * (b + 1)) * m
  have fin : {c : Option κ → ℤ | (∀ a, c a ≤ B) ∧ 0 < ∑ a, c a}.Finite :=
    (Set.finite_Icc (fun _ => B - ∑ _ : Option κ, B) fun _ => B).subset fun c hc => ⟨fun a => by
      have := Finset.single_le_sum (fun a _ => sub_nonneg.2 (hc.1 a)) (Finset.mem_univ a)
      rw [Finset.sum_sub_distrib] at this
      change B - _ ≤ _
      linarith [hc.2], hc.1⟩
  have (c : Option κ → ℤ) (hc : 0 < ∑ a, c a) : ∀ᶠ p in atTop, ∀ (k : Type) [Field k] [CharP k p] (f : R →+* k) (w : (Fin n → ι) → k[X]),
      (∀ I, (w I).natDegree ≤ d) → (∀ a, Vanish (T'.map f) w a (c a / m)) → w = 0 := by
    have pos : 0 < ∑ a, (c a / m : ℚ) := by rw [← Finset.sum_div]; exact div_pos (mod_cast hc) hm
    obtain ⟨p, ⟨k, _, _, f, T, G, h, hG⟩, hp, l⟩ := (h.and_eventually <| (eventually_ne_atTop 0).and <|
      (tendsto_natCast_atTop_atTop.atTop_mul_const pos).eventually_gt_atTop (n * (Fintype.card ι - 1) * b * (Fintype.card κ + 1))).exists
    exact eventually_eq_zero T' _ f (fun w hw => by_contra fun z => l.not_ge (sum_le hp h hG z hw)) d
  filter_upwards [fin.eventually_all.2 fun c hc => this c hc.2] with p hp k _ _ f w hw deg c hc
  refine not_lt.1 fun l => hw (hp (fun a => ⌈c a * m⌉) ⟨fun a => Int.ceil_le.2 ?_, ?_⟩ k f w deg fun a => (hc a).ceil)
  · push_cast [B]; gcongr; exact (hc a).le hw deg
  · exact_mod_cast (mul_pos l hm).trans_le ((Finset.sum_mul ..).trans_le (Finset.sum_le_sum fun a _ => Int.le_ceil (c a * m)))

end PCurvatureTheory.Frob.Stable
