module
public import AbcConjecture.NumberFields.Vojta.Effective.FrameInequality.Statement

public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities
open AbcVojtaHyperbolicity NumberField Height MvPolynomial Module AbcNumberFields.V.EffectiveHeightInequalities

namespace HypersurfaceWith

def coeffSum {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeffSum_eq_of_subset {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    coeffSum P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem coeffSum_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) : coeffSum (P + Q) ≤ coeffSum P + coeffSum Q := by
  classical
  rw [coeffSum_eq_of_subset (P + Q) _ support_add, coeffSum_eq_of_subset P (P.support ∪ Q.support)
    Finset.subset_union_left, coeffSum_eq_of_subset Q (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem coeffSum_sum_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffSum (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffSum]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeffSum_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem coeffSum_monomial {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : coeffSum (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, coeffSum]
  · simp [coeffSum, support_monomial, hc]

theorem coeffSum_neg {σ : Type} (P : MvPolynomial σ ℤ) : coeffSum (-P) = coeffSum P := by
  simp [coeffSum, support_neg]

theorem natAbs_coeff_le {σ : Type} (P : MvPolynomial σ ℤ) (a : σ →₀ ℕ) : (P.coeff a).natAbs ≤ coeffSum P := by
  by_cases ha : a ∈ P.support
  · exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha
  · simp [notMem_support_iff.mp ha]

theorem coeffSum_rename_le {σ τ : Type} (e : σ → τ) (P : MvPolynomial σ ℤ) : coeffSum (rename e P) ≤ coeffSum P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeffSum_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, coeffSum_monomial]

theorem totalDegree_pderiv_le {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_tsub (fun _ _ _ => Nat.zero_le _) |>.trans'
    (Finset.sum_le_sum fun j _ => by simp)

theorem coeffSum_pderiv_le {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    coeffSum (pderiv i P) ≤ P.totalDegree * coeffSum P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeffSum_sum_le _ _).trans ?_
  rw [coeffSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, coeffSum_monomial, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree P i))


theorem bounded_rename {σ τ : Type} {g : ℕ} (e : σ → τ) {P : MvPolynomial σ ℤ} (h : Bounded g P) :
    Bounded g (rename e P) :=
  ⟨(totalDegree_rename_le e P).trans h.1, (coeffSum_rename_le e P).trans h.2⟩

theorem bounded_pderiv {σ : Type} {g : ℕ} (i : σ) {P : MvPolynomial σ ℤ} (h : Bounded g P) :
    Bounded (3 * g) (pderiv i P) := by
  refine ⟨(totalDegree_pderiv_le P i).trans (h.1.trans (by omega)), (coeffSum_pderiv_le P i).trans ?_⟩
  calc P.totalDegree * coeffSum P ≤ 2 ^ g * 2 ^ g :=
        Nat.mul_le_mul (h.1.trans Nat.lt_two_pow_self.le) h.2
    _ ≤ 2 ^ (3 * g) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem bounded_neg {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) : Bounded g (-P) :=
  ⟨(totalDegree_neg P).le.trans h.1, (coeffSum_neg P).le.trans h.2⟩


theorem card_support_le {n D : ℕ} (H : MvPolynomial (Fin n) ℤ) (hD : H.totalDegree ≤ D) :
    H.support.card ≤ (D + 1) ^ n := by
  classical
  let f : (Fin n →₀ ℕ) → Fin n → Fin (D + 1) := fun a i => ⟨min (a i) D, by omega⟩
  have hf : Set.InjOn f H.support := by
    intro a ha b hb hab
    have ha' i : a i ≤ D := ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree H i)).trans hD
    have hb' i : b i ≤ D := ((monomial_le_degreeOf i hb).trans (degreeOf_le_totalDegree H i)).trans hD
    ext i
    have := congrArg (fun u => (u i : ℕ)) hab
    simp only [f, min_eq_left (ha' i), min_eq_left (hb' i)] at this
    exact this
  calc H.support.card ≤ (Finset.univ : Finset (Fin n → Fin (D + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hf
    _ = (D + 1) ^ n := by simp

theorem bounded_of_small {n D : ℕ} (H : MvPolynomial (Fin n) ℤ) (hdeg : H.totalDegree ≤ D)
    (hcoeff : ∀ a, (H.coeff a).natAbs ≤ D) : coeffSum H ≤ (D + 1) ^ (n + 1) := by
  calc coeffSum H ≤ H.support.card • D := Finset.sum_le_card_nsmul _ _ _ fun a _ => hcoeff a
    _ ≤ (D + 1) ^ n * (D + 1) := by rw [smul_eq_mul]; exact Nat.mul_le_mul (card_support_le H hdeg) (by omega)
    _ = (D + 1) ^ (n + 1) := (pow_succ _ _).symm

theorem weight_single_unit {ι : Type} (β : ι → Unit) (m : ι →₀ ℕ) :
    Finsupp.weight (fun l => (Pi.single (β l) 1 : Unit → ℕ)) m = fun _ => Finsupp.weight 1 m := by
  funext u
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [Subsingleton.elim (β l) u]

theorem isWeightedHomogeneous_unit_iff {ι : Type} (β : ι → Unit) (P : MvPolynomial ι ℤ) (k : Unit → ℕ) :
    P.IsWeightedHomogeneous (fun l => (Pi.single (β l) 1 : Unit → ℕ)) k ↔ P.IsHomogeneous (k ()) := by
  constructor
  · intro h m hm
    have := congrFun ((weight_single_unit β m).symm.trans (h hm)) ()
    simpa using this
  · intro h m hm
    rw [weight_single_unit]
    funext u
    exact (h hm).trans (by rw [Subsingleton.elim u ()])

theorem sq_le_of_good {G : ℕ → ℕ} (hG : Good G) (x : ℕ) : (x + 2) ^ 2 ≤ G x :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 x)

theorem self_le_of_good {G : ℕ → ℕ} (hG : Good G) (x : ℕ) : x ≤ G x :=
  le_trans (by nlinarith) (sq_le_of_good hG x)

theorem two_pow_le_of_good {G : ℕ → ℕ} (hG : Good G) (x : ℕ) : 2 ^ x ≤ G x :=
  (Nat.pow_le_pow_left (by omega) x).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 x))

theorem iterate_le_of_good {G : ℕ → ℕ} (hG : Good G) {k m : ℕ} (h : k ≤ m) (b : ℕ) : G^[k] b ≤ G^[m] b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun x => self_le_of_good hG x) j _

theorem constant_le {G : ℕ → ℕ} (hG : Good G) (g d : ℕ) :
    2 * G (2 ^ g + d) + 2 * G (3 * g) * d ≤ G^[99] (g + d) := by
  set b := g + d with hb
  set y := G (G b) with hy
  have h1 : 2 ^ g + d ≤ G b := by
    have h2g : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    have hd : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    calc 2 ^ g + d ≤ 2 ^ g * (d + 1) := by nlinarith
      _ ≤ 2 ^ g * 2 ^ d := Nat.mul_le_mul_left _ hd
      _ = 2 ^ b := by rw [hb, pow_add]
      _ ≤ G b := two_pow_le_of_good hG b
  have h2 : 3 * g ≤ G b := le_trans (by nlinarith) (sq_le_of_good hG b)
  have hy1 : G (2 ^ g + d) ≤ y := hG.1 h1
  have hy2 : G (3 * g) ≤ y := hG.1 h2
  have hyb : 2 * b + 2 ≤ y :=
    (le_trans (by nlinarith) (sq_le_of_good hG b)).trans (self_le_of_good hG (G b))
  have hdb : d ≤ b := by omega
  calc 2 * G (2 ^ g + d) + 2 * G (3 * g) * d ≤ 2 * y + 2 * y * b := by gcongr
    _ = y * (2 * b + 2) := by ring
    _ ≤ y * y := Nat.mul_le_mul_left _ hyb
    _ ≤ G y := le_trans (by nlinarith) (sq_le_of_good hG y)
    _ = G^[3] b := rfl
    _ ≤ G^[99] b := iterate_le_of_good hG (by norm_num) b

theorem exceptional_le {G : ℕ → ℕ} (hG : Good G) {g n : ℕ} (hn : n + 1 ≤ g) :
    G (2 ^ g) ≤ G^[99] g ∧ (G (2 ^ g) + 1) ^ (n + 1) ≤ 2 ^ G^[99] g := by
  set z := G (G g) with hz
  have hD : G (2 ^ g) ≤ z := hG.1 (two_pow_le_of_good hG g)
  have hgz : g ≤ z := (self_le_of_good hG g).trans (self_le_of_good hG (G g))
  have hz3 : z * z ≤ G^[99] g :=
    calc z * z ≤ G z := le_trans (by nlinarith) (sq_le_of_good hG z)
      _ = G^[3] g := rfl
      _ ≤ G^[99] g := iterate_le_of_good hG (by norm_num) g
  refine ⟨hD.trans (le_trans (by nlinarith) hz3), ?_⟩
  calc (G (2 ^ g) + 1) ^ (n + 1) ≤ (2 ^ G (2 ^ g)) ^ g :=
        (Nat.pow_le_pow_left Nat.lt_two_pow_self _).trans
          (Nat.pow_le_pow_right (Nat.one_le_two_pow) hn)
    _ = 2 ^ (G (2 ^ g) * g) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ G^[99] g := Nat.pow_le_pow_right (by norm_num) ((Nat.mul_le_mul hD hgz).trans hz3)

def frame {F : Type} [Field F] {n : ℕ} (w : Fin n → F) (s : Fin n) : Fin n ⊕ Unit → F :=
  Sum.elim (fun t => if s = t then 1 else 0) fun _ => w s

def columns {n : ℕ} (j : Fin n) (t : Fin n) : Fin n ⊕ Unit := if t = j then .inr () else .inl t

theorem det_frame_columns {F : Type} [Field F] {n : ℕ} (w : Fin n → F) (j : Fin n) :
    (Matrix.of fun s t => frame w s (columns j t)).det = w j := by
  have : (Matrix.of fun s t => frame w s (columns j t)) = (1 : Matrix (Fin n) (Fin n) F).updateCol j w := by
    ext s t
    by_cases ht : t = j
    · subst ht; simp [frame, columns]
    · simp [frame, columns, ht, Matrix.one_apply]
  rw [this, ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

theorem det_frame_inl {F : Type} [Field F] {n : ℕ} (w : Fin n → F) :
    (Matrix.of fun s t => frame w s (.inl t)).det = 1 := by
  have : (Matrix.of fun s t => frame w s (.inl t)) = 1 := by
    ext s t; simp [frame, Matrix.one_apply]
  rw [this, Matrix.det_one]

end HypersurfaceWith

open HypersurfaceWith in
theorem hypersurfaceWithOf : HypersurfaceWithOf := by
  intro G G' hL hForms hPolycircleCoefficientBound g n N Φ hN hhom hbd hsing F _ _ x hx hx0
  have hG := hL.1
  have hΦ : Φ ≠ 0 := by
    rintro rfl
    exact one_ne_zero (congrFun (hsing (fun _ => 1) (by simp)) none)
  have hNg : N ≤ g := (hhom.totalDegree hΦ).symm.le.trans hbd.1
  have hg2 : g < 2 ^ g := Nat.lt_two_pow_self
  let e : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (.inr ()) .inl
  have he : Function.Injective e := by
    rintro (_ | a) (_ | b) h <;> simp_all [e]
  let x' : Fin n ⊕ Unit → F := Sum.elim (x ∘ some) fun _ => x none
  have hxe : x' ∘ e = x := by funext o; cases o <;> rfl
  have hder : ∀ i, aeval x' (pderiv (e i) (rename e Φ)) = aeval x (pderiv i Φ) := by
    intro i; rw [pderiv_rename he, aeval_rename, hxe]
  set c := aeval x (pderiv none Φ) with hc
  let w : Fin n → F := fun s => -aeval x (pderiv (some s) Φ) / c
  let β : Fin n ⊕ Unit → Unit := fun _ => ()
  have hsmall : GaussHyp.Small β (2 ^ g) (rename e Φ) :=
    ⟨⟨fun _ => N, (isWeightedHomogeneous_unit_iff β _ _).2 (hhom.rename_isHomogeneous)⟩,
      (totalDegree_rename_le e Φ).trans (hbd.1.trans hg2.le),
      fun α => (natAbs_coeff_le _ α).trans ((coeffSum_rename_le e Φ).trans hbd.2)⟩
  have hcard : Fintype.card (Fin n ⊕ Unit) ≤ 2 ^ g := by simp; omega
  have hzero : ∀ i : Unit, aeval x' ((fun _ => rename e Φ) i : MvPolynomial (Fin n ⊕ Unit) ℤ) = 0 := by
    intro _; rw [aeval_rename, hxe, hx]
  have hdet : (Matrix.of fun i j : Unit => aeval x' (pderiv (.inr j) ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ))).det ≠ 0 := by
    rw [Matrix.det_unique]; exact (hder none).trans_ne hx0
  have hv1 : ∀ s t, frame w s (.inl t) = if s = t then 1 else 0 := fun _ _ => rfl
  have hv2 : ∀ s (i : Unit), ∑ l, frame w s l * aeval x' (pderiv l ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ)) = 0 := by
    intro s _
    rw [Fintype.sum_sum_type]
    simp only [frame, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
    change aeval x' (pderiv (e (some s)) (rename e Φ)) + w s * aeval x' (pderiv (e none) (rename e Φ)) = 0
    rw [hder, hder, ← hc]
    simp only [w]
    field_simp
    ring
  rcases hPolycircleCoefficientBound (2 ^ g) (Fin n) Unit Unit β (fun _ => rename e Φ) hcard (fun _ => hsmall) F x' (frame w)
    hzero hdet hv1 hv2 with ⟨H, hH0, ⟨⟨k, hk⟩, hdeg, hcoeff⟩, hHx⟩ | hP
  · left
    obtain ⟨h1, h2⟩ := exceptional_le hG (g := g) (n := n) (by omega)
    refine ⟨H, k (), hH0, (isWeightedHomogeneous_unit_iff _ H k).1 hk,
      ⟨hdeg.trans (h1.trans (hL.2 g)), ?_⟩, hHx⟩
    calc coeffSum H ≤ (G (2 ^ g) + 1) ^ (n + 1) := bounded_of_small H hdeg hcoeff
      _ ≤ 2 ^ G^[99] g := h2
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) (hL.2 g)
  · right
    have hL1 : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
      have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
      linarith [Real.log_nonneg this]
    let φ : Fin n ⊕ Unit → {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} :=
      Sum.elim (fun j => ⟨columns j, rfl⟩) fun _ => ⟨Sum.inl, rfl⟩
    let f : Fin n ⊕ Unit → MvPolynomial (Fin n ⊕ Unit) ℤ :=
      Sum.elim (fun j => pderiv (.inl j) (rename e Φ)) fun u => -pderiv (.inr u) (rename e Φ)
    have hfP : (fun k => aeval x' (f k)) = (-c) • ((fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
        (Matrix.of fun s t => frame w s (I.1 t)).det) ∘ φ) := by
      funext k
      rcases k with j | u
      · change aeval x' (pderiv (e (some j)) (rename e Φ)) = -c * (Matrix.of fun s t => frame w s (columns j t)).det
        rw [hder, det_frame_columns]
        simp only [w]
        field_simp
      · change aeval x' (-pderiv (e none) (rename e Φ)) = -c * (Matrix.of fun s t => frame w s (.inl t)).det
        rw [map_neg, hder, det_frame_inl, ← hc, mul_one]
    have hcardF : Fintype.card (Fin n ⊕ Unit) + Fintype.card (Fin n ⊕ Unit) + (N - 1) ≤ 3 * g := by simp; omega
    have hf : ∀ k, (f k).IsHomogeneous (N - 1) ∧ Bounded (3 * g) (f k) := by
      rintro (j | u)
      · exact ⟨(hhom.rename_isHomogeneous).pderiv, bounded_pderiv _ (bounded_rename e hbd)⟩
      · exact ⟨(hhom.rename_isHomogeneous).pderiv.neg, bounded_neg (bounded_pderiv _ (bounded_rename e hbd))⟩
    have hnz : ∀ y : Fin n ⊕ Unit → AlgebraicClosure ℚ, (∀ k, aeval y (f k) = 0) → y = 0 := by
      intro y hy
      have hz : ∀ i, aeval (y ∘ e) (pderiv i Φ) = 0 := by
        intro i
        rw [← aeval_rename, ← pderiv_rename he]
        rcases i with _ | j
        · simpa [f, e] using hy (.inr ())
        · exact hy (.inl j)
      have h0 := hsing _ hz
      funext k
      rcases k with j | u
      · exact congrFun h0 (some j)
      · exact congrFun h0 none
    have hforms := hForms (3 * g) (N - 1) (Fin n ⊕ Unit) (Fin n ⊕ Unit) f hcardF hf hnz F x'
    rw [hfP, logHeight_smul_eq_logHeight _ (neg_ne_zero.2 hx0)] at hforms
    have hPφ := logHeight_comp_le φ fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
      (Matrix.of fun s t => frame w s (I.1 t)).det
    have hblock : ∀ b, GaussHyp.blockHeight β x' b ≤ logHeight x' := fun b => logHeight_comp_le Subtype.val x'
    have hsum1 : ∑ s : Fin n, GaussHyp.blockHeight β x' (β (.inl s)) ≤ n * logHeight x' :=
      calc _ ≤ ∑ _s : Fin n, logHeight x' := Finset.sum_le_sum fun s _ => hblock _
        _ = n * logHeight x' := by simp
    have hsum2 : ∑ b : Unit, GaussHyp.blockHeight β x' b ≤ logHeight x' := by simpa using hblock ()
    have hh : 0 ≤ logHeight x' := logHeight_nonneg _
    have hε0 : (0 : ℝ) ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) := by positivity
    have hε : 1 / (((2 ^ g : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
      have : (1 : ℝ) ≤ ((2 ^ g : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hεsum : 1 / (((2 ^ g : ℕ) : ℝ) + 1) * ∑ b : Unit, GaussHyp.blockHeight β x' b ≤ logHeight x' / 2 :=
      calc _ ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) * logHeight x' := mul_le_mul_of_nonneg_left hsum2 hε0
        _ ≤ 1 / 2 * logHeight x' := mul_le_mul_of_nonneg_right hε hh
        _ = logHeight x' / 2 := by ring
    have hNn : (n : ℝ) * logHeight x' + logHeight x' ≤ ((N - 1 : ℕ) : ℝ) * logHeight x' := by
      have : (n : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N - 1)
      nlinarith
    have hnat := (constant_le hG g (finrank ℚ F)).trans (hL.2 (g + finrank ℚ F))
    have hreal : 2 * (G (2 ^ g + finrank ℚ F) : ℝ) + 2 * (G (3 * g) : ℝ) * (finrank ℚ F : ℝ) ≤
        (G' (g + finrank ℚ F) : ℝ) := by exact_mod_cast hnat
    have hx' : logHeight x ≤ logHeight x' := hxe ▸ logHeight_comp_le e x'
    simp only [atSum] at hP ⊢
    have hmain : logHeight x' ≤ 2 * (G (2 ^ g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) +
        2 * (G (3 * g) : ℝ) * (finrank ℚ F : ℝ) := by
      linarith
    have hB : 0 ≤ (G (3 * g) : ℝ) * (finrank ℚ F : ℝ) := by positivity
    nlinarith

end AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities
