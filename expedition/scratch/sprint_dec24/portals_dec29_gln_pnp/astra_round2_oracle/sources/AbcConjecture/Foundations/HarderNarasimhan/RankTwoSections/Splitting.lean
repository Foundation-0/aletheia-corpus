module

public import AbcConjecture.Foundations.HarderNarasimhan.RankTwoSections.LocalCoordinate

@[expose] public section

open Polynomial
noncomputable section
namespace AbcFoundations.JetTheory.RankTwoSections

variable {k : Type} [Field k] {ι : Type}

structure Sec (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop where
  dx : x.natDegree ≤ D
  dy : y.natDegree ≤ D
  van : ∀ v ∈ N, Van (b v) D (m v) (lineVanishingForm (l v) x y)

def complementaryForm (l : OnePoint k) (x y : k[X]) : k[X] := l.elim (-y) fun _ => x

theorem lineVanishingForm_mul (l : OnePoint k) (c x y : k[X]) : lineVanishingForm l (c * x) (c * y) = c * lineVanishingForm l x y := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change c * y - C v * (c * x) = c * (y - C v * x)
    ring

theorem lineVanishingForm_sub (l : OnePoint k) (x y x' y' : k[X]) :
    lineVanishingForm l (x - x') (y - y') = lineVanishingForm l x y - lineVanishingForm l x' y' := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change y - y' - C v * (x - x') = y - C v * x - (y' - C v * x')
    ring

theorem natDegree_lineVanishingForm (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (lineVanishingForm l x y).natDegree ≤ D := by
  induction l using OnePoint.rec with
  | infty => exact hx
  | coe v => exact (natDegree_sub_le _ _).trans (max_le hy ((natDegree_C_mul_le _ _).trans hx))

theorem natDegree_complementaryForm (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (complementaryForm l x y).natDegree ≤ D := by
  induction l using OnePoint.rec with
  | infty => exact (natDegree_neg y).trans_le hy
  | coe v => exact hx

theorem det_eq (l : OnePoint k) (x y x' y' : k[X]) :
    x * y' - y * x' = complementaryForm l x y * lineVanishingForm l x' y' - lineVanishingForm l x y * complementaryForm l x' y' := by
  induction l using OnePoint.rec with
  | infty =>
    change _ = -y * x' - x * -y'
    ring
  | coe v =>
    change _ = x * (y' - C v * x') - (y - C v * x) * x'
    ring

variable {m : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' : k[X]}

theorem isSec_iff {n : ι → ℕ} : IsSec n N b l D x y ↔ Sec (fun v => 2 * n v) N b l D x y :=
  ⟨fun h => ⟨h.1, h.2.1, fun v hv => (van_iff (natDegree_lineVanishingForm _ h.1 h.2.1)).2 (h.2.2 v hv)⟩,
    fun h => ⟨h.dx, h.dy, fun v hv => (van_iff (natDegree_lineVanishingForm _ h.dx h.dy)).1 (h.van v hv)⟩⟩

theorem Sec.dl (h : Sec m N b l D x y) (v : ι) : (lineVanishingForm (l v) x y).natDegree ≤ D := natDegree_lineVanishingForm _ h.dx h.dy

theorem Sec.mul {m' : ι → ℕ} (h : Sec m N b l D x y) {E : ℕ} {c : k[X]} (hc : c.natDegree ≤ E) {e : ι → ℕ}
    (he : ∀ v ∈ N, Van (b v) E (e v) c) (hm : ∀ v ∈ N, m' v ≤ e v + m v) :
    Sec m' N b l (E + D) (c * x) (c * y) :=
  ⟨natDegree_mul_le.trans (add_le_add hc h.dx), natDegree_mul_le.trans (add_le_add hc h.dy), fun v hv => by
    rw [lineVanishingForm_mul]
    exact (Van.mul hc (h.dl v) (he v hv) (h.van v hv)).mono (hm v hv)⟩

theorem Sec.C_mul (h : Sec m N b l D x y) (a : k) : Sec m N b l D (C a * x) (C a * y) :=
  ⟨(natDegree_C_mul_le _ _).trans h.dx, (natDegree_C_mul_le _ _).trans h.dy, fun v hv => by
    rw [lineVanishingForm_mul]
    exact (h.van v hv).C_mul a⟩

theorem Sec.sub (h : Sec m N b l D x y) (h' : Sec m N b l D x' y') : Sec m N b l D (x - x') (y - y') :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.dx h'.dx), (natDegree_sub_le _ _).trans (max_le h.dy h'.dy),
    fun v hv => by
      rw [lineVanishingForm_sub]
      exact (h.van v hv).sub (h'.van v hv)⟩

theorem Sec.det_eq_mul (hb : Set.InjOn b N) (h : Sec m N b l D x y) (h' : Sec m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∃ (e : ℕ) (r : k[X]), D + D' = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧
      x * y' - y * x' = nodeForm m N b * r := by
  refine exists_eq_nodeForm_mul m b N hb hd ((natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (add_le_add h.dx h'.dy)) (natDegree_mul_le.trans (add_le_add h.dy h'.dx))))
    fun v hv => ?_
  rw [det_eq (l v)]
  refine Van.sub ?_ ?_
  · simpa using Van.mul (natDegree_complementaryForm (l v) h.dx h.dy) (h'.dl v) (van_zero_order _ _ _) (h'.van v hv)
  · exact Van.mul (m' := 0) (h.dl v) (natDegree_complementaryForm (l v) h'.dx h'.dy) (h.van v hv) (van_zero_order _ _ _)

theorem Sec.sum_le (hb : Set.InjOn b N) (h : Sec m N b l D x y) (h' : Sec m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∑ v ∈ N, m v ≤ D + D' := by
  obtain ⟨e, -, he, -⟩ := h.det_eq_mul hb h' hd
  omega

section Step
variable [DecidableEq ι] {v : ι}

theorem Sec.raise (h : Sec m N b l D x y) (hv : Van (b v) D (m v + 1) (lineVanishingForm (l v) x y)) :
    Sec (m + Pi.single v 1) N b l D x y :=
  ⟨h.dx, h.dy, fun w hw => by
    by_cases e : w = v
    · subst e
      simpa using hv
    · simpa [e] using h.van w hw⟩

theorem Sec.lin_mul (h : Sec m N b l D x y) (v : ι) :
    Sec (m + Pi.single v 1) N b l (1 + D) (lin (b v) * x) (lin (b v) * y) := by
  refine h.mul (natDegree_lin (b v)) (e := Pi.single v 1) (fun w _ => ?_) fun w _ => by simp [add_comm]
  by_cases e : w = v
  · subst e
    simpa using van_lin_pow (b w) 1
  · simpa [e] using van_zero_order _ _ _

theorem Sec.step (h : Sec m N b l D x y) (h' : Sec m N b l D' x' y') (hD : D ≤ D') (hd : x * y' - y * x' ≠ 0)
    (hv : v ∈ N) : ∃ (E E' : ℕ) (z w z' w' : k[X]), E + E' = D + D' + 1 ∧ Sec (m + Pi.single v 1) N b l E z w ∧
      Sec (m + Pi.single v 1) N b l E' z' w' ∧ z * w' - w * z' ≠ 0 := by
  have hl : lin (b v) * (x * y' - y * x') ≠ 0 := mul_ne_zero (lin_monic _).ne_zero hd
  by_cases hx : Van (b v) D (m v + 1) (lineVanishingForm (l v) x y)
  · refine ⟨D, 1 + D', _, _, _, _, by omega, h.raise hx, h'.lin_mul v, fun e => hl ?_⟩
    rw [← e]
    ring
  · obtain ⟨e, rfl⟩ : ∃ e, D' = e + D := ⟨D' - D, by omega⟩
    have hu : Sec m N b l (e + D) (unitAt (b v) e * x) (unitAt (b v) e * y) :=
      h.mul (natDegree_unitAt _ _) (e := 0) (fun w _ => van_zero_order _ _ _) fun w _ => by simp
    have hu' : ¬ Van (b v) (e + D) (m v + 1) (lineVanishingForm (l v) (unitAt (b v) e * x) (unitAt (b v) e * y)) := by
      rwa [lineVanishingForm_mul, Van, loc_mul _ (natDegree_unitAt _ _) (h.dl v), loc_unitAt, one_mul]
    obtain ⟨a, ha⟩ := (hu.van v hv).succ_sub (h'.van v hv) hu'
    rw [← lineVanishingForm_mul, ← lineVanishingForm_sub] at ha
    refine ⟨1 + D, e + D, _, _, _, _, by omega, h.lin_mul v, (h'.sub (hu.C_mul a)).raise ha, fun e => hl ?_⟩
    rw [← e]
    ring

end Step

theorem Sec.order (h : Sec m N b l D x y) (h' : Sec m N b l D' x' y') (hd : x * y' - y * x' ≠ 0) :
    ∃ (E E' : ℕ) (z w z' w' : k[X]), E ≤ E' ∧ E + E' = D + D' ∧ Sec m N b l E z w ∧ Sec m N b l E' z' w' ∧
      z * w' - w * z' ≠ 0 := by
  rcases le_total D D' with hD | hD
  · exact ⟨D, D', x, y, x', y', hD, rfl, h, h', hd⟩
  · refine ⟨D', D, x', y', x, y, hD, add_comm _ _, h', h, fun e => hd ?_⟩
    rw [← neg_eq_zero, ← e]
    ring

theorem exists_pair (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ Sec m N b l D x y ∧ Sec m N b l D' x' y' ∧
      x * y' - y * x' ≠ 0 := by
  classical
  induction hs : ∑ v ∈ N, m v generalizing m with
  | zero =>
    have hm : ∀ v ∈ N, m v = 0 := Finset.sum_eq_zero_iff.1 hs
    refine ⟨0, 0, 1, 0, 0, 1, le_rfl, rfl, ⟨by simp, by simp, fun v hv => ?_⟩, ⟨by simp, by simp, fun v hv => ?_⟩,
      by simp⟩
    all_goals
      rw [hm v hv]
      exact van_zero_order _ _ _
  | succ s ih =>
    obtain ⟨v, hv, hm⟩ : ∃ v ∈ N, m v ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero (by omega)
    obtain ⟨m', rfl⟩ : ∃ m' : ι → ℕ, m = m' + Pi.single v 1 := by
      refine ⟨m - Pi.single v 1, funext fun w => ?_⟩
      by_cases e : w = v
      · subst e
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [e]
    have hs' : ∑ w ∈ N, m' w = s := by
      simpa [Finset.sum_add_distrib, Finset.sum_pi_single', hv] using hs
    obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := ih m' hs'
    obtain ⟨E, E', z, w, z', w', hE, g, g', gd⟩ := h.step h' hD hd hv
    obtain ⟨F, F', p, q, p', q', hF, hF', f, f', fd⟩ := g.order g' gd
    exact ⟨F, F', p, q, p', q', hF, by omega, f, f', fd⟩

theorem exists_basis (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ Sec m N b l D x y ∧ Sec m N b l D' x' y' ∧
      x * y' - y * x' = nodeForm m N b := by
  obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := exists_pair m N b l
  obtain ⟨e, r, he, hr, hdet⟩ := h.det_eq_mul hb h' hd
  obtain ⟨c, rfl⟩ : ∃ c, C c = r := natDegree_eq_zero.1 (by omega)
  have hc : c ≠ 0 := fun e => hd (by rw [hdet, e, C_0, mul_zero])
  refine ⟨D, D', x, y, C c⁻¹ * x', C c⁻¹ * y', hD, hsum, h, h'.C_mul _, ?_⟩
  calc x * (C c⁻¹ * y') - y * (C c⁻¹ * x') = C c⁻¹ * (x * y' - y * x') := by ring
    _ = nodeForm m N b * C (c * c⁻¹) := by rw [hdet, C_mul]; ring
    _ = nodeForm m N b := by rw [mul_inv_cancel₀ hc, C_1, mul_one]

end AbcFoundations.JetTheory.RankTwoSections
