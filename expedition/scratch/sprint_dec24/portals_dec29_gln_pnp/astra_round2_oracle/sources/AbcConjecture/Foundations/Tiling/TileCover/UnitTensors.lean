module

public import AbcConjecture.Foundations.Tiling.Cuts
public import AbcConjecture.Foundations.Tiling.TileCover.DeterministicEnds

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.TileCover
open Flat (V1)

variable {A B : Type} [Fintype A] [Fintype B] (F : Flat) {s G : ℝ}

theorem ex_le_exp (a : WeightedPlacedTensor) : a.ex F G ≤ Real.exp (a.rv F / G) := by
  unfold WeightedPlacedTensor.ex
  split_ifs
  exacts [(Real.exp_pos _).le, le_rfl]

theorem ex_unit_le {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M] (y : V → E2)
    (hG : 0 < G) {v : ℝ} (hv : V1 y ≤ v) : (WeightedPlacedTensor.unit M y).ex F G ≤ Real.exp (v * Real.log (Fintype.card M) / G) := by
  refine (ex_le_exp F _).trans ?_
  rw [WeightedPlacedTensor.value_unit_eq_V1_mul_log_card]
  have := Real.log_natCast_nonneg (Fintype.card M)
  gcongr

theorem ex_shift (a : WeightedPlacedTensor) (c : E2) : (a.shift c).ex F G = a.ex F G := by
  by_cases h : a.T = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact ((ite_eq_right h).trans (by rw [WeightedPlacedTensor.value_shift_eq F a h])).trans (ite_eq_right h).symm

theorem pair_T (t u : End A) (z : ∀ v, (pair s t u).X v) :
    (pair s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  classical
  simp only [pair, WeightedPlacedTensor.up, link, ite_mul, zero_mul, one_mul]
  exact sum_congr rfl fun ω _ => by convert Fintype.sum_ite_eq ω _

theorem pair_tot {t u : End A} (ht : ∀ l x, t.wt l x = 0) (hu : ∀ l x, u.wt l x = 0) (z : ∀ v, (pair s t u).X v) :
    (pair s t u).tot z = t.w0 + u.w0 - s * Real.log (Fintype.card A) := by
  have : ∑ v, (pair s t u).wt v (z v) = 0 := sum_eq_zero fun v _ => by
    rcases v with l | l
    exacts [ht l _, hu l _]
  rw [WeightedPlacedTensor.tot, this, zero_add]
  rfl

open Classical in
def hold (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) : End M where
  L := Option Q
  X _ := M
  T ω z := if z = fun _ => ω then 1 else 0
  d o := o.elim 0 fun p => !₂[q p, 0]
  wt _ _ := 0
  w0 := c

theorem det_hold (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) :
    Det (hold M q c) fun ω _ => ω where
  one _ := by classical exact ite_eq_left rfl
  zero _ _ h := by classical exact ite_eq_right h
  wt _ _ := rfl

private theorem pair_hold_img {M Q Q' : Type} [Fintype M] [Fintype Q] [Fintype Q'] (q : Q → ℝ) (q' : Q' → ℝ)
    (c c' : ℝ) : (pair s (hold M q c) (hold M q' c')).Img
      ((WeightedPlacedTensor.unit M (pair s (hold M q c) (hold M q' c')).y).up (c + c' - s * Real.log (Fintype.card M))) := by
  classical
  refine WeightedPlacedTensor.Img.of_reads id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
    fun z _ => ?_
  · rw [prod_const_one, one_mul, pair_T]
    refine (Fintype.sum_eq_single (α := M) (z (.inl none)) fun ω hω => ?_).trans ?_
    · exact mul_eq_zero_of_left ((det_hold M q c).zero ω _ fun H => hω (congrFun H none).symm) _
    by_cases H : (fun l => z (.inl l)) = (fun _ => z (.inl none) : Option Q → M) ∧
        (fun l => z (.inr l)) = (fun _ => z (.inl none) : Option Q' → M)
    · have all : ∀ u, (Sum.rec (fun _ => id) (fun _ => id) u : (pair s (hold M q c) (hold M q' c')).X u → M) (z u) =
          z (.inl none) := by
        rintro (l | l)
        exacts [congrFun H.1 l, congrFun H.2 l]
      exact ((congrArg₂ (· * ·) (ite_eq_left H.1) (ite_eq_left H.2)).trans (mul_one 1)).trans
        (ite_eq_left fun u v => (all u).trans (all v).symm).symm
    · refine (mul_eq_zero.2 ((not_and_or.1 H).imp ((det_hold M q c).zero _ _) ((det_hold M q' c').zero _ _))).trans
        (ite_eq_right fun H' => H ?_).symm
      exact ⟨funext fun l => H' (.inl l) (.inl none), funext fun l => H' (.inr l) (.inl none)⟩
  · rw [pair_tot (fun _ _ => rfl) fun _ _ => rfl]
    exact le_of_eq (by simp [WeightedPlacedTensor.tot, WeightedPlacedTensor.up, WeightedPlacedTensor.unit, hold])

private theorem mem_segment {a α : ℝ} (h : a ∈ Set.Icc 0 α) (y : ℝ) :
    (!₂[a, y] : E2) ∈ segment ℝ !₂[0, y] !₂[α, y] := by
  rcases (h.1.trans h.2).eq_or_lt with rfl | hα
  · rw [le_antisymm h.2 h.1]
    exact left_mem_segment _ _ _
  · refine ⟨1 - a / α, a / α, sub_nonneg.2 ((div_le_one hα).2 h.2), div_nonneg h.1 hα.le, by ring, ?_⟩
    ext i
    fin_cases i
    · simp [hα.ne']
    · simp; ring

theorem ex_pair_hold {M Q Q' : Type} [Fintype M] [Nonempty M] [Fintype Q] [Fintype Q'] {q : Q → ℝ} {q' : Q' → ℝ}
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hq : ∀ p, q p ∈ Set.Icc 0 γ) (hq' : ∀ p, q' p ∈ Set.Icc 0 α) (hs : 0 < s)
    (hG : 0 < G) :
    (pair s (hold M q (-(γ / 2 * Real.log (Fintype.card M)))) (hold M q' (-(α / 2 * Real.log (Fintype.card M))))).ex
      F G ≤ Real.exp ((α - γ) ^ 2 / (4 * s) * Real.log (Fintype.card M) / G) := by
  refine (WeightedPlacedTensor.Img.ex_le F (pair_hold_img q q' _ _) hG).trans ?_
  set P : Fin 4 → E2 := ![!₂[0, 0], !₂[α, 0], !₂[0, s], !₂[γ, s]] with hP
  have top : ∀ a ∈ Set.Icc 0 γ, (!₂[a, s] : E2) ∈ convexHull ℝ (Set.range P) := fun a ha =>
    segment_subset_convexHull (Set.mem_range_self 2) (Set.mem_range_self 3) (mem_segment ha s)
  have low : ∀ a ∈ Set.Icc 0 α, (!₂[a, 0] : E2) ∈ convexHull ℝ (Set.range P) := fun a ha =>
    segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 1) (mem_segment ha 0)
  have hV : V1 P ≤ s + (α + γ) / 2 + (α - γ) ^ 2 / (4 * s) := by
    rw [hP, V1_trapezoid hα hγ hs.le]
    have h₁ := (sqrt_expand (x := 0 - 0) hs).2
    have h₂ := (sqrt_expand (x := α - γ) hs).2
    have h₃ : (α - γ) ^ 2 / (2 * s) = 2 * ((α - γ) ^ 2 / (4 * s)) := by field_simp; ring
    have h₄ : ((0 : ℝ) - 0) ^ 2 / (2 * s) = 0 := by simp
    linarith
  rw [WeightedPlacedTensor.ex_up]
  refine (mul_le_mul_of_nonneg_left (ex_unit_le F M _ hG ((V1_le_of_mem_hull _ P ?_).trans hV))
    (Real.exp_pos _).le).trans_eq ?_
  · rintro ((_ | p) | (_ | p))
    · convert top 0 ⟨le_rfl, hγ⟩ using 1
      exact zero_add _
    · convert top _ (hq p) using 1
      ext i
      fin_cases i <;> simp [pair, link, WeightedPlacedTensor.up, hold]
    · convert low 0 ⟨le_rfl, hα⟩ using 1
      ext i
      fin_cases i <;> simp [pair, link, WeightedPlacedTensor.up, hold]
    · exact low _ (hq' p)
  · rw [← Real.exp_add]
    congr 1
    ring

open Classical in
def unitTensorEnd (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → E2) (c : ℝ) : End Unit where
  L := Option Q
  X _ := M
  T _ z := if ∀ u v, z u = z v then 1 else 0
  d o := o.elim 0 q
  wt _ _ := 0
  w0 := c

private theorem V1_le_rad {V : Type} [Fintype V] (y : V → E2) (c : E2) {R : ℝ} (hR : 0 ≤ R) (h : ∀ v, ‖y v‖ ≤ R) :
    V1 (fun v => y v + c) ≤ Real.pi * R := by
  have := V1_le_of_dist y (fun _ => 0) hR fun v => by simpa using h v
  rwa [V1_const, zero_add, ← V1_translate y c] at this

theorem norm_unitTensorEnd_le {M Q : Type} [Fintype M] [Fintype Q] {q : Q → E2} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    (c : ℝ) (l) : ‖(unitTensorEnd M q c).d l‖ ≤ R := by
  rcases l with _ | p
  exacts [norm_zero.trans_le hR, hq p]

theorem ex_pair_unitTensorEnd {M Q : Type} [Fintype M] [Nonempty M] [Fintype Q] {q : Q → E2} {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (hG : 0 < G) : (pair s (unitTensorEnd M q c) (unitTensorEnd M q c)).ex F G ≤
      Real.exp ((2 * c + 2 * Real.pi * R * Real.log (Fintype.card M)) / G) := by
  have h : (pair s (unitTensorEnd M q c) (unitTensorEnd M q c)).Img
      (((WeightedPlacedTensor.unit M fun l => (unitTensorEnd M q c).d l + !₂[0, s]).mul
        (WeightedPlacedTensor.unit M fun l => (unitTensorEnd M q c).d l + 0)).up (2 * c)) := by
    refine WeightedPlacedTensor.Img.of_reads id ?_ (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_) fun z _ => ?_
    · rintro (l | l)
      exacts [rfl, add_zero _]
    · rw [prod_const_one, one_mul, pair_T, Fintype.sum_unique]
      rfl
    · rw [pair_tot (fun _ _ => rfl) fun _ _ => rfl]
      refine le_of_eq ?_
      rw [WeightedPlacedTensor.tot, sum_eq_zero (by rintro (l | l) - <;> rfl)]
      simp [WeightedPlacedTensor.up, WeightedPlacedTensor.unit, WeightedPlacedTensor.mul, unitTensorEnd, two_mul]
  refine (WeightedPlacedTensor.Img.ex_le F h hG).trans ?_
  rw [WeightedPlacedTensor.ex_up, WeightedPlacedTensor.ex_mul]
  have h₁ := fun c' => ex_unit_le F M _ hG (V1_le_rad _ c' hR (norm_unitTensorEnd_le (M := M) hR hq c))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (h₁ _) (h₁ _) (WeightedPlacedTensor.ex_nonneg _ _ _) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem ex_pair_comap (e : B ≃ A) (t u : End A) :
    (pair s (t.comap e) (u.comap e)).ex F G = (pair s t u).ex F G := by
  rw [← ex_pencil_one, ← ex_pencil_one, ex_pencil_comap F e s G (fun _ : Unit => t) fun _ : Unit => u]

private theorem pi_succ_img {q : ℕ} {M : Fin (q + 1) → Type} {e : ∀ i, End (M i)} {ψ : ∀ i, M i → ∀ l, (e i).X l}
    (h : ∀ i, Det (e i) (ψ i)) :
    (End.pi e).Img (((e 0).mul (End.pi fun i : Fin q => e i.succ)).comap (Fin.consEquiv M).symm) := by
  refine det_img (Det.pi h) (((h 0).mul (Det.pi fun i : Fin q => h i.succ)).comap _) ?_ ?_
    (Fin.sum_univ_succ fun i => (e i).w0).le
  · rintro ⟨i, l⟩
    induction i using Fin.cases with
    | zero => exact .inr ⟨.inl l, rfl⟩
    | succ i => exact .inr ⟨.inr ⟨i, l⟩, rfl⟩
  · rintro ⟨i, l⟩ ω ω' H
    induction i using Fin.cases with
    | zero => exact H (.inl l) rfl
    | succ i => exact H (.inr ⟨i, l⟩) rfl

theorem ex_pair_pi_le (hs : 0 ≤ s) (hG : 0 < G) {q : ℕ} {M : Fin q → Type} [∀ i, Fintype (M i)]
    {t u : ∀ i, End (M i)} {ψ : ∀ i, M i → ∀ l, (t i).X l} {ψ' : ∀ i, M i → ∀ l, (u i).X l}
    (ht : ∀ i, Det (t i) (ψ i)) (hu : ∀ i, Det (u i) (ψ' i)) :
    (pair s (End.pi t) (End.pi u)).ex F G ≤ ∏ i, (pair s (t i) (u i)).ex F G := by
  induction q with
  | zero =>
    have h : ∀ {e : ∀ i, End (M i)} {ψ : ∀ i, M i → ∀ l, (e i).X l}, (∀ i, Det (e i) (ψ i)) →
        (End.pi e).Img (End.plain _) := fun h =>
      det_img (Det.pi h) (Det.plain _) (fun l => l.1.elim0) (fun l => l.1.elim0)
        (by simp [End.pi, End.plain])
    refine (WeightedPlacedTensor.Img.ex_le F (pair_img (h ht) (h hu)) hG).trans_eq ?_
    have : Nonempty (∀ i, M i) := ⟨fun i => i.elim0⟩
    rw [ex_pair_plain F hs, Fin.prod_univ_zero]
  | succ q ih =>
    refine (WeightedPlacedTensor.Img.ex_le F (pair_img (pi_succ_img ht) (pi_succ_img hu)) hG).trans ?_
    rw [ex_pair_comap, ex_pair_mul, Fin.prod_univ_succ]
    exact mul_le_mul_of_nonneg_left (ih (fun i => ht i.succ) fun i => hu i.succ) (WeightedPlacedTensor.ex_nonneg _ _ _)

end AbcFoundations.Tiling.TileCover
