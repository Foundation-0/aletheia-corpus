import AbcConjecture.NumberFields.LiouvilleRule.Statements
import AbcConjecture.Foundations.Heights.Variables.MostPrimes
import AbcConjecture.Foundations.Heights.Variables.Basic

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.B
open AbcFoundations AbcFoundations.Heights AbcNumberFields.G
open AbcFoundations.WittJets (LatticeWord ExactnessPredicate Scale)

theorem sum_map_sub_le {α : Type} (l : List α) (F G : α → ℝ) (e : ℝ) (h : ∀ x ∈ l, |F x - G x| ≤ e) :
    |(l.map F).sum - (l.map G).sum| ≤ l.length * e := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have e1 : (List.map F (a :: l)).sum - (List.map G (a :: l)).sum =
        (F a - G a) + ((l.map F).sum - (l.map G).sum) := by
      simp only [List.map_cons, List.sum_cons]; ring
    rw [e1, List.length_cons]
    push_cast
    calc _ ≤ |F a - G a| + |(l.map F).sum - (l.map G).sum| := abs_add_le _ _
      _ ≤ e + l.length * e := add_le_add h1 h2
      _ = (l.length + 1) * e := by ring

theorem abs_sum_map_le {α : Type} (l : List α) (F : α → ℝ) (e : ℝ) (h : ∀ x ∈ l, |F x| ≤ e) :
    |(l.map F).sum| ≤ l.length * e := by
  have := sum_map_sub_le l F (fun _ => 0) e fun x hx => by rw [sub_zero]; exact h x hx
  have e0 : (l.map fun _ => (0 : ℝ)).sum = 0 := by simp
  rwa [e0, sub_zero] at this

theorem sum_map_div {α : Type} (l : List α) (F : α → ℝ) (c : ℝ) :
    (l.map fun f => F f / c).sum = (l.map F).sum / c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

theorem abs_mul_le₂ {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem abs_mul_le₃ {x y z X Y Z : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) : |x * y * z| ≤ X * Y * Z :=
  abs_mul_le₂ (abs_mul_le₂ hx hy) hz

theorem div_close {L D ℓ δ : ℝ} (hℓ : 0 < ℓ) (h : |L - ℓ * D| ≤ δ * ℓ) : |D - L / ℓ| ≤ δ := by
  have e : D - L / ℓ = (ℓ * D - L) / ℓ := by rw [sub_div, mul_div_cancel_left₀ _ hℓ.ne']
  rw [e, abs_div, abs_of_pos hℓ, div_le_iff₀ hℓ, abs_sub_comm]
  exact h

theorem div_ineq {α : Type} (l : List α) (c LP LT : α → ℝ) (A LK ℓ : ℝ) (hℓ : 0 < ℓ)
    (h : A * LK ≤ (l.map fun f => c f * (LP f + LT f)).sum) :
    A * (LK / ℓ) ≤ (l.map fun f => c f * (LP f / ℓ + LT f / ℓ)).sum := by
  have e : (l.map fun f => c f * (LP f / ℓ + LT f / ℓ)) = l.map fun f => c f * (LP f + LT f) / ℓ :=
    List.map_congr_left fun f _ => by ring
  rw [e, sum_map_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hℓ.le

theorem le_sum_map {α : Type} (l : List α) (F : α → ℕ) (a : α) (h : a ∈ l) : F a ≤ (l.map F).sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem key_ineq {α : Type} (l : List α) (a a' g xP xT DP DT : α → ℝ) (γ xK DK k ε η : ℝ)
    (hg : ∀ f ∈ l, 0 ≤ g f ∧ g f ≤ k) (ha : ∀ f ∈ l, 0 ≤ a f ∧ a f ≤ 2) (ha' : ∀ f ∈ l, |a' f - a f| ≤ ε)
    (hP : ∀ f ∈ l, |DP f - xP f| ≤ η) (hT : ∀ f ∈ l, |DT f - xT f| ≤ η)
    (hP1 : ∀ f ∈ l, |DP f| ≤ 1) (hT1 : ∀ f ∈ l, |DT f| ≤ 1) (hK1 : |DK| ≤ 1) (hK : |DK - xK| ≤ η)
    (hγ : 0 ≤ γ ∧ γ ≤ k) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (h : ((l.map fun f => a f * g f).sum - γ) * xK ≤ (l.map fun f => a f * g f * (xP f + xT f)).sum) :
    ((l.map fun f => a' f * g f).sum - γ) * DK ≤ (l.map fun f => a' f * g f * (DP f + DT f)).sum +
      ((l.length : ℝ) * (ε * k) + ((l.length : ℝ) * (2 * k) + k) * η +
        (l.length : ℝ) * (ε * k * 2 + 2 * k * (η + η))) := by
  have hk : 0 ≤ k := hγ.1.trans hγ.2
  have e1 : |(l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum| ≤ l.length * (ε * k) :=
    sum_map_sub_le l _ _ _ fun f hf => by
      rw [← sub_mul, abs_mul, abs_of_nonneg (hg f hf).1]
      exact mul_le_mul (ha' f hf) (hg f hf).2 (hg f hf).1 hε
  have e2 : |(l.map fun f => a f * g f).sum| ≤ l.length * (2 * k) :=
    abs_sum_map_le l _ _ fun f hf => by
      rw [abs_of_nonneg (mul_nonneg (ha f hf).1 (hg f hf).1)]
      exact mul_le_mul (ha f hf).2 (hg f hf).2 (hg f hf).1 (by norm_num)
  have e4 := sum_map_sub_le l (fun f => a' f * g f * (DP f + DT f)) (fun f => a f * g f * (xP f + xT f))
    (ε * k * 2 + 2 * k * (η + η)) fun f hf => by
      have ee : a' f * g f * (DP f + DT f) - a f * g f * (xP f + xT f) =
          (a' f - a f) * g f * (DP f + DT f) + a f * g f * ((DP f - xP f) + (DT f - xT f)) := by ring
      have hg' : |g f| ≤ k := by rw [abs_of_nonneg (hg f hf).1]; exact (hg f hf).2
      have ha2 : |a f| ≤ 2 := by rw [abs_of_nonneg (ha f hf).1]; exact (ha f hf).2
      have hs : |DP f + DT f| ≤ 2 := (abs_add_le _ _).trans (by linarith [hP1 f hf, hT1 f hf])
      have hd : |(DP f - xP f) + (DT f - xT f)| ≤ η + η := (abs_add_le _ _).trans (add_le_add (hP f hf) (hT f hf))
      rw [ee]
      exact (abs_add_le _ _).trans (add_le_add (abs_mul_le₃ (ha' f hf) hg' hs) (abs_mul_le₃ ha2 hg' hd))
  have e3a : |((l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum) * DK| ≤ l.length * (ε * k) * 1 :=
    abs_mul_le₂ e1 hK1
  have hsγ : |(l.map fun f => a f * g f).sum - γ| ≤ l.length * (2 * k) + k := by
    rw [abs_le] at e2 ⊢; constructor <;> linarith [hγ.1, hγ.2]
  have e3b := abs_mul_le₂ hsγ hK
  have ee3 : ((l.map fun f => a' f * g f).sum - γ) * DK - ((l.map fun f => a f * g f).sum - γ) * xK =
      ((l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum) * DK +
        ((l.map fun f => a f * g f).sum - γ) * (DK - xK) := by ring
  rw [abs_le] at e3a e3b e4
  nlinarith [e3a.1, e3a.2, e3b.1, e3b.2, e4.1, e4.2]

def hyperfilterRegime (J : ℕ → ℝ) (hJ : Tendsto J atTop atTop) (n : ℕ) : Regime :=
  ⟨hyperfilter ℕ, by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite, J, hJ, n⟩

def seqPoints {V ι : Type} (y : ℕ → V → ι → ℤ) : V → ι → IntegerSeq := fun v l i => y i v l

theorem sz_mem {R : Regime} {z : ℕ → ℝ} {b c : ℝ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), b * R.J i ≤ z i ∧ z i ≤ c * R.J i) (hb : 0 ≤ b) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.sz z)) ∧ b ≤ R.sz z ∧ R.sz z ≤ c := by
  have hb' : ∀ᶠ i in (R.U : Filter ℕ), b ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h, (Regime.tendsto_J (R := R)).eventually_gt_atTop 0] with i hi hJ
    exact ⟨(le_div_iff₀ hJ).2 hi.1, (div_le_iff₀ hJ).2 hi.2⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.sz z)) :=
    Regime.tendsto_lim (C := c) (hb'.mono fun i hi => (abs_of_nonneg (hb.trans hi.1)).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb'.mono fun _ hi => hi.1), le_of_tendsto ht (hb'.mono fun _ hi => hi.2)⟩

theorem sz_small {R : Regime} {z : ℕ → ℝ} (h0 : ∀ i, 0 ≤ z i) (h : ∀ i : ℕ, (i : ℝ) * z i ≤ R.J i)
    (hJ : ∀ i : ℕ, (i : ℝ) ≤ R.J i) : R.sz z = 0 := by
  unfold Regime.sz
  refine Regime.lim_eq ?_
  have hU1 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ i := (eventually_ge_atTop 1).filter_mono R.hU
  refine squeeze_zero' ?_ ?_ (tendsto_one_div_atTop_nhds_zero_nat.mono_left R.hU)
  · filter_upwards [hU1] with i hi
    exact div_nonneg (h0 i) ((Nat.cast_nonneg i).trans (hJ i))
  · filter_upwards [hU1] with i hi
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hJ' : 0 < R.J i := lt_of_lt_of_le (by linarith) (hJ i)
    rw [div_le_div_iff₀ hJ' (by linarith)]
    linarith [h i]

theorem abs_le_exp_lp (x : ℤ) : |(x : ℝ)| ≤ Real.exp (lp x) := by
  rw [lp, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]; exact le_max_right _ _

theorem exp_of_lp {R : Regime} (u : IntegerSeq) (C : ℝ) (h : ∀ i, lp (u i) ≤ C * R.J i) : R.Exp u :=
  ⟨C, Eventually.of_forall fun i => by
    have := (abs_le_exp_lp (u i)).trans (Real.exp_le_exp.2 (h i))
    simpa [Int.cast_abs] using this⟩

theorem log_toNat {x : ℤ} (hx : 0 < x) : Real.log ((x.toNat : ℕ) : ℝ) = lp x := by
  have h1 : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx.le
  have h1' : (1 : ℤ) ≤ x := by omega
  have h2 : (1 : ℝ) ≤ x := by exact_mod_cast h1'
  rw [h1, lp, abs_of_pos (by linarith), max_eq_right h2]

theorem abs_dr_le_one {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x x' : LatticeWord (Letter ι V)) : |dr p dep N y x x'| ≤ 1 := by
  unfold dr
  generalize x.eval (mir p dep N y) = A
  generalize x'.eval (mir p dep N y) = B
  have h1 : Module.finrank (JetTheory.Kb p) B ≤ Module.finrank (JetTheory.Kb p) ↥(A ⊔ B) :=
    Submodule.finrank_mono le_sup_right
  have h2 := Submodule.finrank_le (A ⊔ B)
  have h1' := (Nat.cast_le (α := ℝ)).2 h1
  have h2' := (Nat.cast_le (α := ℝ)).2 h2
  have h0 := Nat.cast_nonneg (α := ℝ) (Module.finrank (JetTheory.Kb p) B)
  rw [abs_le, WittJets.relativeFinrank]
  constructor
  · exact le_trans (by norm_num) (div_nonneg (by linarith) (Nat.cast_nonneg _))
  · exact div_le_one_of_le₀ (by linarith) (Nat.cast_nonneg _)

theorem eventually_list {α β : Type} {F : Filter β} (l : List α) {P : α → β → Prop}
    (h : ∀ a ∈ l, ∀ᶠ x in F, P a x) : ∀ᶠ x in F, ∀ a ∈ l, P a x := by
  induction l with
  | nil => exact Eventually.of_forall fun _ a ha => by simp at ha
  | cons b l ih =>
    filter_upwards [h b List.mem_cons_self, ih fun a ha => h a (List.mem_cons_of_mem _ ha)] with x hb hl
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    exacts [hb, hl a ha]

theorem pairwise_forall {α β : Type} {l : List α} {P : β → α → α → Prop} (h : ∀ b, l.Pairwise (P b)) :
    l.Pairwise (fun x x' => ∀ b, P b x x') := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    exact List.pairwise_cons.2 ⟨fun x hx b => (List.pairwise_cons.1 (h b)).1 x hx,
      ih fun b => (List.pairwise_cons.1 (h b)).2⟩

def pairs (T : Template) : List (LatticeWord (Letter T.ι T.V) × LatticeWord (Letter T.ι T.V)) :=
  T.rules.flatMap fun r => (r.S, r.K T.o) :: r.pl.flatMap fun f => [(r.S, f.P), (r.S, .atom (.t r.z {f.ϖ} r.θ))]

theorem mem_pairs_K {T : Template} {r : Rule T.ι T.V} (hr : r ∈ T.rules) : (r.S, r.K T.o) ∈ pairs T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_self⟩
theorem mem_pairs_P {T : Template} {r : Rule T.ι T.V} (hr : r ∈ T.rules) {f : RulePlace T.ι T.V} (hf : f ∈ r.pl) :
    (r.S, f.P) ∈ pairs T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, List.mem_cons_self⟩)⟩
theorem mem_pairs_t {T : Template} {r : Rule T.ι T.V} (hr : r ∈ T.rules) {f : RulePlace T.ι T.V} (hf : f ∈ r.pl) :
    (r.S, LatticeWord.atom (Letter.t r.z {f.ϖ} r.θ)) ∈ pairs T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf,
    List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)⟩

theorem K_parts {T : Template} (hT : T.IsWellFormedTemplate) {r : Rule T.ι T.V} (hr : r ∈ T.rules) :
    (0 ≤ r.γ ∧ r.γ ≤ T.k) ∧ ∀ f ∈ r.pl, f.P.All (Letter.IsBoundedAdmissibleLetter T.k) ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ T.k := by
  obtain ⟨-, hK, -⟩ := hT.rule r hr
  obtain ⟨h0, hl⟩ := (LatticeWord.all_sups _ _ _).1 hK
  refine ⟨⟨h0.1.2.2.1, h0.1.2.2.2⟩, fun f hf => ?_⟩
  have h := hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)
  exact ⟨h.1.mono fun a ha => ha.1, h.2.1.2.1, h.2.1.2.2⟩

theorem letter_ok_of_mem_pairs {T : Template} (hT : T.IsWellFormedTemplate) :
    ∀ q ∈ pairs T, q.1.All (Letter.IsBoundedAdmissibleLetter T.k) ∧ q.2.All (Letter.IsBoundedAdmissibleLetter T.k) := by
  intro q hq
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨hS, hK, -⟩ := hT.rule r hr
  rcases List.mem_cons.1 hq with rfl | hq
  · exact ⟨hS, hK.mono fun a ha => ha.1⟩
  · obtain ⟨f, hf, hq⟩ := List.mem_flatMap.1 hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨hS, ((K_parts hT hr).2 f hf).1⟩
    · rw [List.mem_singleton] at hq
      subst hq
      exact ⟨hS, ⟨Finset.singleton_nonempty _, hS.2⟩⟩

section Pts
variable {T : Template} (hT : T.IsWellFormedTemplate) {J : ℕ → ℝ} (hJ : Tendsto J atTop atTop) {y : ℕ → T.V → T.ι → ℤ}
  (hV : ∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i))
include hT hV

theorem lp_le_two (i : ℕ) (v : T.V) (l : T.ι) : lp (y i v l) ≤ 2 * J i := by
  have hk0 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have hJ0 : 0 ≤ J i := (Nat.cast_nonneg i).trans (hV i).1
  have ht := (hT.tau l).2
  have hk1 : (0 : ℝ) < 1 / T.k := one_div_pos.2 hk0
  exact ((hV i).2.adm v l).trans (mul_le_mul_of_nonneg_right (by linarith) hJ0)

theorem adm_pts (v : T.V) : Admissible (hyperfilterRegime J hJ T.n) T.τ (seqPoints y v) := by
  intro l
  have hk0 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have hk1 : (0 : ℝ) < 1 / T.k := one_div_pos.2 hk0
  refine ⟨exp_of_lp _ 2 fun i => lp_le_two hT hV i v l, ?_⟩
  have := (sz_mem (R := hyperfilterRegime J hJ T.n) (z := fun i => lp (y i v l)) (b := 0) (c := T.τ l - 1 / T.k)
    (Eventually.of_forall fun i => ⟨by rw [zero_mul]; exact Real.log_nonneg (le_max_left _ _),
      (hV i).2.adm v l⟩) le_rfl).2.2
  exact lt_of_le_of_lt this (by linarith)

theorem small_pts (v : T.V) (hv : v ∈ T.small) : G.RateZero (hyperfilterRegime J hJ T.n) (seqPoints y v) := fun l =>
  ⟨exp_of_lp _ 2 fun i => lp_le_two hT hV i v l,
    sz_small (fun i => Real.log_nonneg (le_max_left _ _)) (fun i => (hV i).2.small v hv l) fun i => (hV i).1⟩

theorem zero_pts : seqPoints y T.o = 0 := by
  funext l i
  show y i T.o l = 0
  rw [(hV i).2.zero]
  rfl

theorem wt_pts {r : Rule T.ι T.V} (hr : r ∈ T.rules) (l : T.ι) :
    r.ω l = T.τ l ∨ r.ω l = 0 ∧ seqPoints y r.z l = 0 := by
  by_cases h : r.ω l = T.τ l
  · exact Or.inl h
  · exact Or.inr ⟨(((hV 0).2.wt r hr l).resolve_left h).1,
      funext fun i => (((hV i).2.wt r hr l).resolve_left h).2⟩

theorem pos_pts {r : Rule T.ι T.V} (hr : r ∈ T.rules) {f : RulePlace T.ι T.V} (hf : f ∈ r.pl) (i : ℕ) :
    0 < y i r.z f.ϖ :=
  (((hV i).2.placeConditions r hr).1 f hf).1

theorem depth_pts {r : Rule T.ι T.V} (hr : r ∈ T.rules) {f : RulePlace T.ι T.V} (hf : f ∈ r.pl) :
    Tendsto (fun i => lp (y i r.z f.ϖ) / J i) ((hyperfilterRegime J hJ T.n).U : Filter ℕ)
        (𝓝 ((LimitPlaceIndex.fin (placeSeq (seqPoints y) r.z f.ϖ)).depth (hyperfilterRegime J hJ T.n))) ∧
      1 / (T.k : ℝ) ≤ (LimitPlaceIndex.fin (placeSeq (seqPoints y) r.z f.ϖ)).depth (hyperfilterRegime J hJ T.n) ∧
      (LimitPlaceIndex.fin (placeSeq (seqPoints y) r.z f.ϖ)).depth (hyperfilterRegime J hJ T.n) ≤ (T.τ f.ϖ - 1 / T.k) / 2 := by
  have hk0 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have e : (LimitPlaceIndex.fin (placeSeq (seqPoints y) r.z f.ϖ)).depth (hyperfilterRegime J hJ T.n) = (hyperfilterRegime J hJ T.n).sz fun i => lp (y i r.z f.ϖ) := by
    unfold LimitPlaceIndex.depth
    congr 1
    funext i
    exact log_toNat (pos_pts hT hV hr hf i)
  have hb : ∀ i, 1 / (T.k : ℝ) * (hyperfilterRegime J hJ T.n).J i ≤ lp (y i r.z f.ϖ) ∧
      lp (y i r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) / 2 * (hyperfilterRegime J hJ T.n).J i := by
    intro i
    obtain ⟨-, h1, h2⟩ := ((hV i).2.placeConditions r hr).1 f hf
    show 1 / (T.k : ℝ) * J i ≤ _ ∧ _ ≤ (T.τ f.ϖ - 1 / T.k) / 2 * J i
    constructor
    · rw [one_div_mul_eq_div]; exact h1
    · linarith
  rw [e]
  exact sz_mem (Eventually.of_forall hb) (one_div_pos.2 hk0).le

theorem placeSeq_ok_hyperfilterRegime {r : Rule T.ι T.V} (hr : r ∈ T.rules) {f : RulePlace T.ι T.V} (hf : f ∈ r.pl) :
    (LimitPlaceIndex.fin (placeSeq (seqPoints y) r.z f.ϖ)).IsAdmissiblePlace (hyperfilterRegime J hJ T.n) := by
  have hk0 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  refine ⟨?_, ?_, fun _ h => by cases h⟩
  · filter_upwards [(eventually_ge_atTop 1).filter_mono (hyperfilterRegime J hJ T.n).hU] with i hi
    show 2 ≤ (y i r.z f.ϖ).toNat
    have hp := pos_pts hT hV hr hf i
    obtain ⟨-, h1, -⟩ := ((hV i).2.placeConditions r hr).1 f hf
    by_contra hlt
    have h1' : y i r.z f.ϖ = 1 := by omega
    rw [h1'] at h1
    have e1 : lp 1 = 0 := by simp [lp]
    rw [e1] at h1
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have : 0 < J i / T.k := div_pos (by linarith [(hV i).1]) hk0
    linarith
  · refine exp_of_lp _ 2 fun i => ?_
    show lp (((y i r.z f.ϖ).toNat : ℕ) : ℤ) ≤ 2 * J i
    rw [Int.toNat_of_nonneg (pos_pts hT hV hr hf i).le]
    exact lp_le_two hT hV i _ _

theorem disj_pts {r : Rule T.ι T.V} (hr : r ∈ T.rules) :
    r.pl.Pairwise (fun f f' => (LimitPlaceIndex.fin (placeSeq (seqPoints y) r.z f.ϖ)).Disj (hyperfilterRegime J hJ T.n) (.fin (placeSeq (seqPoints y) r.z f'.ϖ))) := by
  have hpw := pairwise_forall (fun i => ((hV i).2.placeConditions r hr).2)
  refine hpw.imp_of_mem @fun f f' hf hf' h => ?_
  show ∀ᶠ i in ((hyperfilterRegime J hJ T.n).U : Filter ℕ), Nat.Coprime (placeSeq (seqPoints y) r.z f.ϖ i) (placeSeq (seqPoints y) r.z f'.ϖ i)
  refine Eventually.of_forall fun i => ?_
  show Nat.Coprime (y i r.z f.ϖ).toNat (y i r.z f'.ϖ).toNat
  rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg (pos_pts hT hV hr hf i).le,
    Int.toNat_of_nonneg (pos_pts hT hV hr hf' i).le]
  exact h i

end Pts

theorem rule_at {T : Template} (hT : T.IsWellFormedTemplate) {r : Rule T.ι T.V} (hr : r ∈ T.rules) {𝔏 : Type} [RkLat 𝔏]
    (ev : LatticeWord (Letter T.ι T.V) → 𝔏) (D : LatticeWord (Letter T.ι T.V) → LatticeWord (Letter T.ι T.V) → ℝ)
    (hD : ∀ x x', |D x x'| ≤ 1) (a a' : RulePlace T.ι T.V → ℝ) {ℓ δ : ℝ} {m : ℕ} (hℓ : 0 < ℓ)
    (hp : ∀ q ∈ pairs T, |ValLat.rel (ev q.1) (ev q.2) - ℓ * D q.1 q.2| ≤ δ * ℓ)
    (hrule : ((r.pl.map fun f => a f * f.g).sum - r.γ) * ValLat.rel (ev r.S) (ev (r.K T.o)) ≤
      (r.pl.map fun f => a f * f.g *
        (ValLat.rel (ev r.S) (ev f.P) + ValLat.rel (ev r.S) (ev (.atom (.t r.z {f.ϖ} r.θ))))).sum)
    (hd : ∀ f ∈ r.pl, |a' f - a f| ≤ δ)
    (ha : ∀ f ∈ r.pl, 1 / (T.k : ℝ) ≤ a f ∧ a f ≤ (T.τ f.ϖ - 1 / T.k) / 2)
    (hδdef : δ = 1 / (10 * T.k * T.k * (m + 1))) (hm : m = (T.rules.map fun r => r.pl.length).sum) :
    ((r.pl.map fun f => a' f * f.g).sum - r.γ) * D r.S (r.K T.o) ≤
      (r.pl.map fun f => a' f * f.g * (D r.S f.P + D r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / T.k := by
  have hk0 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have hk1 : (0 : ℝ) < 1 / T.k := one_div_pos.2 hk0
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hlen : (r.pl.length : ℝ) ≤ m := by rw [hm]; exact_mod_cast le_sum_map T.rules (fun r => r.pl.length) r hr
  have hKp := K_parts hT hr
  have hθ := (hT.rule r hr).1.2
  have ap : ∀ q ∈ pairs T, |D q.1 q.2 - ValLat.rel (ev q.1) (ev q.2) / ℓ| ≤ δ := fun q hq => div_close hℓ (hp q hq)
  have hτ2 : ∀ l, (T.τ l : ℝ) < 2 := fun l => lt_of_le_of_lt (hT.tau l).2 (by linarith)
  have key := key_ineq r.pl a a' (fun f => f.g) (fun f => ValLat.rel (ev r.S) (ev f.P) / ℓ)
    (fun f => ValLat.rel (ev r.S) (ev (.atom (.t r.z {f.ϖ} r.θ))) / ℓ)
    (fun f => D r.S f.P) (fun f => D r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (ValLat.rel (ev r.S) (ev (r.K T.o)) / ℓ) (D r.S (r.K T.o)) T.k δ δ
    (fun f hf => ⟨((hT.rule r hr).2.2 f hf).2, by linarith [((hKp.2 f hf).2.2), hθ.1]⟩)
    (fun f hf => ⟨hk1.le.trans (ha f hf).1, by linarith [(ha f hf).2, hτ2 f.ϖ]⟩)
    hd (fun f hf => ap _ (mem_pairs_P hr hf)) (fun f hf => ap _ (mem_pairs_t hr hf))
    (fun f hf => hD _ _) (fun f hf => hD _ _) (hD _ _)
    (ap _ (mem_pairs_K hr)) hKp.1 hδ.le hδ.le
    (div_ineq r.pl (fun f => a f * f.g) _ _ _ _ ℓ hℓ hrule)
  refine key.trans (add_le_add le_rfl ?_)
  have e1 : (r.pl.length : ℝ) * (δ * T.k) + ((r.pl.length : ℝ) * (2 * T.k) + T.k) * δ +
      (r.pl.length : ℝ) * (δ * T.k * 2 + 2 * T.k * (δ + δ)) = δ * (T.k * (9 * r.pl.length + 1)) := by ring
  have e2 : δ * (T.k * (10 * ((m : ℝ) + 1))) = 1 / T.k := by
    rw [hδdef]; field_simp
  rw [e1, ← e2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hk0.le) hδ.le

theorem holdsAlongSequencesOf_holds (X : ExactnessPredicate) : HoldsAlongSequencesOf X := by
  intro hL hA hR T hT J y M hV
  have hk0 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have hk1 : (0 : ℝ) < 1 / T.k := one_div_pos.2 hk0
  have hV' : ∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i) := fun i => ⟨(hV i).1, (hV i).2.1⟩
  have hJ : Tendsto J atTop atTop := tendsto_atTop_mono (fun i => (hV i).1) tendsto_natCast_atTop_atTop
  have hτ2 : ∀ l, (T.τ l : ℝ) < 2 := fun l => lt_of_le_of_lt (hT.tau l).2 (by linarith)
  have hτ' : ∀ l, 0 < T.τ l ∧ T.τ l < 2 := fun l =>
    ⟨by exact_mod_cast lt_of_lt_of_le (by positivity) (hT.tau l).1, by exact_mod_cast hτ2 l⟩
  obtain ⟨W⟩ := hL (hyperfilterRegime J hJ T.n) T.dep T.τ hT.ne (fun l => hT.dep l) hτ'
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (T.rules.map fun r => r.pl.length).sum := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 1 / (10 * T.k * T.k * (m + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  obtain ⟨s, hs⟩ := hA (hyperfilterRegime J hJ T.n) T.dep T.τ W T.k (seqPoints y) (pairs T) δ hT.ne (fun l => hT.dep l)
    (fun l => (hτ' l).1) (adm_pts hT hJ hV') (letter_ok_of_mem_pairs hT) hδ
  have hrl := fun r (hr : r ∈ T.rules) => hR (hyperfilterRegime J hJ T.n) T.dep T.τ W s T.k (seqPoints y) T.o T.small r hT.ne
    (fun l => hT.dep l) hτ' (adm_pts hT hJ hV') (zero_pts hT hV') (small_pts hT hJ hV') (hT.rule r hr).1
    (hT.rule r hr).2.1 (wt_pts hT hV' hr)
    (fun f hf => ⟨((hT.rule r hr).2.2 f hf).1, ((hT.rule r hr).2.2 f hf).2, pos_pts hT hV' hr hf,
      placeSeq_ok_hyperfilterRegime hT hJ hV' hr hf, lt_of_lt_of_le hk1 (depth_pts hT hJ hV' hr hf).2.1,
      by linarith [(depth_pts hT hJ hV' hr hf).2.2]⟩) (disj_pts hT hJ hV' hr)
  have hU : ∀ᶠ i in ((hyperfilterRegime J hJ T.n).U : Filter ℕ), ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      |lp (y i r.z f.ϖ) / J i - (LimitPlaceIndex.fin (placeSeq (seqPoints y) r.z f.ϖ)).depth (hyperfilterRegime J hJ T.n)| ≤ δ := by
    refine eventually_list T.rules (P := fun r i => ∀ f ∈ r.pl,
      |lp (y i r.z f.ϖ) / J i - (LimitPlaceIndex.fin (placeSeq (seqPoints y) r.z f.ϖ)).depth (hyperfilterRegime J hJ T.n)| ≤ δ) fun r hr => ?_
    refine eventually_list r.pl (P := fun f i =>
      |lp (y i r.z f.ϖ) / J i - (LimitPlaceIndex.fin (placeSeq (seqPoints y) r.z f.ϖ)).depth (hyperfilterRegime J hJ T.n)| ≤ δ) fun f hf => ?_
    exact (Metric.tendsto_nhds.1 (depth_pts hT hJ hV' hr hf).1 δ hδ).mono fun i hi => by
      rw [Real.dist_eq] at hi; exact hi.le
  have hevd := (hyperfilterRegime J hJ T.n).tendsto_fst_mostPrimes.eventually hU
  have hnd := (hyperfilterRegime J hJ T.n).mostPrimes_not_dvd M (exp_of_lp M T.k fun i => (hV i).2.2.2)
    (Eventually.of_forall fun i => (hV i).2.2.1)
  have norms_le_uniformBound := (W.big.const_mul_atTop s.N_pos).eventually_ge_atTop ((T.k : ℝ) + 1)
  obtain ⟨p, ⟨ℓ, hℓ, hp⟩, hd, hndv, hsm, hbg⟩ := (hs.and (hevd.and (hnd.and ((W.small s.N).and norms_le_uniformBound)))).exists
  have hN1 : (1 : ℝ) ≤ s.N * W.σ p := by linarith
  have hpk : (T.k : ℝ) + 1 ≤ ((p.2 : ℕ) : ℝ) := hbg.trans ((le_self_pow₀ hN1 three_ne_zero).trans hsm)
  refine ⟨p.1, (p.2 : ℕ), ⟨p.2.2⟩, s.N * W.σ p, hndv, ?_, by linarith, hsm, ?_⟩
  · have : (T.k : ℝ) < ((p.2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  intro r hr
  exact rule_at hT hr (W.eval s (seqPoints y)) (dr (p.2 : ℕ) T.dep (s.N * W.σ p) (y p.1)) (fun x x' => abs_dr_le_one _ _ _ _ _ _)
    (fun f => (LimitPlaceIndex.fin (placeSeq (seqPoints y) r.z f.ϖ)).depth (hyperfilterRegime J hJ T.n)) (fun f => lp (y p.1 r.z f.ϖ) / J p.1) hℓ hp
    (hrl r hr) (fun f hf => hd r hr f hf) (fun f hf => (depth_pts hT hJ hV' hr hf).2) hδdef hm

end AbcNumberFields.B
