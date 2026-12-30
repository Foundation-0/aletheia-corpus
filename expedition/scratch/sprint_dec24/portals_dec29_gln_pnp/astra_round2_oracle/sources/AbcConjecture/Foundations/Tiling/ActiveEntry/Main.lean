module

public import AbcConjecture.Foundations.Tiling.ActiveEntry.Compactness
public import AbcConjecture.Foundations.Tiling.ActiveEntry.NormalForm
public import AbcConjecture.Foundations.Tiling.ActiveEntry.Pairs

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.ActiveEntry
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] {D : CapData B} {ε γ₀ G : ℝ} {R : Set E2}
  (F : Flat) (hD : D.Good ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.vert b ⊆ R)

def activePlaceInRegion (y : V → R) : V ⊕ D.A ⊕ D.J ⊕ D.J → R :=
  Sum.elim y (Sum.elim (fun a => ⟨D.pos a, pos_mem hR a⟩)
    (Sum.elim (fun j => ⟨D.pos (D.kv j), pos_mem hR _⟩) fun j => ⟨D.xp j, pairPoint_mem hD hc hR j⟩))

theorem val_comp_activePlaceInRegion (y : V → R) : Subtype.val ∘ activePlaceInRegion hD hc hR y = D.actPlace (Subtype.val ∘ y) := by
  funext p
  rcases p with v | a | j | j <;> rfl

theorem sum_I_move (hG : 0 < G) (ψ : NodeObjectPoint (R ⊕ D.J) B G) {F' : PFun (R ⊕ D.J)} (hF' : ψ.Extends F' id id)
    (y : V → R) (t : D.J → Set.Icc (0 : ℝ) 1) :
    ∑ b, ((ψ.comap .inl).I b fun h : {h // holderNode D h = b} => holderPlaceInRegion hD hc hR t h) ≤
      (∑ b, ψ.I b fun h : {h // holderNode D h = b} => Sum.map (activePlaceInRegion hD hc hR y) id (hpar D h)) +
        ∑ j, F'.d (.inr j) (.inl (holderPlaceInRegion hD hc hR t (.inr j))) := by
  refine (sum_le_sum fun b _ => ψ.I_move hG hF' b
    (fun h : {h // holderNode D h = b} => Sum.map (activePlaceInRegion hD hc hR y) id (hpar D h)) _).trans (le_of_eq ?_)
  rw [sum_add_distrib, add_right_inj]
  refine (Fintype.sum_fiberwise (holderNode D) fun h =>
    F'.d (Sum.map (activePlaceInRegion hD hc hR y) id (hpar D h)) (.inl (holderPlaceInRegion hD hc hR t h))).trans ?_
  rw [Fintype.sum_sum_type, sum_eq_zero, zero_add]
  · rfl
  · exact fun a _ => F'.d_self _

include hD in
theorem deficit_le_sum (t : D.J → Set.Icc (0 : ℝ) 1) : deficit D (fun j => t j) ≤ ∑ j, t j * D.γ j := by
  rw [← sum_fiberwise univ D.pairNode]
  exact sum_le_sum fun b _ => by linarith [hD.lin (fun j => t j) (fun j => (t j).2) b]

variable {Lb Dm : Type} {Dc : D.J → Type} [Fintype Lb] [Nonempty Lb] [Fintype Dm] [Nonempty Dm]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

theorem exists_le_val_obj (hG : 0 < G) {T : Fam B Z W V X} (h0 : T ≠ 0) (y : V → R) {κ lam M ρ : ℝ}
    (hlam : Real.log (Fintype.card Lb) = lam) (hM : Real.log (Fintype.card Dm) = M) (hκ : κ ≤ lam) (hρ : 0 < ρ)
    (ha : ∀ j, M + (lam - κ) * D.γ j / D.len j - ρ ≤ Real.log (Fintype.card (Dc j)))
    (hMl : ∀ j, ρ + lam * (D.len j / (4 * ρ) + 1 / 2) ≤ M)
    (ψ : NodeObjectPoint (R ⊕ D.J) B G) (hψ : ψ.Extends F.toPFun Subtype.val Sum.inl) : ∃ t : D.J → Set.Icc (0 : ℝ) 1,
      lam * ∑ b, HalfPerimeter (D.vert b) + M * ∑ j, D.len j +
        ((ψ.comap .inl).val T y + lam * ∑ b, excess hD hc hR (ψ.comap .inl) t b) - κ * deficit D (fun j => t j) -
        ρ * ∑ j, (D.len j + lam) ≤ ψ.val (obj D Lb Dm Dc T) (Sum.map (activePlaceInRegion hD hc hR y) id) := by
  obtain ⟨F', hF'⟩ := ψ.exists_placedFunctional_extends hG
  have hlam0 : 0 ≤ lam := hlam ▸ Real.log_natCast_nonneg _
  have hd : ∀ p q : R, F'.d (.inl p) (.inl q) = dist (p : E2) q := fun p q => by
    have hval : F'.comap Sum.inl = F.toPFun.comap Subtype.val :=
      PFun.ext (funext fun x => (hF' x.T (Sum.inl ∘ x.y)).symm.trans (hψ x.T x.y))
    rw [← PFun.comap_d, hval, PFun.comap_d, F.eucl]
  have hpair : ∀ j, ∃ t : Set.Icc (0 : ℝ) 1,
      M * D.len j + t * ((lam - κ) * D.γ j) - (ρ * D.len j + lam * ρ) +
        lam * F'.d (.inr j) (.inl (holderPlaceInRegion hD hc hR (fun _ => t) (.inr j))) ≤
      F'.d (.inl (activePlaceInRegion hD hc hR y (.inr (.inr (.inl j))))) (.inr j) * Real.log (Fintype.card (Dc j)) +
        F'.d (.inr j) (.inl (activePlaceInRegion hD hc hR y (.inr (.inr (.inr j))))) * M := fun j => by
    refine exists_pair F' _ _ _ (fun t => .inl (holderPlaceInRegion hD hc hR (fun _ => t) (.inr j))) (hD.len_pos j) (hd _ _)
      (fun t => ?_) hρ (ha j) (mul_nonneg (sub_nonneg.2 hκ) (hD.γ_nonneg j)) hρ.le hlam0 (hMl j)
    rw [hd, hd]
    refine ⟨(dist_left_lineMap _ _ _).trans ?_, (dist_lineMap_right _ _ _).trans ?_⟩
    · rw [Real.norm_of_nonneg t.2.1]
      rfl
    · rw [Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
      rfl
  choose t ht using hpair
  refine ⟨t, le_trans ?_ (le_val_obj D Lb Dm Dc hG ψ hF' h0 _)⟩
  have h1 := sum_le_sum fun j (_ : j ∈ univ) => ht j
  have h2 := mul_le_mul_of_nonneg_left (sum_I_move hD hc hR hG ψ hF' y t) hlam0
  have h3 := mul_le_mul_of_nonneg_left (deficit_le_sum hD t) (sub_nonneg.2 hκ)
  have e1 : ∑ j, (M * D.len j + t j * ((lam - κ) * D.γ j) - (ρ * D.len j + lam * ρ) +
      lam * F'.d (.inr j) (.inl (holderPlaceInRegion hD hc hR (fun _ => t j) (.inr j)))) =
      M * ∑ j, D.len j + (lam - κ) * ∑ j, t j * D.γ j - ρ * ∑ j, (D.len j + lam) +
        lam * ∑ j, F'.d (.inr j) (.inl (holderPlaceInRegion hD hc hR t (.inr j))) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [show holderPlaceInRegion hD hc hR (fun _ => t j) (.inr j) = holderPlaceInRegion hD hc hR t (.inr j) from rfl]
    ring
  have e2 : (ψ.comap .inl).val T y = ψ.val T fun v => Sum.map (activePlaceInRegion hD hc hR y) id (.inl (.inl v)) := rfl
  rw [e1] at h1
  simp only [excess, deficit, sum_sub_distrib] at h3 ⊢
  rw [hlam, hM, e2]
  simp only [Sum.map_inl, Sum.map_inr, id] at h1 h2 ⊢
  linarith

theorem exists_dims (hD : D.Good ε γ₀) {κ lam ρ : ℝ} (hκ : κ ≤ lam) (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, ρ + lam * (D.len j / (4 * ρ) + 1 / 2) ≤ Real.log m) ∧ ∃ d : D.J → ℕ, ∀ j, 0 < d j ∧
      Real.log m + (lam - κ) * D.γ j / D.len j - ρ ≤ Real.log (d j) ∧
      Real.log (d j) ≤ Real.log m + (lam - κ) * D.γ j / D.len j := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 := eventually_all.2 fun j => hlog.eventually_ge_atTop (ρ + lam * (D.len j / (4 * ρ) + 1 / 2))
  obtain ⟨m, hm0, hm1, hm2⟩ := ((eventually_gt_atTop 0).and (h1.and (eventually_dim hρ))).exists
  choose d hd using fun j => hm2 ((lam - κ) * D.γ j / D.len j)
    (div_nonneg (mul_nonneg (sub_nonneg.2 hκ) (hD.γ_nonneg j)) (hD.len_pos j).le)
  exact ⟨m, hm0, hm1, d, hd⟩

section tables
variable {n : ℕ} (u : B → (Fin n → Z × Lb) → Fin n → W) (θ : B → (Fin n → Z × Lb) → ℚ)
  (φ : D.J → (∀ p, Fin n → objLegs D Lb Dm Dc X p) → ℚ) (x₀ : ∀ p, Fin n → objLegs D Lb Dm Dc X p)

private theorem log_card_fun (A : Type) [Fintype A] (n : ℕ) [inst : Fintype (Fin n → A)] :
    Real.log (Fintype.card (Fin n → A)) = n * Real.log (Fintype.card A) := by
  rw [Subsingleton.elim inst Pi.instFintype, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

theorem sum_idle_tablesOf_eq : ∑ b, (tablesOf u θ φ x₀).idle b =
    n * (Real.log (Fintype.card Lb) * ∑ b, HalfPerimeter (D.vert b) + Real.log (Fintype.card Dm) * ∑ j, D.len j) := by
  have h1 : Real.log (Fintype.card (tablesOf u θ φ x₀).Lb) = n * Real.log (Fintype.card Lb) := log_card_fun ..
  have h2 : Real.log (Fintype.card (tablesOf u θ φ x₀).Dm) = n * Real.log (Fintype.card Dm) := log_card_fun ..
  simp only [Tables.idle, h1, h2, sum_add_distrib, ← mul_sum, sum_fiberwise]
  ring

theorem le_slack_tablesOf (hD : D.Good ε γ₀) {κ : ℝ} (ha : ∀ j, Real.log (Fintype.card (Dc j)) ≤
    Real.log (Fintype.card Dm) + (Real.log (Fintype.card Lb) - κ) * D.γ j / D.len j) (i : D.C) :
    κ * n * D.capγ i ≤ (tablesOf u θ φ x₀).slack i := by
  have h1 : Real.log (Fintype.card (tablesOf u θ φ x₀).Lb) = n * Real.log (Fintype.card Lb) := log_card_fun ..
  have h2 : Real.log (Fintype.card (tablesOf u θ φ x₀).Dm) = n * Real.log (Fintype.card Dm) := log_card_fun ..
  have h3 : ∀ j, Real.log (Fintype.card ((tablesOf u θ φ x₀).Dc j)) = n * Real.log (Fintype.card (Dc j)) :=
    fun j => log_card_fun ..
  simp only [Tables.slack, h1, h2, h3, CapData.capγ, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h4 := mul_le_mul_of_nonneg_left (ha j) (hD.len_pos j).le
  rw [mul_add, mul_div_cancel₀ _ (hD.len_pos j).ne'] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) n)
  linarith

end tables

theorem g_le_region (y : V → E2) (V' : Type) [Fintype V'] [DecidableEq V'] (y' : V' → region y) :
    F.g (Subtype.val ∘ y') ≤ Flat.V1 y := by
  rcases isEmpty_or_nonempty V' with h | h
  · rw [PFun.g, F.onePlace _ _ fun u => h.elim u, zero_div]
    exact V1_nonneg y
  · exact (F.g_le_V1 _).trans (V1_le_of_mem_hull _ _ fun v => (y' v).2)

theorem exists_active_pow {T : Fam B Z W V X} {y : V → E2} (h0 : T ≠ 0) (hy : 0 < Flat.V1 y) (hD : D.Good ε γ₀)
    (hγ : 0 < γ₀) (hR : ∀ b, D.vert b ⊆ region y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : NodeObjectPoint (region y) B (Flat.V1 y)),
      Adm F (fun b => convexHull ℝ (D.shrunk (fun j => t j) b)) ψ →
        e₀ + κ * deficit D (fun j => t j) ≤ ψ.val T (inRegion y)) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ n > 0, ∃ t : Tables D (Fin n → Z) (Fin n → W), t.active (T.pw n) ≠ 0 ∧ (∀ i, κ * n * D.capγ i ≤ t.slack i) ∧
      ∑ b, t.idle b + n * (e₀ - ε') ≤ F.val (at' (t.active (T.pw n)) (D.actPlace y)) := by
  have hc : Convex ℝ (region y) := convex_convexHull _ _
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra hV
    have := not_nonempty_iff.1 hV
    exact hy.ne' ((V1_congr_range y (fun _ : V => 0) (by simp only [Set.range_eq_empty])).trans (V1_const 0))
  obtain ⟨l₀, hl₀⟩ := exists_weight F hD hc hR hγ hy T (inRegion y) hκ (by positivity : 0 < ε' / 3) h
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨l, hl0, hl1, hl2⟩ :=
    ((eventually_gt_atTop 0).and ((hlog.eventually_ge_atTop κ).and (hlog.eventually_ge_atTop l₀))).exists
  replace hl1 : κ ≤ Real.log l := hl1
  replace hl2 : l₀ ≤ Real.log l := hl2
  have hsum : 0 ≤ ∑ j, (D.len j + Real.log l) :=
    sum_nonneg fun j _ => add_nonneg (hD.len_pos j).le (Real.log_natCast_nonneg l)
  obtain ⟨ρ, hρ, hρε⟩ : ∃ ρ > 0, ρ * ∑ j, (D.len j + Real.log l) ≤ ε' / 3 := by
    refine ⟨ε' / 3 / (∑ j, (D.len j + Real.log l) + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨m, hm0, hm, d, hd⟩ := exists_dims hD hl1 hρ
  have : NeZero l := ⟨hl0.ne'⟩
  have : NeZero m := ⟨hm0.ne'⟩
  have : ∀ j, NeZero (d j) := fun j => ⟨(hd j).1.ne'⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ψ, hψ, hle⟩ := exists_ext_new F.toPFun Subtype.val hy (g_le_region F y) (inRegion y v₀)
    (obj_ne_zero D (Fin l) (Fin m) (fun j => Fin (d j)) h0) (Sum.map (activePlaceInRegion hD hc hR (inRegion y)) id)
    (Real.log l * ∑ b, HalfPerimeter (D.vert b) + Real.log m * ∑ j, D.len j + (e₀ - ε')) fun n u θ φ hn hφ hne => by
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hne
      have heq := evalNew_obj T (activePlaceInRegion hD hc hR (inRegion y)) u θ hφ x₀
      have hact : (tablesOf u θ φ x₀).active (T.pw n) ≠ 0 := fun h => hx₀ (by rw [heq, h]; rfl)
      have h1 := hcon n hn _ hact (le_slack_tablesOf u θ φ x₀ hD fun j => by simpa using (hd j).2.2)
      refine (F.toPFun.le_of_reads Sum.inl _ _ (fun _ _ => 1) (activeEntryLetters u θ φ x₀)
        (fun z => by rw [prod_const_one, one_mul, heq]) _).trans ?_
      rw [sum_idle_tablesOf_eq, Fintype.card_fin, Fintype.card_fin, ← mul_add] at h1
      have hpl := val_comp_activePlaceInRegion hD hc hR (inRegion y)
      exact (congrArg (fun p => F.val (at' _ p)) hpl).trans_le h1.le
  obtain ⟨t, ht⟩ := exists_le_val_obj F hD hc hR (Lb := Fin l) (Dm := Fin m) (Dc := fun j => Fin (d j)) hy h0
    (inRegion y) (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin]) hl1 hρ
    (fun j => by simpa using (hd j).2.1) hm ψ hψ
  have hψ' : (ψ.comap Sum.inl).Extends F.toPFun Subtype.val id := fun S y' => hψ S y'
  have h1 := hl₀ t _ hψ'
  have h2 := mul_le_mul_of_nonneg_right hl2 (sum_nonneg fun b (_ : b ∈ univ) => excess_nonneg F hD hc hR hγ hψ' t b)
  linarith

theorem power_power_eq_power_mul (T : Fam B Z W V X) (n q : ℕ) (z : B → Fin n → Fin q → Z) (w : B → Fin n → Fin q → W)
    (x : ∀ v, Fin n → Fin q → X v) : (T.pw q).pw n z w x = T.pw (n * q)
      (fun b => ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z))) (z b))
      (fun b k => w b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      fun v k => x v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp only [Fam.pw]
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.symm.prod_comp]
  rfl

theorem family_pow_ne_zero {T : Fam B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.pw n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => tensorPow_ne_zero hw n (congrFun (congrFun h fun b _ => z b) fun b _ => w b)

end AbcFoundations.Tiling.ActiveEntry
