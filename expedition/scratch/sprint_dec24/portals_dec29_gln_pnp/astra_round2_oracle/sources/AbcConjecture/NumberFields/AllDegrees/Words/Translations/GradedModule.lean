import AbcConjecture.NumberFields.AllDegrees.WittPointCorrespondence

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary FiniteLengthSystem PP

namespace ModuleMoves
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)} {κ : ℝ}

omit [Fintype B] [DecidableEq B] in
private theorem measurable_level (β : B) : Measurable fun ω : Lv B => (ω β).1 := (measurable_pi_apply β).fst

private theorem tr_cell_le (X : Geo p Ω j κ) (P : Par) {E F : Set (Lv B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.SubquotientRegion ⊆ F) : X.tr P (X.C.cell E) ≤ X.tr P (X.C.cell F) := by
  have hM : MeasurableSet (P.LevelRegion₂ : Set (Lv B)) := P.measurableSet_levelRegion₂
  have hK := hM.diff P.measurableSet_subquotientRegion
  rw [PolyFamilies.res_le_iff, Geo.M, Geo.K0, ← X.C.cell_inter _ _ hE hM, ← X.C.cell_inter _ _ hF hM,
    ← X.C.cell_union _ _ (hF.inter hM) hK]
  refine X.C.cell_mono (hE.inter hM) ((hF.inter hM).union hK) (Filter.Eventually.of_forall fun ω hω => ?_)
  by_cases hR : ω ∈ P.SubquotientRegion
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

variable (p) in
private def fiber (P : Par) (D : ℕ) (H : Set (B → ℕ)) : Set (Lv B) :=
  {ω | ∃ h ∈ H, ∀ β, Geo.dep (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet_fiber (P : Par) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (fiber p P D H) := by
  have m : Measurable (Geo.dep (p := p) P D : Lv B → B → ℤ) :=
    Measurable.of_eval fun β => ((measurable_level β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

variable (p B) in
private def heightBox (P : Par) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem mem_fiber_heightBox (P : Par) (D : ℕ) {ω : Lv B} (hω : ω ∈ P.SubquotientRegion) :
    ω ∈ fiber p P D (heightBox B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have bounds : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have hv := hω.1 β
    have hx := hω.2 β
    simp only [vv] at hv
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hv.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hv.2, hx.1]) hq)⟩
  refine ⟨fun β => (Geo.dep (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_),
    fun β => ?_⟩
  · have := bounds β
    rw [Finset.mem_range, Geo.dep]
    omega
  · have := bounds β
    simp only [Geo.dep]
    omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem abs_y_sub_lt (P : Par) (D : ℕ) {ω : Lv B} {β : B} {h : ℕ} (e : Geo.dep (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [Geo.dep, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', Par.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem le_levelDegree_mul_pow_add (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ AutomorphicFormDictionary.dr p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (AutomorphicFormDictionary.dr p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [AutomorphicFormDictionary.dr, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem abs_depth_sub_le_two (P : Par) {D s : ℕ} (hs : s ≤ p ^ D) {ω : Lv B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : Geo.dep (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - AutomorphicFormDictionary.dr p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ AutomorphicFormDictionary.dr p j D d β * (p : ℝ) ^ D := by
    simpa using le_levelDegree_mul_pow_add (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : AutomorphicFormDictionary.dr p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : AutomorphicFormDictionary.dr p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [AutomorphicFormDictionary.dr, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (abs_y_sub_lt P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]

section Lift
variable {M : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)} {c s : ℕ} {w : Window M j c} {η : ℝ} (g : WindowGradedModule w s η)
omit [Fintype B] in
private theorem lift_mono : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem lift_bot : g.lift ⊥ = ⊥ :=
  RkLat.eq_bot_of_val (L := g.N.Sub Unit) ((g.lengthLiftLe ⊥).trans_eq (by rw [length_bot₂, mul_zero]))
end Lift

private theorem length_trace_le_one₂ (X : Geo p Ω j κ) (P : Par) (S : Ω.Sub Unit) : lg (X.tr P S) ≤ 1 := by
  have top : lg (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.cell_univ, ← val_eq_length, X.C.val_cell _ .univ, X.law, probReal_univ]
  have h₁ : lg (S ⊓ X.M P) ≤ lg (⊤ : Ω.Sub Unit) := length_strictMono.monotone le_top
  have h₂ : 0 ≤ lg (S ⊓ X.K0 P) := ENNReal.toReal_nonneg
  rw [PolyFamilies.length_subquotientRestrict₂]
  linarith

private theorem lin_chi (T : Finset B) (ω : Lv B) : lin (chi T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [AutomorphicFormDictionary.lin, AutomorphicFormDictionary.chi, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Window
variable {X : Geo p Ω j κ} {P : Par} {D c s : ℕ} {η : ℝ} {w : Window (X.WindowSubquotient P) j (c + 1)} (g : WindowGradedModule w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.sub H = X.tr P (X.C.cell {ω | ∃ h ∈ H, ∀ β, Geo.dep (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet_near (d : B → ℕ) :
    MeasurableSet (P.SubquotientRegion ∩ {ω : Lv B | ∀ β, |P.y ω β - AutomorphicFormDictionary.dr p j D d β| ≤ 2}) := by
  refine P.measurableSet_subquotientRegion.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.measurable_y).sub_const _).abs measurable_const

include hw
private theorem sub_le_tr {H : Set (B → ℕ)} {F : Set (Lv B)} (hF : MeasurableSet F)
    (h : fiber p P D H ∩ P.SubquotientRegion ⊆ F) : w.G.sub H ≤ X.tr P (X.C.cell F) :=
  (hw H).trans_le (tr_cell_le X P (measurableSet_fiber P D H) hF h)

private theorem near_le (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.sub {d} ≤ g.lift (X.tr P (X.C.cell (P.SubquotientRegion ∩ {ω | ∀ β, |P.y ω β - AutomorphicFormDictionary.dr p j D d β| ≤ 2}))) := by
  refine (g.near₁ d).trans (lift_mono g (sub_le_tr hw (measurableSet_near d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => abs_depth_sub_le_two P hs (e β) (hh β)⟩

private theorem le_near (hs : s ≤ p ^ D) (E : Set (Lv B)) (hE : MeasurableSet E) : g.lift (X.tr P (X.C.cell E)) ≤
    g.a.G.sub {d | ∃ ω ∈ E ∩ P.SubquotientRegion, ∀ β, |P.y ω β - AutomorphicFormDictionary.dr p j D d β| ≤ 2} := by
  have cover : X.tr P (X.C.cell E) ≤ w.G.sub {h | ∃ ω ∈ E ∩ P.SubquotientRegion, ∀ β, Geo.dep (p := p) P D ω β = h β} := by
    rw [hw]
    refine tr_cell_le X P hE (measurableSet_fiber (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := mem_fiber_heightBox (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (lift_mono g cover).trans ((g.near₂ _).trans (g.a.G.sub_mono ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => abs_depth_sub_le_two P hs (e β) (hd β)⟩

private theorem blockDegree_le_of_ne_zero (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    AutomorphicFormDictionary.dr p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.SubquotientRegion ∩ {ω : Lv B | ∀ β, |P.y ω β - AutomorphicFormDictionary.dr p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, near⟩ => ?_
    have h₁ := (abs_le.1 (near β)).1
    have h₂ := (hω.1 β).1
    simp only [Par.y, vv] at h₁ h₂
    linarith [(hω.2 β).2]
  have := near_le g hw hs d
  rw [empty, X.C.cell_empty, Geo.tr, subquotientRestrict_bot, lift_bot g, le_bot_iff, AutomorphicFormDictionary.Grd.sub, AutomorphicFormDictionary.Grd.projection_singleton,
    DefinableEnd.mapEnd_top_eq_bot] at this
  exact hd this

private theorem move_point (u : PolynomialUnitFamily X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.tr P S).mapEnd (w.U ξ).1 = X.tr P (S.mapEnd (u.U ξ).1))
    (x : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) {T : Finset B} (hT : T.Nonempty) {Y : ℝ → Ω.Sub Unit}
    (hY : ∀ a, (X.Y 0 (chi T) 0 a).mapEnd (u.U x).1 ≤ Y (a - c / (p : ℝ) ^ D))
    (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - AutomorphicFormDictionary.dr p j D d β)) :
    (g.a.G.sub {d}).mapEnd (pv g.a.T x) ≤ g.lift (X.tr P (Y a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  have hM : MeasurableSet (P.LevelRegion₂ : Set (Lv B)) := P.measurableSet_levelRegion₂
  have hL : MeasurableSet {ω : Lv B | a + c / (p : ℝ) ^ D ≤ lin (chi T) 0 ω} :=
    measurableSet_le measurable_const (measurable_lin _ _)
  have cover : w.G.sub {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.tr P (X.M P ⊓ X.Y 0 (chi T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (chi T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.LevelRegion₂ ∩ {ω | a + c / (p : ℝ) ^ D ≤ lin (chi T) 0 ω}) := by
      rw [X.Y_zero]
      exact (X.C.cell_inter _ _ hM hL).symm
    rw [cut]
    refine sub_le_tr hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - AutomorphicFormDictionary.dr p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (abs_y_sub_lt P D (e β))).2
      have h₂ := le_levelDegree_mul_pow_add (j := j) D (hh β)
      have h₃ : P.y ω β ≤ AutomorphicFormDictionary.dr p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [Par.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, lin_chi]
    linarith
  refine (g.move _ d).trans (lift_mono g ((DefinableEnd.mapEnd_mono _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (subquotientRestrict _ Unit).mono ((DefinableEnd.mapEnd_mono _ inf_le_right).trans ((hY _).trans_eq ?_))
  rw [add_sub_cancel_right]

private theorem move_int (u : PolynomialUnitFamily X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.tr P S).mapEnd (w.U ξ).1 = X.tr P (S.mapEnd (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - AutomorphicFormDictionary.dr p j D d β)) :
    (g.a.G.sub {d}).mapEnd (pv g.a.T (WittPolynomials.auxiliaryPoint p (PrimeFieldClosure₂ p) z)) ≤ g.lift (X.tr P (X.Y z (chi T) 0 a)) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (chi ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [chi], X.Y_zero, ← X.C.cell_univ]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [lin_chi] using ha)
    rw [this, Geo.tr, subquotientRestrict_top, g.lift_top]
    exact le_top
  exact move_point g hw u hc hU _ hT (u.pt z T) d a ha
end Window

end ModuleMoves

open ModuleMoves in
theorem moduleMoves : ModuleMoves := by
  intro p _ B _ _ j Ω κ X P hP c
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.big])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := exists_nonempty_gradedModule (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D hsD hcD u
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := exists_window u P
  obtain ⟨g⟩ := hs _ w
  refine ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.tr P S)
    mono := (lift_mono g).comp (subquotientRestrict (X.K0_le_M P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, Geo.tr, subquotientRestrict_inf _ ((Sub.pow_unit _).trans_le h)]
    lift_trace S := congrArg g.lift (PolyFamilies.res_trace _ S)
    lift_top := by rw [Geo.tr, subquotientRestrict_top, g.lift_top]
    lengthSubLeLengthLift S := (PolyFamilies.length_subquotientRestrict₂ _ S).ge.trans (g.leLengthLift _)
    lengthLiftLeSubAdd S := by
      rw [← PolyFamilies.length_subquotientRestrict₂ (X.K0_le_M P)]
      refine (g.lengthLiftLe _).trans ?_
      nlinarith [length_trace_le_one₂ X P S]
    top := blockDegree_le_of_ne_zero g hw (hsD.trans pow)
    box₁ := near_le g hw (hsD.trans pow)
    box₂ := le_near g hw (hsD.trans pow)
    move := move_int g hw u (hcD.trans pow) hU }, ?_⟩
  intro x T Y hT hY d a ha
  exact move_point g hw u (hcD.trans pow) hU x hT hY d a ha

end AbcNumberFields.DegreeFree
