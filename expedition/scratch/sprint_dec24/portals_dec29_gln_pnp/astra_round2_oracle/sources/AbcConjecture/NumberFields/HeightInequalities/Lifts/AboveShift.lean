import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut HCone

namespace AboveShift

theorem dist_finiteBoxSum_le {X σ : Type} [MetricSpace X] [HCone X] [Hadamard X] (s : Finset σ) (x y : σ → X) :
    dist (finsetBoxSum s x) (finsetBoxSum s y) ≤ ∑ a ∈ s, dist (x a) (y a) := by
  rw [finsetBoxSum, finsetBoxSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box _ _ _ _).trans (add_le_add le_rfl ih)

theorem unif_eval {k N : ℕ} [NeZero N] {E : NameSampleSpace → Fin k → ZMod N} (hE : Unif E) (a : Fin k) :
    Unif fun ω => E ω a :=
  hE.comp (balanced_hom (Pi.evalAddMonoidHom (fun _ => ZMod N) a)
    fun y => ⟨Pi.single a y, by simp⟩)

theorem unif_slide {n N : ℕ} [NeZero N] {E : NameSampleSpace → Fin (n + 1) → ZMod N} (hE : Unif E) (i : Fin n) (v : ℤ) :
    Unif (slide E i v) := by
  let φ : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e e' => by
      funext a
      by_cases h : a = i
      · simp [h]
        ring
      · simp [h]
  have ne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  have surj : Function.Surjective φ := fun y => by
    let y' : Fin (n + 1) → ZMod N := Fin.snoc (α := fun _ => ZMod N) y 0
    refine ⟨fun b => y' b - if b = i.castSucc then v * y' i.succ else 0, funext fun a => ?_⟩
    by_cases ha : a = i
    · subst ha
      simp [φ, y', ne, Fin.snoc_castSucc]
    · simp [φ, y', ha, Fin.snoc_castSucc]
  exact hE.comp (balanced_hom φ surj)

theorem q_lt {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (hJ : 1 < J) (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (hq2 : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have h2 : (1 : ℝ) < J ^ 45 := one_lt_pow₀ hJ (by norm_num)
      have h3 : (2 : ℝ) ≤ q (b + 1) := by exact_mod_cast hq2 (b + 1)
      exact_mod_cast (by nlinarith : (q (b + 1) : ℝ) < q b)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | rfl
    · exact step.trans (ih h (by omega))
    · exact step

theorem name_ne {n : ℕ} {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : Chain n q) {J : ℝ} (hJ : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (hq2 : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a ≠ b) (ha : a ≤ n)
    (hb : b ≤ n) : c.name a ≠ c.name b := by
  intro h
  have e : q a - 2 = q b - 2 := congrArg Prod.fst h
  have := hq2 a
  have := hq2 b
  rcases Nat.lt_or_gt_of_ne hab with h' | h'
  · have := q_lt hJ hq hq2 h' hb
    omega
  · have := q_lt hJ hq hq2 h' ha
    omega

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense]

theorem smul_ladder {n : ℕ} {l : ℝ≥0} {η : ℝ} {D : Digits W} (L : Levels D η l) (h : JetTheory.Par p η l)
    {F : NameSampleSpace → Fin n → ZMod (p ^ n)} (hF : Unif F) (g : Ren) : g • ladder L n F = ladder L n (variableMap₂ g F) := by
  rw [ladder, ladder, renaming_smul_finsetBoxSum]
  refine congrArg _ (funext fun a => ?_)
  rw [smul_comm, ((L.good (n - a)).read_up h (Nat.sub_le n a)).1.eqv g _ (unif_eval hF a)]
  rfl

theorem dist_summand {n : ℕ} {l θ R : ℝ≥0} {t J η : ℝ} {D : Digits W} (L : Levels D η l)
    (h : JetTheory.Par p η l) (hN : Numbers p n l θ R t J) {j : ℕ} (hj : j ≤ n) {A C : NameSampleSpace → ZMod (p ^ n)}
    (hA : Unif A) (hC : Unif C) (hτ : pr (fun ω => A ω ≠ C ω) ≤ 2 * J⁻¹ ^ 3) :
    dist (loNNReal η l • (L.G j).up n A) (loNNReal η l • (L.G j).up n C) ≤ 1 / 2 := by
  have r := (L.good j).read_up h hj
  have hJ : 16 ≤ J := by nlinarith [hN.ent.2.1, hN.ent.2.2]
  have hi : J⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hJ
  have hi0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have hτ0 : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have hτ2 : 2 * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have := pow_le_pow_left₀ hi0 hi 3
    norm_num at this ⊢
    linarith
  have m := mod_fano (eqv_smul r.1.eqv (loNNReal η l)) (le_iff.1 (r.2.2.1.smul (loNNReal η l))) hA hC hτ hτ2
  have hcard : Real.log (Fintype.card (ZMod (p ^ n))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    exact hN.ent.1.trans hN.ent.2.2
  have hlo : (loNNReal η l : ℝ) ≤ l := by
    rw [loNNReal, Real.coe_toNNReal']
    refine max_le ?_ l.2
    unfold lo
    nlinarith [h.η0, l.2]
  have hsq : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ n)))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by gcongr)
  have f := hN.fano
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  have s1 := Real.sqrt_nonneg
    (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ n))))
  have l0 : (0 : ℝ) ≤ loNNReal η l := NNReal.coe_nonneg _
  nlinarith [mul_le_mul hlo hsq s1 l.2]

end AboveShift

theorem aboveShift : AboveShift := by
  intro p _ _ W _ n l θ R t J η δ D L q _ c I u i v E hN hP hq hq2 hI hu hA hv hE hEI
  have hJ : 16 ≤ J := by nlinarith [hN.ent.2.1, hN.ent.2.2]
  have hJ1 : (1 : ℝ) < J := by linarith
  have hi1 : (i : ℕ) + 1 ≤ n := i.2
  have hlX := (c.ends i).1
  have hlY := (c.ends i).2
  set g := (c.box i).g v with hg
  have hren : Renaming g.1 I := by
    refine ((c.box i).ren v).mono ?_
    rw [hlX, hlY]
    exact Finset.insert_subset_iff.2 ⟨hI i i.2.le, Finset.singleton_subset_iff.2 (hI (i + 1) hi1)⟩
  have hfix : ∀ a : Fin n, a ≠ i → variableMap₂ g (c.X a) = c.X a := by
    intro a ha
    by_cases ha' : (a : ℕ) = i + 1
    · have := (c.box i).shiftCoordSnd v
      rw [hlY] at this
      rcases a with ⟨a, ha2⟩
      simp only at ha'
      subst ha'
      exact this
    · refine Renaming.varMove_eq_of_disjoint ((c.box i).ren v) ?_ (dependsOn_coord _ _)
      rw [hlX, hlY, Finset.disjoint_singleton_right]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨AboveShift.name_ne c hJ1 hq hq2 (fun e => ha (Fin.ext e)) a.2.le i.2.le,
        AboveShift.name_ne c hJ1 hq hq2 ha' a.2.le hi1⟩
  have hgX : variableMap₂ g (c.X i) = sh (c.X i) fun ω => (v : ℤ) * iv (c.X (i + 1)) ω := by
    have := (c.box i).gX v
    rw [hlX, hlY] at this
    exact this
  have hXfun : ∀ a : ℕ, a ≤ n → FunOf (c.X a) (CoordinateRestriction₂ I) := fun a ha =>
    FreshCopies.funOf_coordinateRestriction₂ ((dependsOn_coord _ _).mono
      (Finset.coe_subset.2 (Finset.singleton_subset_iff.2 (hI a ha))))
  have hXs : ∀ {k : ℕ} (f : Fin k → ℕ), (∀ a, f a ≤ n) →
      FunOf (fun ω a => rs (p ^ n) (iv (c.X (f a))) ω) (CoordinateRestriction₂ I) := fun f hf ω ω' e =>
    funext fun a => by
      show ((iv (c.X (f a)) ω : ℤ) : ZMod (p ^ n)) = ((iv (c.X (f a)) ω' : ℤ) : ZMod (p ^ n))
      rw [iv, iv, hXfun _ (hf a) ω ω' e]
  have hB : Unif (slide E i v) := AboveShift.unif_slide hE i v
  have hBI : Indep (slide E i v) (CoordinateRestriction₂ I) :=
    LocalPeriod.indep_left hEI fun ω ω' e => by unfold slide; rw [e]
  have hTI : FunOf (CoordinateRestriction₂ I) (variableMap₂ g⁻¹ (CoordinateRestriction₂ I)) := by
    have d : FunOf (variableMap₂ g (CoordinateRestriction₂ I)) (CoordinateRestriction₂ I) :=
      FreshCopies.funOf_coordinateRestriction₂ (FiniteVariables.dependsOn_varMove hren fun ω ω' e =>
        funext fun m => e m (Finset.mem_coe.2 m.2))
    simpa only [renameVar_inv_renameVar] using ShiftOrder.funOf_vmv_of_funOf d g⁻¹
  have hF : Unif (variableMap₂ g⁻¹ (slide E i v)) := hB.variableMap₃ g⁻¹
  have hFI : Indep (variableMap₂ g⁻¹ (slide E i v)) (CoordinateRestriction₂ I) := LocalPeriod.indep_right (hBI.variableMap₄ g⁻¹) hTI
  set F' : NameSampleSpace → Fin n → ZMod (p ^ n) := fun ω a => variableMap₂ g⁻¹ (slide E i v) ω a + rs _ (iv (c.X a)) ω with hF'def
  have hF' : Unif F' := (LocalPeriod.shift hF hFI (hXs Fin.val fun a => a.2.le)).1
  have key := hA _ hF hFI
  rw [← _root_.dist_smul g, g_box, g_box, AboveShift.smul_ladder L hP hF' g, AboveShift.smul_ladder L hP hF g,
    renameVar_renameVar_inv] at key
  have hC : ∀ ω a, variableMap₂ g F' ω a = slide E i v ω a + rs _ (iv (variableMap₂ g (c.X a))) ω := fun ω a => by
    rw [← congrFun (congrFun (renameVar_renameVar_inv g (slide E i v)) ω) a]
    rfl
  have hAU : Unif (slide (fun ω a => E ω a + rs _ (iv (c.X a)) ω) i v) :=
    AboveShift.unif_slide (LocalPeriod.shift hE hEI (hXs Fin.val fun a => Nat.lt_succ_iff.1 a.2)).1 i v
  have hAC : ∀ a, a ≠ i → (fun ω => slide (fun ω a => E ω a + rs _ (iv (c.X a)) ω) i v ω a) =
      fun ω => variableMap₂ g F' ω a := fun a ha => funext fun ω => by
    rw [hC, hfix a ha]
    simp [slide, ha]
  have hne : c.name i ≠ c.name (i + 1) := AboveShift.name_ne c hJ1 hq hq2 (by omega) i.2.le hi1
  have hind : Indep (c.X i) fun ω => (v : ℤ) * iv (c.X (i + 1)) ω :=
    LocalPeriod.indep_right (Vars.indep_coord hne) fun ω ω' e => by simp only [iv, e]
  have hwrap := prob_wrap_le (Vars.unif_coord_one (hq2 i) _) hind (m := v * q (i + 1)) fun ω => by
    have hlt := ZMod.val_lt (c.X (i + 1) ω)
    simp only [iv]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    gcongr
  have hev : ∀ ω, slide (fun ω a => E ω a + rs _ (iv (c.X a)) ω) i v ω i ≠ variableMap₂ g F' ω i →
      iv (sh (c.X i) fun ω => (v : ℤ) * iv (c.X (i + 1)) ω) ω ≠ iv (c.X i) ω + (v : ℤ) * iv (c.X (i + 1)) ω := by
    intro ω hne heq
    apply hne
    rw [hC, hgX]
    have e1 : iv (c.X (i.castSucc : ℕ)) ω = iv (c.X i) ω := rfl
    have e2 : iv (c.X (i.succ : ℕ)) ω = iv (c.X (i + 1)) ω := rfl
    simp only [slide, rs, heq]
    push_cast
    rw [e1, e2]
    ring
  have bound : ((v : ℝ) * q (i + 1)) / q i ≤ 2 * J⁻¹ ^ 3 := by
    have hqi : (0 : ℝ) < q i := by
      have := hq2 i
      exact_mod_cast (by omega : 0 < q i)
    have hq1 := hq i i.2
    have hJ0 : 0 < J := by linarith
    have hi0 : 0 ≤ J⁻¹ := inv_nonneg.2 hJ0.le
    have hi1' : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ1.le
    have h5 : J⁻¹ ^ 5 ≤ 2 * J⁻¹ ^ 3 := by
      have := pow_le_pow_of_le_one hi0 hi1' (by norm_num : 3 ≤ 5)
      have := pow_nonneg hi0 3
      linarith
    have e : J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) = q (i + 1) * J ^ 40 := by
      field_simp
    rw [div_le_iff₀ hqi]
    calc (v : ℝ) * q (i + 1) ≤ q (i + 1) * J ^ 40 := by
          rw [mul_comm]
          gcongr
      _ = J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) := e.symm
      _ ≤ J⁻¹ ^ 5 * q i := by gcongr
      _ ≤ 2 * J⁻¹ ^ 3 * q i := by gcongr
  have hτ := (LocalPeriod.prob_mono₃ hev).trans (hwrap.trans bound)
  refine (dist_triangle _ (ladder L n (variableMap₂ g F') ⊞₂ g • u) _).trans ?_
  rw [add_comm δ]
  refine add_le_add ((dist_box_left _ _ _).trans ((AboveShift.dist_finiteBoxSum_le _ _ _).trans ?_)) key
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [hAC a ha, dist_self]) (by simp)]
  exact AboveShift.dist_summand L hP hN (Nat.sub_le _ _) (AboveShift.unif_eval hAU i)
    (AboveShift.unif_eval (hF'.variableMap₃ g) i) hτ

end AbcNumberFields.E.LiftsP
