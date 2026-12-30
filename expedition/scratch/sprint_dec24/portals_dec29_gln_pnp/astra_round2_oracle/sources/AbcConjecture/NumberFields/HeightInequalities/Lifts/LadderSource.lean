import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings
import AbcConjecture.Foundations.JetTheory.WindowStep.RaisingLevel

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut HCone

namespace LadderSource

theorem funOf_coord_of_name_mem {q l : ℕ} {J : Finset Name} (h : nm q l ∈ J) : FunOf (coord q l) (CoordinateRestriction₂ J) :=
  FreshCopies.funOf_coordinateRestriction₂ ((dependsOn_coord q l).mono (by simpa using h))

theorem funOf_rename_letters {g : Ren} {J : Finset Name} (h : Renaming g.1 J) : FunOf (variableMap₂ g (CoordinateRestriction₂ J)) (CoordinateRestriction₂ J) :=
  fun ω ω' e => by
    have key := (FreshCopies.renaming_iff.1 h.inv).2 ω ω' fun n hn => congrFun e ⟨n, hn⟩
    exact funext fun n => key n.1 n.2

theorem sizes_lt {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (hJ : 1 < J) (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (hq2 : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have pos : (0 : ℝ) < q (b + 1) := by exact_mod_cast (by linarith [hq2 (b + 1)] : 0 < q (b + 1))
      have big : (1 : ℝ) < J ^ 45 := one_lt_pow₀ hJ (by norm_num)
      exact_mod_cast (show (q (b + 1) : ℝ) < q b by nlinarith)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | h
    · exact step.trans (ih h (by omega))
    · exact h ▸ step


theorem exists_word {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ} {q : ℕ → ℕ}
    [∀ i, NeZero (q i)] (c : Chain n q) {I : Finset Name} {u : W.M.F} {e m J : ℝ} (hJ : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (hq2 : ∀ i, 2 ≤ q i) (hI : ∀ i < n, c.name i ∈ I)
    (he : ∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e) (hm : m * J ^ 5 ≤ q n) :
    ∀ r ≤ n, ∃ γ : Ren, Renaming γ.1 (insert (c.name n) I) ∧ dist (γ • u) u ≤ r * e ∧
      (∀ k < n - r, variableMap₂ γ (c.X k) = c.X k) ∧
      ∀ {Γ : Type} (T : NameSampleSpace → Γ) (S : Γ → ℤ) (τ : Ren), Indep T (CoordinateRestriction₂ (insert (c.name n) I)) →
        (∀ ω, |(((p : ℤ) ^ r * S (T ω) : ℤ) : ℝ)| ≤ m) → variableMap₂ τ (CoordinateRestriction₂ I) = CoordinateRestriction₂ I →
        variableMap₂ τ (c.X n) = sh (c.X n) (S ∘ T) →
        pr (fun ω => variableMap₂ τ (variableMap₂ γ (c.X (n - r))) ω ≠ sh (variableMap₂ γ (c.X (n - r))) (fun ω => (p : ℤ) ^ r * S (T ω)) ω)
          ≤ r * J⁻¹ ^ 5 := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨1, Renaming.one _, by simp, fun k _ => rfl, fun T S τ _ _ _ hτn => ?_⟩
    refine (LocalPeriod.prob_mono₃ fun ω h => ?_).trans (le_of_eq (by simp [pr]) : pr (fun _ => False) ≤ _)
    apply h
    rw [Nat.sub_zero, FreshCopies.variableMap_one, hτn]
    simp [sh]
  | succ r ih =>
    intro hr
    obtain ⟨γ, hγR, hγd, hγX, hγP⟩ := ih (by omega)
    set k := n - (r + 1) with hk
    have hkn : k < n := by omega
    have hk1 : n - r = k + 1 := by omega
    let i : Fin n := ⟨k, hkn⟩
    let B := c.box i
    have lX : B.lX = c.idx k := (c.ends i).1
    have lY : B.lY = c.idx (k + 1) := (c.ends i).2
    have gX : variableMap₂ (B.g p) (c.X k) = sh (c.X k) fun ω => (p : ℤ) * iv (c.X (k + 1)) ω := by
      have := B.gX p
      rw [lX, lY] at this
      simpa using this
    have sub : ({nm (q k) B.lX, nm (q (k + 1)) B.lY} : Finset Name) ⊆ insert (c.name n) I := by
      rw [lX, lY]
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact Finset.mem_insert_of_mem (hI k hkn)
      · rw [Finset.mem_singleton.1 ha]
        rcases Nat.lt_or_ge (k + 1) n with h | h
        · exact Finset.mem_insert_of_mem (hI (k + 1) h)
        · have : k + 1 = n := by omega
          rw [this]
          exact Finset.mem_insert_self _ _
    refine ⟨γ * B.g p, hγR.mul ((B.ren p).mono sub), ?_, fun k' hk' => ?_, ?_⟩
    · rw [mul_smul]
      have h1 : dist (γ • B.g p • u) (γ • u) = dist (B.g p • u) u := _root_.dist_smul γ _ _
      have h2 := he i
      calc dist (γ • B.g p • u) u ≤ dist (γ • B.g p • u) (γ • u) + dist (γ • u) u := dist_triangle _ _ _
        _ ≤ e + r * e := by linarith
        _ = ((r + 1 : ℕ) : ℝ) * e := by push_cast; ring
    · rw [FreshCopies.varMove_mul_eq_comp]
      have hne : c.name k' ∉ ({nm (q k) B.lX, nm (q (k + 1)) B.lY} : Finset Name) := by
        rw [lX, lY]
        have a1 := LadderSource.sizes_lt hJ hq hq2 (show k' < k by omega) (by omega)
        have a2 := LadderSource.sizes_lt hJ hq hq2 (show k' < k + 1 by omega) (by omega)
        have b1 := hq2 k
        have b2 := hq2 (k + 1)
        intro hmem
        rcases Finset.mem_insert.1 hmem with h | h
        · have := congrArg Prod.fst h
          simp only [Chain.name, nm] at this
          omega
        · have := congrArg Prod.fst (Finset.mem_singleton.1 h)
          simp only [Chain.name, nm] at this
          omega
      rw [Renaming.varMove_eq_of_disjoint (B.ren p) (Finset.disjoint_singleton_right.2 hne) (dependsOn_coord _ _)]
      exact hγX k' (by omega)
    · intro Γ T S τ hT hS hτI hτn
      set Y := variableMap₂ γ (c.X (k + 1)) with hY
      have hYk : variableMap₂ γ (c.X k) = c.X k := hγX k (by omega)
      have hτk : variableMap₂ τ (c.X k) = c.X k := renameVar_eq_of_funOf hτI (LadderSource.funOf_coord_of_name_mem (hI k hkn))
      have form : variableMap₂ (γ * B.g p) (c.X k) = fun ω => c.X k ω + (((p : ℤ) * iv Y ω : ℤ) : ZMod (q k)) := by
        rw [FreshCopies.varMove_mul_eq_comp, gX]
        funext ω
        have := congrFun hYk ω
        simp only [variableMap₂, Function.comp_apply, sh] at this ⊢
        rw [this]
        rfl
      have hS' : ∀ ω, |(((p : ℤ) ^ r * S (T ω) : ℤ) : ℝ)| ≤ m := fun ω => by
        refine le_trans ?_ (hS ω)
        have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
        push_cast
        rw [pow_succ, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ))]
        have := mul_le_mul_of_nonneg_left p1
          (mul_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r) (abs_nonneg ((S (T ω) : ℝ))))
        linarith
      have bad1 := hγP T S τ hT hS' hτI hτn
      rw [hk1] at bad1
      have unifY : Unif Y := (Vars.unif_coord_one (hq2 (k + 1)) _).variableMap₃ γ
      have funY : FunOf Y (CoordinateRestriction₂ (insert (c.name n) I)) := by
        have hin : c.name (k + 1) ∈ insert (c.name n) I := by
          rcases Nat.lt_or_ge (k + 1) n with h | h
          · exact Finset.mem_insert_of_mem (hI (k + 1) h)
          · have : k + 1 = n := by omega
            rw [this]
            exact Finset.mem_insert_self _ _
        exact LocalPeriod.funOf_trans (ShiftOrder.funOf_vmv_of_funOf (LadderSource.funOf_coord_of_name_mem hin) γ)
          (LadderSource.funOf_rename_letters hγR)
      have indY : Indep Y fun ω => (p : ℤ) ^ r * S (T ω) :=
        Indep.mono hT.symm funY (FiniteVariables.funOf_comp T fun g => (p : ℤ) ^ r * S g)
      have bad2 := prob_wrap_le unifY indY hS'
      have qle : (q n : ℝ) ≤ q (k + 1) := by
        rcases Nat.lt_or_ge (k + 1) n with h | h
        · exact_mod_cast (LadderSource.sizes_lt hJ hq hq2 h le_rfl).le
        · have : k + 1 = n := by omega
          rw [this]
      have qpos : (0 : ℝ) < q (k + 1) := by exact_mod_cast (by linarith [hq2 (k + 1)] : 0 < q (k + 1))
      have Jpos : (0 : ℝ) < J := by linarith
      have wrap : m / q (k + 1) ≤ J⁻¹ ^ 5 := by
        rw [div_le_iff₀ qpos, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
      refine (LocalPeriod.prob_mono₃ fun ω h => ?_).trans ((LocalPeriod.prob_or_le₂ bad1 (bad2.trans wrap)).trans
        (le_of_eq (by push_cast; ring)))
      by_contra hc
      simp only [not_or, ne_eq, not_not] at hc
      apply h
      rw [form]
      have e1 := hc.1
      have e2 := hc.2
      have lhs : variableMap₂ τ (fun ω => c.X k ω + (((p : ℤ) * iv Y ω : ℤ) : ZMod (q k))) ω =
          c.X k ω + (((p : ℤ) * iv (variableMap₂ τ Y) ω : ℤ) : ZMod (q k)) := by
        have := congrFun hτk ω
        simp only [variableMap₂, Function.comp_apply] at this ⊢
        rw [this]
        rfl
      rw [lhs]
      have e3 : iv (variableMap₂ τ Y) ω = iv Y ω + (p : ℤ) ^ r * S (T ω) := by
        rw [← e2]
        simp only [iv]
        rw [show variableMap₂ τ Y ω = sh Y (fun ω => (p : ℤ) ^ r * S (T ω)) ω from e1]
      simp only [sh, e3]
      push_cast
      ring

theorem per_of {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ} {q : ℕ → ℕ}
    [∀ i, NeZero (q i)] (c : Chain n q) {I : Finset Name} {u : W.M.F} {e m J : ℝ} (hJ : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (hq2 : ∀ i, 2 ≤ q i) (hI : ∀ i < n, c.name i ∈ I)
    (hnI : c.name n ∉ I) (hu : Fix (CoordinateRestriction₂ I) u) (he : ∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e)
    (hm : m * J ^ 5 ≤ q n) (hnJ : (n : ℝ) ≤ J) (i : Fin n) (x : _ → ZMod (q i))
    (hx : x ∘ CoordinateRestriction₂ (insert (c.name n) I) = c.X i) {a : ℝ≥0} (ha : (a : ℝ) ≤ 2) :
    Per (CoordinateRestriction₂ (insert (c.name n) I)) x (a • u) (n - i) m J (4 * n * e) := by
  intro Γ T S hT hS
  set Z := CoordinateRestriction₂ (insert (c.name n) I) with hZ
  have hin : n - (n - (i : ℕ)) = (i : ℕ) := by omega
  obtain ⟨γ, hγR, hγd, -, hγP⟩ := exists_word c hJ hq hq2 hI he hm (n - i) (by omega)
  rw [hin] at hγP
  set S' : Γ → ℤ := fun g => S g / (p : ℤ) ^ (n - (i : ℕ))
  have hdiv : ∀ ω, (p : ℤ) ^ (n - (i : ℕ)) * S' (T ω) = S (T ω) := fun ω => Int.mul_ediv_cancel' (hS ω).2
  have unifZ : Unif Z := uniform_coordinateRestriction _
  have indγ : Indep (variableMap₂ γ Z) T := Indep.mono hT.symm (funOf_rename_letters hγR) (FiniteVariables.funOf_refl T)
  obtain ⟨γ₁, hγ₁Z, hγ₁T⟩ := FiniteVariables.conj_pair (unifZ.1.pair hT.1) ((unifZ.variableMap₃ γ).1.pair hT.1)
    (FiniteVariables.sameLaw_pair hT.symm indγ (FiniteVariables.sameLaw_of_unif unifZ (unifZ.variableMap₃ γ)) fun _ => rfl)
  have indnI : Indep (c.X n) (CoordinateRestriction₂ I) :=
    indep_of_disjoint (dependsOn_coord _ _) (FiniteVariables.dependsOn_coordinateRestriction₃ I) (Finset.disjoint_singleton_left.2 hnI)
  have indnT : Indep (pair (c.X n) (CoordinateRestriction₂ I)) T :=
    Indep.mono hT.symm (LocalPeriod.funOf_pair (funOf_coord_of_name_mem (Finset.mem_insert_self _ _))
      (CutMap.funOf_coordinateRestriction (Finset.subset_insert _ _))) (FiniteVariables.funOf_refl T)
  have indn : Indep (c.X n) (pair T (CoordinateRestriction₂ I)) :=
    Indep.mono (indep_rest indnI indnT) (FiniteVariables.funOf_refl _)
      fun ω ω' e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  obtain ⟨τ, hτn, hτp⟩ := exists_add (f := fun ω => ((S' (T ω) : ℤ) : ZMod (q n)))
    (Vars.unif_coord_one (hq2 n) _) indn
    (LocalPeriod.funOf_trans (FiniteVariables.funOf_comp T fun g => ((S' g : ℤ) : ZMod (q n)))
      (FiniteVariables.funOf_fst T (CoordinateRestriction₂ I)))
  have hτT : variableMap₂ τ T = T := funext fun ω => congrArg Prod.fst (congrFun hτp ω)
  have hτI : variableMap₂ τ (CoordinateRestriction₂ I) = CoordinateRestriction₂ I := funext fun ω => congrArg Prod.snd (congrFun hτp ω)
  have hinvT : variableMap₂ γ₁⁻¹ T = T := by
    calc variableMap₂ γ₁⁻¹ T = variableMap₂ γ₁⁻¹ (variableMap₂ γ₁ T) := by rw [hγ₁T]
      _ = T := renameVar_inv_renameVar γ₁ T
  have h1 : variableMap₂ γ₁ (c.X i) = variableMap₂ γ (c.X i) := by
    rw [← hx]
    show x ∘ variableMap₂ γ₁ Z = x ∘ variableMap₂ γ Z
    rw [hγ₁Z]
  have unifX : Unif (c.X i) := Vars.unif_coord_one (hq2 i) _
  have hJ0 : (0 : ℝ) < J := by linarith
  refine ⟨γ₁⁻¹ * τ * γ₁, ⟨?_, ?_⟩, ?_⟩
  · rw [FreshCopies.varMove_mul_eq_comp, FreshCopies.varMove_mul_eq_comp, hγ₁T, hτT, hinvT]
  · have eG : sh (c.X i) (S ∘ T) = variableMap₂ γ₁⁻¹ (sh (variableMap₂ γ₁ (c.X i)) (S ∘ T)) := by
      calc sh (c.X i) (S ∘ T) = sh (variableMap₂ γ₁⁻¹ (variableMap₂ γ₁ (c.X i))) (S ∘ variableMap₂ γ₁⁻¹ T) := by rw [renameVar_inv_renameVar, hinvT]
        _ = variableMap₂ γ₁⁻¹ (sh (variableMap₂ γ₁ (c.X i)) (S ∘ T)) := rfl
    have locA : Loc fun ω => variableMap₂ τ (variableMap₂ γ₁ (c.X i)) ω ≠ sh (variableMap₂ γ₁ (c.X i)) (S ∘ T) ω :=
      Vars.loc₂ ((unifX.variableMap₃ γ₁).variableMap₃ τ).1 ((unifX.variableMap₃ γ₁).1.pair hT.1)
        fun a b => a ≠ b.1 + ((S b.2 : ℤ) : ZMod (q i))
    rw [hx, FreshCopies.varMove_mul_eq_comp, FreshCopies.varMove_mul_eq_comp, eG]
    rw [show (fun ω => variableMap₂ γ₁⁻¹ (variableMap₂ τ (variableMap₂ γ₁ (c.X i))) ω ≠ variableMap₂ γ₁⁻¹ (sh (variableMap₂ γ₁ (c.X i)) (S ∘ T)) ω) =
      variableMap₂ γ₁⁻¹ (fun ω => variableMap₂ τ (variableMap₂ γ₁ (c.X i)) ω ≠ sh (variableMap₂ γ₁ (c.X i)) (S ∘ T) ω) from rfl,
      prob_renameVar γ₁⁻¹ locA, h1]
    have hS' : ∀ ω, |(((p : ℤ) ^ (n - (i : ℕ)) * S' (T ω) : ℤ) : ℝ)| ≤ m := fun ω => by
      rw [hdiv]; exact (hS ω).1
    have key := hγP T S' τ hT hS' hτI hτn
    rw [show (fun ω => (p : ℤ) ^ (n - (i : ℕ)) * S' (T ω)) = S ∘ T from funext hdiv] at key
    refine key.trans ?_
    have hc : ((n - (i : ℕ) : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 (Nat.sub_le _ _)).trans hnJ
    calc ((n - (i : ℕ) : ℕ) : ℝ) * J⁻¹ ^ 5 ≤ J * J⁻¹ ^ 5 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = J⁻¹ ^ 4 := by field_simp
      _ ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hJ.le) (by norm_num)
  · have fixZ : Fix Z u := hu.mono (CutMap.funOf_coordinateRestriction (Finset.subset_insert _ _))
    have hγ₁u : γ₁ • u = γ • u := by
      have := fixZ (γ⁻¹ * γ₁) (by rw [FreshCopies.varMove_mul_eq_comp, hγ₁Z, renameVar_inv_renameVar])
      rwa [mul_smul, inv_smul_eq_iff] at this
    have hτu : τ • u = u := hu τ hτI
    have e0 : 0 ≤ e := dist_nonneg.trans (he ⟨0, by omega⟩)
    have hd : dist ((γ₁⁻¹ * τ * γ₁) • u) u ≤ 2 * (n * e) := by
      have conj : dist ((γ₁⁻¹ * τ * γ₁) • u) u = dist (τ • γ₁ • u) (γ₁ • u) := by
        rw [mul_smul, mul_smul, ← _root_.dist_smul γ₁, smul_inv_smul]
      rw [conj, hγ₁u]
      have t1 : dist (τ • γ • u) (τ • u) = dist (γ • u) u := _root_.dist_smul τ _ _
      have t2 := dist_triangle (τ • γ • u) (τ • u) (γ • u)
      rw [t1, hτu, dist_comm u] at t2
      have hr : ((n - (i : ℕ) : ℕ) : ℝ) * e ≤ n * e :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) e0
      linarith
    rw [smul_comm _ a u, HCone.dist_smul]
    have a0 : (0 : ℝ) ≤ a := a.2
    have ne0 : 0 ≤ (n : ℝ) * e := by positivity
    calc (a : ℝ) * dist ((γ₁⁻¹ * τ * γ₁) • u) u ≤ a * (2 * (n * e)) := mul_le_mul_of_nonneg_left hd a0
      _ ≤ 2 * (2 * (n * e)) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = 4 * n * e := by ring

theorem loNNReal_pos_and_div_le_two {p : ℕ} {η : ℝ} {l : ℝ≥0} (h : JetTheory.Par p η l) :
    0 < loNNReal η l ∧ ((l / loNNReal η l : ℝ≥0) : ℝ) ≤ 2 := by
  have l2 : (2 : ℝ) ≤ l := h.l2
  have lo_ge : (l : ℝ) / 2 ≤ lo η l := by
    rw [lo]
    nlinarith [h.η4, h.η0]
  have lo_pos : 0 < lo η l := by linarith
  have coe : ((loNNReal η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ lo_pos.le
  refine ⟨by rw [← NNReal.coe_pos, coe]; exact lo_pos, ?_⟩
  rw [NNReal.coe_div, coe, div_le_iff₀ lo_pos]
  linarith

theorem lo_of {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n : ℕ} {l : ℝ≥0} {η δ : ℝ}
    {D : Digits W} (L : Levels D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : Chain n q) {I : Finset Name}
    {u : W.M.F} (hpar : JetTheory.Par p η l) (hI : ∀ i < n, c.name i ∈ I) (hu : Fix (CoordinateRestriction₂ I) u)
    (hA : Above L c I δ u) (hBoxPeel : BoxPeel) (i : Fin n) (x : _ → ZMod (q i))
    (hx : x ∘ CoordinateRestriction₂ (insert (c.name n) I) = c.X i) :
    Lo (CoordinateRestriction₂ (insert (c.name n) I)) x ((l / loNNReal η l) • u) (fun E => l • L.G (n - i) E) (2 * δ) := by
  set Z := CoordinateRestriction₂ (insert (c.name n) I) with hZ
  have fixZ : Fix Z u := hu.mono (CutMap.funOf_coordinateRestriction (Finset.subset_insert _ _))
  obtain ⟨E', hE', hE'Z⟩ := exists_indep (Fin n → ZMod (p ^ n)) (uniform_coordinateRestriction (insert (c.name n) I)).1
  let xs : (NameSampleSpace → Fin n → ZMod (p ^ n)) → Fin n → W.M.F :=
    fun E k => loNNReal η l • (L.G (n - k)).up n fun ω => E ω k
  have comp : ∀ {E : NameSampleSpace → Fin n → ZMod (p ^ n)}, Unif E → ∀ k, Unif fun ω => E ω k :=
    fun {E} hE k => ((unif_pi_iff (E := fun k ω => E ω k)).1 hE).1 k
  have hxs : ∀ {E : NameSampleSpace → Fin n → ZMod (p ^ n)}, Unif E → ∀ k, InInvariantPolarCone (xs E k) ∧ Fix (fun ω => E ω k) (xs E k) :=
    fun {E} hE k => ⟨((L.good _).isNormalPoint₂.inN _ (WindowStep.unif_red (Nat.sub_le _ _) (comp hE k))).smul _,
      fix_smul (((L.good (n - k)).isNormalPoint₂.eqv.fix (WindowStep.unif_red (Nat.sub_le _ _) (comp hE k))).mono
        (FiniteVariables.funOf_comp (fun ω => E ω k) (red p (n - k)))) _⟩
  have prZu : prZ Z u = u := Hadamard.proj_eq_self ((cone_fix Z).1.cconv (cone_fix Z).2) fixZ
  have proj : ∀ {E : NameSampleSpace → Fin n → ZMod (p ^ n)}, Unif E → Indep E Z →
      prZ (pair (fun ω => E ω i) Z) (ladder L n E ⊞₂ u) = xs E i ⊞₂ u := by
    intro E hE hEZ
    have indF := ((unif_pi_iff (E := fun k ω => E ω k)).1 hE).2
    have peel : ladder L n E = xs E i ⊞₂ finsetBoxSum (Finset.univ.erase i) (xs E) :=
      hBoxPeel indF (hxs hE) (Finset.mem_univ i)
    obtain ⟨𝒦, h𝒦, hmem, hN⟩ := N_flat indF (hxs hE)
    have inN : InInvariantPolarCone (finsetBoxSum (Finset.univ.erase i) (xs E)) :=
      hN _ (IsCone.finsetBoxSum₂ ⟨h𝒦.zero, h𝒦.smul, h𝒦.box⟩ fun k _ => hmem k)
    have fixR : Fix (fun ω (β : {β // β ≠ i}) => E ω β) (finsetBoxSum (Finset.univ.erase i) (xs E)) :=
      IsCone.finsetBoxSum₂ (cone_fix _).1 fun k hk =>
        (hxs hE k).2.mono fun ω ω' e => congrFun e ⟨k, (Finset.mem_erase.1 hk).1⟩
    have indR := MeetLift.indep_rest (E := fun k ω => E ω k) hE i
    have indRZ : Indep (pair (fun ω => E ω i) fun ω (β : {β // β ≠ i}) => E ω β) Z :=
      Indep.mono hEZ (fun ω ω' e => by
        show (E ω i, fun β : {β // β ≠ i} => E ω β) = (E ω' i, fun β : {β // β ≠ i} => E ω' β)
        rw [e]) (FiniteVariables.funOf_refl Z)
    rw [peel, fixedProj_pair_box_box indR indRZ (FiniteVariables.funOf_refl Z) (hxs hE i).1 (hxs hE i).2 inN fixR fixZ,
      prZu]
  have funX : FunOf (fun ω (k : Fin n) => rs (p ^ n) (iv (c.X k)) ω) Z := fun ω ω' e => funext fun k => by
    have hk : c.X k ω = c.X k ω' := funOf_coord_of_name_mem (Finset.mem_insert_of_mem (hI k k.2)) ω ω' e
    simp only [rs, iv]
    rw [hk]
  obtain ⟨hF₀, hFZ₀⟩ := LocalPeriod.shift hE' hE'Z funX
  have hF : Unif fun ω (k : Fin n) => E' ω k + rs (p ^ n) (iv (c.X k)) ω := hF₀
  have hFZ : Indep (fun ω (k : Fin n) => E' ω k + rs (p ^ n) (iv (c.X k)) ω) Z := hFZ₀
  have hXi : FunOf (fun ω => rs (p ^ n) (iv (c.X i)) ω) Z := fun ω ω' e => congrFun (funX ω ω' e) i
  have congr : ∀ w : W.M.F, prZ (pair (fun ω => E' ω i + rs (p ^ n) (iv (c.X i)) ω) Z) w =
      prZ (pair (fun ω => E' ω i) Z) w := fun w => proj_congr_of_funOf
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have e3 := hXi ω ω' e2
      simp only at e3
      exact Prod.ext (show E' ω i + rs (p ^ n) (iv (c.X i)) ω = E' ω' i + rs (p ^ n) (iv (c.X i)) ω' by
        rw [e1, e3]) e2)
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have e3 := hXi ω ω' e2
      simp only at e3
      rw [e3] at e1
      exact Prod.ext (add_right_cancel e1) e2) w
  have above := hA E' hE' (Indep.mono hE'Z (FiniteVariables.funOf_refl _) (CutMap.funOf_coordinateRestriction (Finset.subset_insert _ _)))
  have key : dist (xs (fun ω k => E' ω k + rs (p ^ n) (iv (c.X k)) ω) i ⊞₂ u) (xs E' i ⊞₂ u) ≤ δ := by
    rw [← proj hF hFZ, ← proj hE' hE'Z, congr]
    exact (fixedProj_lipschitz _ _ _).trans above
  set E₀ : NameSampleSpace → ZMod (p ^ (n - i)) := red p (n - i) ∘ fun ω => E' ω i with hE₀
  have shiftE : (red p (n - i) ∘ fun ω => E' ω i + rs (p ^ n) (iv (c.X i)) ω) =
      fun ω => E₀ ω + (((x (Z ω)).val : ℕ) : ZMod (p ^ (n - i))) := by
    funext ω
    have hxω : x (Z ω) = c.X i ω := congrFun hx ω
    simp only [Function.comp_apply, hE₀, hxω, rs, iv, Int.cast_natCast]
    rw [red_add (Nat.sub_le _ _), WindowStep.red_natCast (Nat.sub_le _ _)]
  obtain ⟨lpos, ldiv⟩ := loNNReal_pos_and_div_le_two hpar
  have unif₀ : Unif E₀ := WindowStep.unif_red (Nat.sub_le _ _) (comp hE' i)
  have ind₀ : Indep E₀ Z :=
    Indep.mono hE'Z (fun ω ω' e => by simp only [hE₀, Function.comp_apply, e]) (FiniteVariables.funOf_refl Z)
  refine leShift_of_one (eqv_smul (L.good _).isNormalPoint₂.eqv l) (fix_smul fixZ _) unif₀ ind₀ ?_
  have scale : ∀ y : W.M.F, l • y ⊞₂ (l / loNNReal η l) • u = (l / loNNReal η l) • (loNNReal η l • y ⊞₂ u) := fun y => by
    rw [smul_box, smul_smul, div_mul_cancel₀ _ lpos.ne']
  have d0 : 0 ≤ δ := dist_nonneg.trans key
  rw [scale, scale, HCone.dist_smul]
  have key' : dist (loNNReal η l • L.G (n - i) (fun ω => E₀ ω + (((x (Z ω)).val : ℕ) : ZMod (p ^ (n - i)))) ⊞₂ u)
      (loNNReal η l • L.G (n - i) E₀ ⊞₂ u) ≤ δ := by
    rw [← shiftE]
    exact key
  calc ((l / loNNReal η l : ℝ≥0) : ℝ) * _ ≤ ((l / loNNReal η l : ℝ≥0) : ℝ) * δ := mul_le_mul_of_nonneg_left key' (by positivity)
    _ ≤ 2 * δ := mul_le_mul_of_nonneg_right ldiv d0

end LadderSource

theorem ladderSource_of (hBoxPeel : BoxPeel) : LadderSource := by
  intro p _ _ W _ n l θ R t J m η δ e D L q _ c I u hnum hpar hq hq2 hI hnI hu hA he hm hnJ i x hx
  have hJ : 1 < J := by nlinarith [hnum.ent.2.1, hnum.ent.2.2]
  exact ⟨LadderSource.per_of c hJ hq hq2 hI hnI hu he hm hnJ i x hx (LadderSource.loNNReal_pos_and_div_le_two hpar).2,
    LadderSource.lo_of L c hpar hI hu hA hBoxPeel i x hx⟩

end AbcNumberFields.E.LiftsP
