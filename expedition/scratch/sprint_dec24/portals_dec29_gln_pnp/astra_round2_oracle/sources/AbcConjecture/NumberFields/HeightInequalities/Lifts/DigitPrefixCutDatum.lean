import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut HCone

variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ}

private theorem isNormalPoint_up_succ₂ {x : UniformVariablePoint W j} (hx : IsNormalPoint x) : IsNormalPoint (x.up (j + 1)) :=
  ⟨hx.eqv.comp (balanced_red (Nat.le_succ j)), fun _ hE => hx.inN _ (hE.comp (balanced_red (Nat.le_succ j)))⟩

private theorem fOf_eq_pre (x : UniformVariablePoint W j) : fOf x = pre 1 x := funext fun L => by simp [fOf, pre]

private theorem fOf_up_succ (x : UniformVariablePoint W j) : (fOf x).up (j + 1 + 1) = fOf (x.up (j + 1)) := funext fun L => by
  have low : dig p 0 ∘ red p (j + 1) ∘ L = dig p 0 ∘ L := funext fun ω => digit_red (by omega) (by omega) _
  have high : hiD p j ∘ red p (j + 1) ∘ L = red p j ∘ hiD p (j + 1) ∘ L :=
    funext fun ω => (GradedStructure.red_hiD' (Nat.le_succ j) _).symm
  simp only [UniformVariablePoint.up, fOf, low, high]

theorem prefixCutDatum_of (hPrefixBox : PrefixBox) (hPrefixOrder : PrefixOrder) : PrefixCutDatum := by
  intro p _ _ W _ j l θ R t x q x' hp hsum h
  obtain ⟨⟨nx, nx', nq⟩, ⟨lx, lx', lq⟩, split⟩ := h
  have one : ∀ {k} {y : UniformVariablePoint W k}, ShiftLe y (FZ W) → ShiftLe y fun E => (1 : ℝ≥0) • FZ W E := fun hy => by simpa using hy
  have ox := hPrefixOrder nx (one lx)
  have ox' := hPrefixOrder nx' (one lx')
  have oq := hPrefixOrder nq lq
  have nu := isNormalPoint_up_succ₂ nx'
  refine ⟨⟨fOf_eq_pre x ▸ ox.1, fOf_eq_pre x' ▸ ox'.1, oq.1⟩, ⟨?_, ?_, oq.2.1⟩, ?_⟩
  · rw [fOf_eq_pre]
    simpa using ox.2.1
  · rw [fOf_eq_pre]
    simpa using ox'.2.1
  intro Δ A₁ A₂ Z c hA hi hc
  have all : Unif (pair (pair (dig p 0 ∘ A₁) (dig p 0 ∘ A₂)) (pair (hiD p (j + 1) ∘ A₁) (hiD p (j + 1) ∘ A₂))) :=
    (GradedStructure.unif_bij hA ((bijective_digit_hiD (j + 1)).prodMap (bijective_digit_hiD (j + 1)))).comp
      (balanced_equiv (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨hN, hB, hNB⟩ := unif_pair_iff.1 all
  have allZ : Indep (pair (pair (dig p 0 ∘ A₁) (dig p 0 ∘ A₂)) (pair (hiD p (j + 1) ∘ A₁) (hiD p (j + 1) ∘ A₂))) Z :=
    hi.mono (GradedStructure.funOf_comp (fun a : ZMod (p ^ (j + 1 + 1)) × ZMod (p ^ (j + 1 + 1)) =>
      ((dig p 0 a.1, dig p 0 a.2), (hiD p (j + 1) a.1, hiD p (j + 1) a.2))) (pair A₁ A₂)) fun _ _ e => e
  have hNZ := indep_rest hNB allZ
  have hBZ := LocalPeriod.indep_left allZ (LocalPeriod.funOf_snd _ _)
  have fB₁ : FunOf (hiD p (j + 1) ∘ A₁) (pair (pair (hiD p (j + 1) ∘ A₁) (hiD p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.fst (congrArg Prod.fst e)
  have fB₂ : FunOf (hiD p (j + 1) ∘ A₂) (pair (pair (hiD p (j + 1) ∘ A₁) (hiD p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.snd (congrArg Prod.fst e)
  have fixLine : ∀ (y : UniformVariablePoint W (j + 1)), IsNormalPoint y → ∀ s : ℤ,
      Fix (pair (pair (hiD p (j + 1) ∘ A₁) (hiD p (j + 1) ∘ A₂)) Z) (y (ln (hiD p (j + 1) ∘ A₁) (hiD p (j + 1) ∘ A₂) s)) :=
    fun y hy s => (hy.eqv.fix (unif_pair_iff.1 (uniform_pair_linearForm_right hB s)).1).mono (funOf_linearForm fB₁ fB₂ s)
  have fixUp := (nu.eqv.fix (unif_pair_iff.1 hB).2.1).mono fB₂
  have fixC : ∀ v, Fix (pair (pair (hiD p (j + 1) ∘ A₁) (hiD p (j + 1) ∘ A₂)) Z) (c v) :=
    fun v => (hc v).mono (LocalPeriod.funOf_snd _ _)
  have fixLabel : ∀ v : Fin 3, Fix (pair (pair (hiD p (j + 1) ∘ A₁) (hiD p (j + 1) ∘ A₂)) Z)
      ((l • x (ln (hiD p (j + 1) ∘ A₁) (hiD p (j + 1) ∘ A₂) (n3 v)) ⊞₂ l • x'.up (j + 1) (hiD p (j + 1) ∘ A₂)) ⊞₂ c v) :=
    fun v => fix_box (fix_box (fix_smul (fixLine x nx _) l) (fix_smul fixUp l)) (fixC v)
  have label : ∀ v : Fin 3, (l • fOf x (ln A₁ A₂ (n3 v)) ⊞₂ l • (fOf x').up (j + 1 + 1) A₂) ⊞₂ c v =
      l • FZ W (pair (dig p 0 ∘ A₁) (dig p 0 ∘ A₂)) ⊞₂
        ((l • x (ln (hiD p (j + 1) ∘ A₁) (hiD p (j + 1) ∘ A₂) (n3 v)) ⊞₂ l • x'.up (j + 1) (hiD p (j + 1) ∘ A₂)) ⊞₂ c v) := by
    intro v
    rw [fOf_up_succ, fOf_eq_pre, fOf_eq_pre, ← smul_box, hPrefixBox nx (one lx) nu A₁ A₂ hA, one_smul, smul_box, smul_box]
    exact (N_cancel_var hNZ ((inInvariantPolarCone_variableFiltration hN.1).smul l) (fix_smul (fix_varFiltration hN.1) l)
      (fix_box (fix_smul (fixLine x nx _) l) (fix_smul fixUp l)) (fixC v)).2.symm
  have cutLabels : (cutFiberAtSix θ fun v => (l • fOf x (ln A₁ A₂ (n3 v)) ⊞₂ l • (fOf x').up (j + 1 + 1) A₂) ⊞₂ c v) =
      R • FZ W (pair (dig p 0 ∘ A₁) (dig p 0 ∘ A₂)) ⊞₂ cutFiberAtSix θ fun v =>
        (l • x (ln (hiD p (j + 1) ∘ A₁) (hiD p (j + 1) ∘ A₂) (n3 v)) ⊞₂ l • x'.up (j + 1) (hiD p (j + 1) ∘ A₂)) ⊞₂ c v := by
    have weight : θ ≤ 3 * l := hsum ▸ le_self_add
    have rest : 3 * l - θ = R := by rw [← hsum, add_tsub_cancel_left]
    simp only [label]
    rw [cutFiberAtSix, integerNodeFiber_smul_FZ_box (threeNodes_injective_algebraicClosure hp) hN hNZ fixLabel l 6, Nat.cast_ofNat,
      cut_F hN hNZ (fix_integerNodeFiber (threeNodes_injective_algebraicClosure hp) fixLabel 6) weight, rest]
  have cutPoint : (pre R q (ln A₁ A₂ 6) ⊞₂ R • (fOf x').up (j + 1 + 1) A₂) ⊞₂ cutFiberAtSix θ c =
      R • FZ W (pair (dig p 0 ∘ A₁) (dig p 0 ∘ A₂)) ⊞₂
        ((q (ln (hiD p (j + 1) ∘ A₁) (hiD p (j + 1) ∘ A₂) 6) ⊞₂ R • x'.up (j + 1) (hiD p (j + 1) ∘ A₂)) ⊞₂ cutFiberAtSix θ c) := by
    have scaled : R • fOf (x'.up (j + 1)) A₂ = pre R (fun E => R • x'.up (j + 1) E) A₂ := by
      simp only [fOf, pre, smul_box]
    rw [fOf_up_succ, scaled, hPrefixBox nq lq (CutLift.isNormalPoint_smul nu R) A₁ A₂ hA 6]
    exact (N_cancel_var hNZ ((inInvariantPolarCone_variableFiltration hN.1).smul R) (fix_smul (fix_varFiltration hN.1) R)
      (fix_box (fixLine q nq 6) (fix_smul fixUp R)) (cutFiberAtSix_fix hp hNZ.2.1 fixC θ)).2.symm
  rw [cutLabels, cutPoint]
  exact (pow_le_pow_left₀ dist_nonneg (LocalCut.dist_box_right _ _ _) 2).trans (split _ _ Z c hB hBZ hc)

end AbcNumberFields.E.LiftsP
