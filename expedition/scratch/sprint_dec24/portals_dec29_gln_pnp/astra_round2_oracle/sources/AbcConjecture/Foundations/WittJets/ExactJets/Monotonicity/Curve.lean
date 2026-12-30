module

public import AbcConjecture.Foundations.WittJets.ExactJets.Monotonicity.Pair

@[expose] public section

open scoped NNReal
noncomputable section
namespace AbcFoundations.WittJets.Add
open HCone JetTheory
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {Γ : Type} [Fintype Γ] {n : ℕ}

omit [Fintype Γ] in
theorem fix_rationalFiber {Z : NameSampleSpace → Γ} {C : Finset (OnePoint (ZMod p))} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, Fix Z (y v)) (s) : Fix Z (hR p C y s) := fun g hg => by
  rw [smul_rationalNodeFiber]
  exact FormMemberDigits.rationalNodeFiber_congr C (fun v hv => hy v hv g hg) s

def plane (x y : UniformVariablePoint W n) (s : OnePoint (ZMod p)) (E : NameSampleSpace → ZMod (p ^ n) × ZMod (p ^ n)) : W.M.F :=
  lab x y (fun ω => (E ω).1) (fun ω => (E ω).2) s

theorem exists_line (n : ℕ) (s : OnePoint (ZMod p)) :
    ∃ e : ZMod (p ^ n) × ZMod (p ^ n) ≃+ ZMod (p ^ n) × ZMod (p ^ n),
      ∀ x y : UniformVariablePoint W n, plane x y s = fun E => two x y (e ∘ E) := by
  cases s with
  | infty => exact ⟨AddEquiv.prodComm, fun _ _ => rfl⟩
  | coe s =>
    refine ⟨{ Equiv.prodCongrLeft fun b => Equiv.addRight ((s.val : ZMod (p ^ n)) * b) with map_add' := ?_ },
      fun _ _ => rfl⟩
    intro a b
    refine Prod.ext ?_ rfl
    change a.1 + b.1 + s.val * (a.2 + b.2) = a.1 + s.val * a.2 + (b.1 + s.val * b.2)
    ring

variable {x y x' y' : UniformVariablePoint W n}
theorem eqv_plane (hx : Eqv x) (hy : Eqv y) (s) : Eqv (plane x y s) := by
  obtain ⟨e, he⟩ := exists_line (W := W) n s
  rw [he]
  exact (eqv_two hx hy).comp (balanced_equiv e.toEquiv)

variable [W.IsDense]
theorem normal_plane (hx : IsNormalPoint x) (hy : IsNormalPoint y) (s) {E} (hE : Unif E) : InInvariantPolarCone (plane x y s E) := by
  obtain ⟨e, he⟩ := exists_line (W := W) n s
  rw [he]
  exact (normalPoint_two hx hy).inN _ (hE.comp (balanced_equiv e.toEquiv))
theorem le_plane (hx : IsNormalPoint x) (hy : IsNormalPoint y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : ShiftLe x x') (h₂ : ShiftLe y y') (s) :
    ShiftLe (plane x y s) (plane x' y' s) := by
  obtain ⟨e, he⟩ := exists_line (W := W) n s
  rw [he, he]
  exact le_equiv e (le_two hx hy hx' hy' h₁ h₂)
theorem le_of_plane (hx : IsNormalPoint x) (hy : IsNormalPoint y) (hx' : Eqv x') (hy' : IsNormalPoint y') {s}
    (h : ShiftLe (plane x y s) (plane x' y' s)) : ShiftLe x x' := by
  obtain ⟨e, he⟩ := exists_line (W := W) n s
  rw [he, he] at h
  exact le_of_two hx hy hx' hy' (le_of_equiv e h)

theorem le_cut [AddCommGroup Γ] {θ : ℝ≥0} {C : Finset (OnePoint (ZMod p))} {s}
    {X Y : OnePoint (ZMod p) → (NameSampleSpace → Γ) → W.M.F} (hX : ∀ v, Eqv (X v)) (hY : ∀ v, Eqv (Y v))
    (add : ∀ E E', Unif (pair E E') →
      hR p C (fun v => X v E ⊞₂ Y v E') s = hR p C (fun v => X v E) s ⊞₂ hR p C (fun v => Y v E') s)
    {Φ Ψ : (NameSampleSpace → Γ) → W.M.F} (nΦ : ∀ E, Unif E → InInvariantPolarCone (Φ E)) (nΨ : ∀ E, Unif E → InInvariantPolarCone (Ψ E))
    (cX : ∀ E, Unif E → InInvariantPolarCone (hR p C (fun v => X v E) s) ∧ cut W θ (hR p C (fun v => X v E) s) = Φ E)
    (cY : ∀ E, Unif E → cut W θ (hR p C (fun v => Y v E) s) = Ψ E) (le : ∀ v, ShiftLe (X v) (Y v)) : ShiftLe Φ Ψ := by
  have split : ∀ E E', Unif (pair E E') →
      cut W θ (hR p C (fun v => X v E ⊞₂ Y v E') s) = Φ E ⊞₂ Ψ E' := fun E E' hE => by
    obtain ⟨inN, cut₁⟩ := cX E hE.fst
    have near := cut_box hE.fst hE.indep (fix_rationalFiber (fun v _ => (hX v).fix hE.fst) s)
      (fix_rationalFiber (C := C) (fun v _ => (hY v).fix hE.snd) s) θ inN (cut₁ ▸ nΦ E hE.fst)
    rw [cut₁, cY E' hE.snd, (inInvariantPolarCone_iff _).1 (nΨ E' hE.snd), nrm_zero, mul_zero, ← add E E' hE] at near
    exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm near (sq_nonneg _)))
  intro E E' hE
  rw [← split E E' hE, ← split _ E' (hE.add_fun fun c => c)]
  exact congrArg (fun z => cut W θ (hR p C z s)) (funext fun v => le v E E' hE)

end AbcFoundations.WittJets.Add
