/- Reading edition
Transfers equivariance, fixed-polar membership, and order relations through an additive
change of coordinates on pairs, and proves a limit-style order criterion for interpolated
families.
-/

module

public import P.AuxiliaryBounds.P.PairedFamilyBoxOrderLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.ProjectiveAction
open _root_.AuxiliaryTheory
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Γ : Type} [Fintype Γ] {n : ℕ}

omit [Fintype Γ] in
theorem fixedByStabilizer_interp {Z : SampleDomain → Γ} {C : Finset (OnePoint (ZMod p))} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, Invariant2 Z (y v)) (s) : Invariant2 Z (fibreInterp p C y s) :=
  (is_fibre_closed_subcone_fixed_by_stabilizer Z).fib C y s hy

def pairComponent (x y : DigitFamily W n) (s : OnePoint (ZMod p)) (E : SampleDomain → ZMod (p ^ n) × ZMod (p ^ n)) : W.M.F :=
  component2 x y (fun ω => (E ω).1) (fun ω => (E ω).2) s

theorem exists_model_for_weighted_support (n : ℕ) (s : OnePoint (ZMod p)) :
    ∃ e : ZMod (p ^ n) × ZMod (p ^ n) ≃+ ZMod (p ^ n) × ZMod (p ^ n),
      ∀ x y : DigitFamily W n, pairComponent x y s = fun E => pairSum x y (e ∘ E) := by
  cases s with
  | infty => exact ⟨AddEquiv.prodComm, fun _ _ => rfl⟩
  | coe t =>
    let c : ZMod (p ^ n) := t.val
    refine ⟨⟨⟨fun a => (a.1 + c * a.2, a.2), fun a => (a.1 - c * a.2, a.2), fun a => by simp,
      fun a => by simp⟩, fun a b => by ext <;> simp only [Prod.fst_add, Prod.snd_add]; ring⟩,
      fun _ _ => rfl⟩

variable {x y x' y' : DigitFamily W n}
theorem eqv_importedPlaneHeight (hx : Eqv x) (hy : Eqv y) (s) : Eqv (pairComponent x y s) := fun g E hE => by
  obtain ⟨e, he⟩ := exists_model_for_weighted_support (W := W) n s
  rw [he]
  exact eqv_pairSum hx hy g _ (hE.comp (uniform_fibers_equiv e.toEquiv))

variable [W.IsDense]
theorem inFixedPolar_importedPlaneHeight (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (s) {E} (hE : Uniform2 E) : InFixedPolar (pairComponent x y s E) := by
  obtain ⟨e, he⟩ := exists_model_for_weighted_support (W := W) n s
  rw [he]
  exact (pairSum_polarFamily hx hy).outputNode _ (hE.comp (uniform_fibers_equiv e.toEquiv))

theorem pairComponent_mono (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x')
    (h₂ : Le y y') (s) : Le (pairComponent x y s) (pairComponent x' y' s) := by
  obtain ⟨e, he⟩ := exists_model_for_weighted_support (W := W) n s
  rw [he, he]
  exact le_comp_equiv e (pairSum_le_pairSum hx hy hx' hy' h₁ h₂)

theorem le_of_importedPlaneHeight_le (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (hx' : Eqv x') (hy' : EquivariantPolarFamily y') {s}
    (h : Le (pairComponent x y s) (pairComponent x' y' s)) : Le x x' := by
  obtain ⟨e, he⟩ := exists_model_for_weighted_support (W := W) n s
  rw [he, he] at h
  exact le_of_pairSum_le hx hy hx' hy' (le_of_le_comp_equiv e h)

theorem le_of_fibre_interp_cut_out [AddCommGroup Γ] {θ : ℝ≥0} {C : Finset (OnePoint (ZMod p))} {s}
    {X Y : OnePoint (ZMod p) → (SampleDomain → Γ) → W.M.F} (hX : ∀ v, Eqv (X v)) (hY : ∀ v, Eqv (Y v))
    (add : ∀ E E', Uniform2 (pair2 E E') →
      fibreInterp p C (fun v => X v E ⊞₂ Y v E') s = fibreInterp p C (fun v => X v E) s ⊞₂ fibreInterp p C (fun v => Y v E') s)
    {Φ Ψ : (SampleDomain → Γ) → W.M.F} (hPhiControl : ∀ E, Uniform2 E → InFixedPolar (Φ E)) (hPsiPolar : ∀ E, Uniform2 E → InFixedPolar (Ψ E))
    (hFixedCutX : ∀ E, Uniform2 E → InFixedPolar (fibreInterp p C (fun v => X v E) s) ∧ cut2 W θ (fibreInterp p C (fun v => X v E) s) = Φ E)
    (hCutY : ∀ E, Uniform2 E → cut2 W θ (fibreInterp p C (fun v => Y v E) s) = Ψ E) (le : ∀ v, Le (X v) (Y v)) :
    Le Φ Ψ := by
  have key : ∀ A B, Uniform2 (pair2 A B) →
      cut2 W θ (fibreInterp p C (fun v => X v A ⊞₂ Y v B) s) = Φ A ⊞₂ Ψ B := by
    intro A B h
    obtain ⟨n₁, c₁⟩ := hFixedCutX A h.of_pair_left
    have sq := weight_cut_box_defect_le h.of_pair_left h.linear_independent_of_cover (fixedByStabilizer_interp (C := C) (fun v _ => (hX v).perm_apply_eq_of_fixes_torsion h.of_pair_left) s)
      (fixedByStabilizer_interp (C := C) (fun v _ => (hY v).perm_apply_eq_of_fixes_torsion h.snd) s) θ n₁ (c₁ ▸ hPhiControl A h.of_pair_left)
    rw [hCutY B h.snd, (fixed_polar_iff_fixed_proj_eq_zero _).1 (hPsiPolar B h.snd), normOf_zero, mul_zero] at sq
    rw [add A B h, ← c₁]
    exact dist_le_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm sq (sq_nonneg _))).le
  intro E E' hE
  rw [← key E E' hE, ← key (fun ω => E ω + E' ω) E' (hE.pair_add_comp_left id)]
  exact congrArg (fun z => cut2 W θ (fibreInterp p C z s)) (funext fun v => le v E E' hE)

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.ProjectiveAction
