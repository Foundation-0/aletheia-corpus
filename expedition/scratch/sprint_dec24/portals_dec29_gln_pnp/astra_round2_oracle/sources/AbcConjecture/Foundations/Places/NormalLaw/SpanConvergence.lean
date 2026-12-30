module

public import AbcConjecture.Foundations.Places.JoinDegree.Basic

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace AbcFoundations.NormalLaw
universe u

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {A : Type}

private theorem exists_span_off (Z : A → Prop) (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    ∃ (v' : Matrix ρ κ ℤ) (a' : κ → Option ({a // ¬Z a} × ℝ)), ∀ (P : FiniteLengthSystem.{u} ℚ) (y : A → P.F),
      (∀ a, Z a → y a = 0) → PP.Sub.span v (fun k => (a k).elim ⊤ (stepAtom y)) =
        colSpan v' fun k => (a' k).elim ⊤ (stepAtom fun a => y a.1) := by
  classical
  obtain ⟨w, hw⟩ := exists_int_span.{u} v
  refine ⟨fun j k => if ∃ p ∈ a k, Z p.1 ∧ 0 < p.2 then 0 else w j k,
    fun k => (a k).bind fun p => if h : Z p.1 then none else some (⟨p.1, h⟩, p.2), fun P y hy => ?_⟩
  rw [hw, ← colSpan_eq_span]
  refine iSup_congr fun k => ?_
  beta_reduce
  rcases a k with _ | ⟨x, b⟩
  · simp
  by_cases hx : Z x
  · rcases le_or_gt b 0 with hb | hb
    · simp [hx, hb, hb.not_gt, stepAtom, hy x hx, Fil.zero_step]
    · simp only [hx, hb, hb.not_ge, stepAtom, hy x hx, Fil.zero_step, Option.elim_some, Option.mem_def,
        Option.some.injEq, exists_eq_left', and_self, ite_true, ite_false, Int.cast_zero, PP.Sub.col,
        PP.Sub.map_bot]
      exact (PP.Sub.map_zero_matrix _).symm
  · simp [hx, stepAtom]

theorem tendsto_length_span_rat {I : Type*} (l : Filter I) (M : I → FiniteLengthSystem.{u} ℚ) (hM : ∀ i, (M i).mass = 1)
    (y : ∀ i, A → (M i).F) (N : FiniteLengthSystem.{u} ℚ) (hN : N.mass = 1) (z : A → N.F) (Z : A → Prop) {a₀ : A} (h₀ : Z a₀)
    (hy : ∀ i a, Z a → y i a = 0) (hz : ∀ a, Z a → z a = 0) (na : ∀ a, ¬Z a → ∀ b, (z a).law {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A) (β : κ → ℝ),
      HasUnits v → Tendsto (fun i => jd v (fun k => y i (a k)) β) l (𝓝 (jd v (fun k => z (a k)) β)))
    (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => FiniteLengthSystem.lg (M := M i) (PP.Sub.span v fun k => (a k).elim ⊤ (stepAtom (y i)))) l
      (𝓝 (FiniteLengthSystem.lg (M := N) (PP.Sub.span v fun k => (a k).elim ⊤ (stepAtom z)))) := by
  obtain ⟨v', a', e⟩ := exists_span_off.{u} Z v a
  rw [e N z hz]
  refine (tendsto_length_colSpan₂ (A := {a // ¬Z a}) l M hM (fun i a => y i a.1) N hN (fun a => z a.1)
    (fun a => na a.1 a.2) (fun w c β hw => ?_) v' a').congr fun i => by rw [e (M i) (y i) (hy i)]
  have read : ∀ {P : FiniteLengthSystem.{u} ℚ} (x : A → P.F), x a₀ = 0 →
      (fun k => (c k).elim 0 fun a => x a.1) = fun k => x ((c k).elim a₀ Subtype.val) := fun x hx =>
    funext fun k => by cases c k <;> simp [hx]
  rw [read z (hz a₀ h₀)]
  exact (h w _ β hw).congr fun i => by rw [read (y i) (hy i a₀ h₀)]

theorem joinDegree_mapF {K : Type} [Field K] {M N : FiniteLengthSystem.{u} K} {φ : M.toPP.Hom N.toPP} (hφ : FiniteLengthSystem.PreservesLength φ)
    (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun k => FiniteLengthSystem.mapFiltration₂ φ (hφ Unit) (y k)) β = jd v y β := by
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [joinDegreeIntegrand, colSpan_eq_span, PP.Sub.span, FiniteLengthSystem.mapFiltration_step, ← φ.app_col, ← φ.app_finsetSup, hφ ρ]

end AbcFoundations.NormalLaw
