import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights
open AbcNumberFields.E (IVar HatAt)

private theorem isFrame_unit_mul_iff {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type}
    (w : Matrix σ B (Witt p)) (c : σ → Witt p) (hc : ∀ α, IsUnit (c α)) :
    IsFrame (Matrix.of fun α l => c α * w α l) ↔ IsFrame w := by
  let v : σ → (JetTheory.Kb p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  constructor
  · intro h
    have h' := h.units_smul fun α => (v α)⁻¹
    unfold IsFrame
    convert h' using 1
    funext α l
    have h0 : (c α).coeff 0 ≠ 0 := ((hc α).map WittVector.constantCoeff).ne_zero
    simp [v, WittVector.mul_coeff_zero, Units.smul_def, inv_mul_cancel_left₀ h0]
  · intro h
    have h' := h.units_smul v
    unfold IsFrame
    convert h' using 1
    funext α l
    simp [v, WittVector.mul_coeff_zero, Units.smul_def]

variable {A : Host} {n : ℕ} (S : Window A n) (P : A.FieldPair) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] in
private theorem frameAt_scaleRows_iff (w : σ → 𝒜 → A.O) (u : σ → A.O)
    (hu : ∀ α, IsUnit (P.2 (u α))) : FrameAt P (scaleRows u w) ↔ FrameAt P w := by
  have h := isFrame_unit_mul_iff (Matrix.of fun α l => P.2 (w α l)) (fun α => P.2 (u α)) hu
  simpa [FrameAt, scaleRows, map_mul] using h

omit [DecidableEq σ] in
private theorem repAt_scaleRows_iff (hP : P ∈ S.W) (Z : 𝒜 → IVar) (w : σ → 𝒜 → A.O) (u : σ → A.O)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (hu : ∀ α, IsUnit (P.2 (u α))) :
    S.RepAt P Z (scaleRows u w) a y e p ↔ S.RepAt P Z w a y e p := by
  have hpt : FrameAt P w → ∀ E : Hat A n P 𝒜, HatAt ((P.1 : ℕ) ^ n) Z E p →
      S.pt (scaleRows u w) a P E = S.pt w a P E := by
    intro hw E hE
    have h := (S.cont P hP).jets.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α))
      hE.1 hw hu
    simpa [Window.pt, scaleRows, map_mul] using h
  rw [Window.RepAt, Window.RepAt, frameAt_scaleRows_iff P w u hu]
  refine ⟨fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩, fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩⟩
  · rw [← hpt hw E hE]
    exact h E hE
  · rw [hpt hw E hE]
    exact h E hE

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem coeff_shearO (w : σ → 𝒜 → A.O) (c : A.O) (α γ β : σ) (l : 𝒜) :
    (P.2 (shearO (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w β l)).coeff 0 =
      (P.2 (w β l)).coeff 0 + if α = β then (P.2 c).coeff 0 * (P.2 (w γ l)).coeff 0 else 0 := by
  simp only [shearO, Finset.univ_unique, Finset.sum_singleton]
  split_ifs <;> simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem frameAt_shearO [Finite σ] (w : σ → 𝒜 → A.O) (c : A.O) {α γ : σ} (hαγ : α ≠ γ)
    (hw : FrameAt P w) : FrameAt P (shearO (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) := by
  have := Fintype.ofFinite σ
  rw [FrameAt, IsFrame, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  set t := g α * (P.2 c).coeff 0
  have h0 := hw (g + Pi.single γ t) (by
    funext l
    have := congrFun hg l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, coeff_shearO,
      Pi.zero_apply] at this ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ⊢
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at this
    linear_combination this)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using h0 α
  have hγ : g γ = 0 := by simpa [t, hα] using h0 γ
  intro β
  by_cases hβ : β = γ
  · rw [hβ, hγ]
  · simpa [Pi.single_apply, hβ] using h0 β

private theorem repAt_swap (hPK : ExactPointLaws) (hP : P ∈ S.W) (Z : 𝒜 → IVar) (w : σ → 𝒜 → A.O)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (α γ : σ) (h : S.RepAt P Z w a y e p) :
    S.RepAt P Z (fun β => w (Equiv.swap α γ β)) (fun q => a (Equiv.swap α γ q.1, q.2)) y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨hw.comp _ (Equiv.swap α γ).injective, fun E hE => ?_⟩
  have hs := ((hPK S P w E hP hw hE.1).sub (Equiv.swap α γ) a (fun q => a (Equiv.swap α γ q.1, q.2))
    (Equiv.swap α γ).injective (fun _ _ => rfl)
    (fun x hx => (hx ((Equiv.swap α γ).surjective x.1)).elim)).2
  have h' := h E hE
  rwa [hs] at h'

private theorem repAt_shearO (hPK : ExactPointLaws) (hP : P ∈ S.W) (Z : 𝒜 → IVar) (w : σ → 𝒜 → A.O)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (c : A.O) {α γ : σ} (hαγ : α ≠ γ)
    (hlev : ∀ l, lev (fun j => a (α, j)) l ≤ lev (fun j => a (γ, j)) l)
    (h : S.RepAt P Z w a y e p) :
    S.RepAt P Z (shearO (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) a y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨frameAt_shearO P w c hαγ hw, fun E hE => ?_⟩
  rw [((hPK S P w E hP hw hE.1).shear _ _ (fun _ => c) ⟨fun _ _ _ => rfl, fun _ _ => hαγ⟩).2 a
    fun _ => Or.inr hlev]
  exact h E hE

theorem swapAtOf : SwapAtOf := by
  intro hPK hOF A n S P 𝒜 σ _ _ _ _ Z w o y e p hP ho
  refine ⟨fun u hu => repAt_scaleRows_iff S P hP Z w u _ y e p hu, ?_⟩
  intro α γ N v M hαγ hγα hM hMu h
  have hNv : IsUnit ((N : Witt P.1) * v) := by
    rw [← Int.cast_mul, hM]
    exact hMu
  have hN : IsUnit (P.2 (-(N : A.O))) := by
    rw [map_neg, map_intCast]
    exact (isUnit_of_mul_isUnit_left hNv).neg
  have hv : IsUnit (P.2 (v : A.O)) := by
    rw [map_intCast]
    exact isUnit_of_mul_isUnit_right hNv
  have hlev : ∀ l, lev (fun j => orders (n := n) (o ∘ Equiv.swap α γ) (α, j)) l ≤
      lev (fun j => orders (n := n) (o ∘ Equiv.swap α γ) (γ, j)) l := by
    intro l
    have h3 := (hOF S (o ∘ Equiv.swap α γ) fun β => ho _).2.2.1
    rw [h3, h3]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hγα) h2
    · exact zero_le
    · exact le_rfl
  have h2 := repAt_swap S P hPK hP Z _ _ y e p α γ h
  have h3 := (repAt_scaleRows_iff S P hP Z _ (Function.update 1 α (-(N : A.O)))
    (orders (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = α
      · simpa [hβ] using hN
      · simp [hβ]).2 h2
  have h4 := repAt_shearO S P hPK hP Z _ _ y e p 1 hαγ hlev h3
  have h5 := (repAt_scaleRows_iff S P hP Z _ (Function.update 1 γ (v : A.O))
    (orders (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = γ
      · simpa [hβ] using hv
      · simp [hβ]).2 h4
  convert h5 using 2
  have hMO : ((M : ℤ) : A.O) = N * v := by
    rw [← hM, Int.cast_mul]
  funext β l
  simp only [shearO, scaleRows, Finset.univ_unique, Finset.sum_singleton]
  by_cases hβα : β = α
  · subst hβα
    simp [hαγ, hαγ.symm, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · by_cases hβγ : β = γ
    · subst hβγ
      simp [hαγ, hβα, Equiv.swap_apply_right, hMO]
      ring
    · simp [hβα, hβγ, Ne.symm hβα, Ne.symm hβγ, Equiv.swap_apply_of_ne_of_ne hβα hβγ]

end AbcNumberFields.DegreeFree.Layer.Bounded
