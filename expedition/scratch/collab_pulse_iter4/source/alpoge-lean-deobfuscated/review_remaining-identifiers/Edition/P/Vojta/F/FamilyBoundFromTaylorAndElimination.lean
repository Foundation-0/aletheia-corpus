/- Reading edition
Combines a Taylor coefficient bound with an elimination statement, using weight
monotonicity and power bounds, to derive the uniform family elimination bound for model
points.
-/

module
public import P.Vojta.M.ModelEliminationStatementChain

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.WittConstruction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.AuxiliaryTower
open ArithmeticCore.UniformSelection.Core (ImportedModel)

section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

theorem mem_weightAtMost_of_le {x y : ℝ} {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K 1 x) (h : x ≤ y) : Q ∈ weightAtMost p dep K 1 y :=
  mem_weightAtMost_iff.2 fun b hb => (mem_weightAtMost_iff.1 hQ b hb).trans h

theorem pow_mem_weightAtMost3 {Q : CoordPolynomial K dep} {k : ℕ} (hQ : Q ∈ weightAtMost p dep K 1 k) (a : ℕ) :
    Q ^ a ∈ weightAtMost p dep K 1 ((a * k : ℕ) : ℝ) := by
  have h := pow_mem_weight_le hQ a
  push_cast
  exact h

end degree

theorem triple_form_linear_pow {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) (κ : FrameExponentData Φ B s) {l E p n : ℕ} [Fact p.Prime]
    {c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)} {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin s => n}
    {R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : TowerConstants2 Φ s => n} (h : κ.CoordDual 𝓜 l E p n c Q R) (a : ℕ) :
    FrameExponentData.CoordDual 𝓜 { κ with N := a * κ.N } (a * l) (a * E) p n c (Q ^ a) (R ^ a) := by
  intro S _ _ T Θ v u c' hdl hW hBound
  have key := h S T Θ v u hdl hW hBound
  have hg : FrameExponentData.evalFrameMonomial 𝓜 { κ with N := a * κ.N } (a * l) (a * E) v u = FrameExponentData.evalFrameMonomial 𝓜 κ l E v u ^ a := by
    show v (𝓜.twistedBlock κ.frame) ^ (a * l) * v κ.top ^ (a * E) * (((u κ.side)⁻¹ ^ (a * κ.N) : (WittVector p S)ˣ) :
        WittVector p S) = (v (𝓜.twistedBlock κ.frame) ^ l * v κ.top ^ E * (((u κ.side)⁻¹ ^ κ.N : (WittVector p S)ˣ) :
        WittVector p S)) ^ a
    rw [mul_pow, mul_pow, ← Units.val_pow_eq_pow_val, ← pow_mul', ← pow_mul', ← pow_mul']
  have hc : ∀ x : WittVector p S, (x ^ a).coeff 0 = x.coeff 0 ^ a := fun x => map_pow WittVector.constantCoeff x a
  have ht : FrameExponentData.expTower 𝓜 { κ with N := a * κ.N } v u = FrameExponentData.expTower 𝓜 κ v u := rfl
  rw [map_pow, map_pow, key, hg, ht, hc]
  ring

theorem family_bound_of_taylor_and_elim : FamilyFromTaylorElim := by
  intro taylor elim γ Φ B _ s 𝓜 I hM hC n hn
  obtain ⟨D', hD'⟩ := taylor γ Φ B s 𝓜 I hM hC n (2 * (s + 1) * n) hn
  refine ⟨D', fun k a => ?_⟩
  obtain ⟨e₀, he₀⟩ := elim s n (a * k) hn
  refine ⟨max e₀ (a * k + D'), fun p _ hp c hc Q₀ hQSpec hk => ?_⟩
  obtain ⟨m, J, A, h, hh, hMonicRel, hFrob, hExists⟩ := he₀ p (lt_of_le_of_lt (le_max_left _ _) hp) (PrimeCoordinates.PrimeFieldClosure p)
    (Q₀ ^ a) (pow_ne_zero a hQSpec) (pow_mem_weightAtMost3 hk a)
  refine ⟨m, fun i => D p _ (J i) (Q₀ ^ a), A, h, hh, hMonicRel.trans (le_max_left _ _), hFrob, fun i =>
    ⟨mem_weightAtMost_of_le (hExists i).2 (by exact_mod_cast le_max_left _ _), ?_⟩⟩
  intro κ l E R₀ hR₀ hF
  obtain ⟨R', hR', hF'⟩ := hD' p c hc { κ with N := a * κ.N } (a * l) (a * E) (a * k) (Q₀ ^ a) (R₀ ^ a)
    (pow_mem_weightAtMost3 hR₀ a) (triple_form_linear_pow 𝓜 κ hF a) (J i) (hExists i).1
  exact ⟨R', mem_weightAtMost_of_le hR' (by exact_mod_cast le_max_right _ _), hF'⟩

end ArithmeticCore.V.WittConstruction
