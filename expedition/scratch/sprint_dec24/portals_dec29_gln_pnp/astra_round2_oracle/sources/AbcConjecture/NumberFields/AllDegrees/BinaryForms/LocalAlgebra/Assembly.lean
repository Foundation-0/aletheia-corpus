import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.StagesStatement
import AbcConjecture.NumberFields.AlgebraAtPrime.MembershipChain

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Form
open AbcNumberFields.BinaryForm (aExp leadPow sizeBound stageExp stepBase clearExp stageSize)
open AbcNumberFields.BinaryForm.AlgebraAtPrime (ClassIsobaric)

theorem oneCopyAlg_of (hIso : ClassIsobaric) (hBeta : BetaSide) (hPsi : PsiSide) (hBar : BarRelMem)
    (hOne : OneCopyFirst) (hFirst : FirstStage) (hZero : LevelZeroOne) (hStep : SecondStep)
    (hDeg : SecondDegrees) : OneCopyAlg := by
  intro q s l m κ r k hC hq hr hl hk p _ hp g₀ θ s₀ n₀ M hg hθ hs hn hM τ hτ
  have hX : 0 < 100 * 1 * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
  have hY : 0 < leadPow q m + clearExp s l m + aExp q s l m + stageExp 1 q s l m κ (1 + 1) := by
    unfold stageExp stepBase; positivity
  have hSB : sizeBound 1 q r s l m κ =
      100 * 1 * q * r ^ 4 * (leadPow q m + clearExp s l m + aExp q s l m + stageExp 1 q s l m κ (1 + 1)) := rfl
  have hr2 : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * 1 * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * 1 * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ stageExp 1 q s l m κ (1 + 1) := by
      unfold stageExp stepBase
      have : 1 ≤ (8 * 1) ^ (1 + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (leadPow q m + clearExp s l m + aExp q s l m + stageExp 1 q s l m κ (1 + 1)) hX
    omega
  obtain ⟨h, δ, hh0, hhom, hδ, hmem⟩ := hC p (JetTheory.Kb p) θ (r ^ 2) hθ hr2 hκ
  refine ⟨aExp q s l m + δ, ?_⟩
  have hkk : 2 * (sizeBound 1 q r s l m κ / 2) ≤ k := by omega
  have h0 := hFirst hIso hBeta hPsi hBar hOne q s l m κ r k hq hr hl hk p hp g₀ θ s₀ n₀ M hg hθ hs hn hM h δ hhom hδ
    hmem τ hτ
  have h1 := hStep hBar hZero q s l m κ r k hq hr hk p hp g₀ θ s₀ n₀ M hM h δ hh0 hhom hδ
  obtain ⟨h2, h3⟩ := hDeg q s l m κ r hq hr p (JetTheory.Kb p) δ hδ τ hτ
  have key := AbcNumberFields.A.chain_null (p := p) (K := JetTheory.Kb p) (n := m + 1) (k := k) (φ := Unit)
    (rr := fun i => eval₂ (WittVector.map C) (uni p (fun _ : Letter r => m + 1) (JetTheory.Kb p))
      (formRelation r (leadPow q m) (rootForm g₀ θ) s₀ n₀ M i)) (τ := τ)
    (γ := stageSize 1 q r s l m κ (τ ∘ letterEmb r))
    (U := fun j _ => bar p _ _ (X (formPlace r j)) ^ formExp q s l m κ j)
    (F := fun j => if j = 0 then
      bar p (depOne r m) (JetTheory.Kb p) (X Letter.numer ^ aExp q s l m * aeval ![X Letter.numer, X Letter.denom] h)
      else bar p (depOne r m) (JetTheory.Kb p) (X Letter.numer ^ (aExp q s l m + δ)))
    (d := 1) le_rfl hkk ?_ ?_ ?_
  · exact key
  · exact h0
  · intro j hj f
    obtain rfl : j = 0 := by omega
    exact h1
  · intro j hj1 hj2
    obtain rfl : j = 1 := by omega
    exact ⟨AbcNumberFields.A.chain_dLe_mono (by exact_mod_cast hk) h2, h3⟩

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
