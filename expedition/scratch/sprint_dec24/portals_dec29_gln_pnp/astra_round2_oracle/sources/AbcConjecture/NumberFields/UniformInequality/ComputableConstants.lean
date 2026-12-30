module
public import AbcConjecture.NumberFields.Foundations.UniformReduction

@[expose] public section

noncomputable section
namespace AbcNumberFields
open UniformInequality

section Calculus
variable {α : Type} [Primcodable α] {f g : α → ℕ}
theorem computable_add₂ (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg
theorem computable_mul₃ (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem cpow (hf : Computable f) (hg : Computable g) : Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem computable_const₂ (c : ℕ) : Computable fun _ : α => c := Computable.const c

theorem c_rN {d t : α → ℕ} (hd : Computable d) (ht : Computable t) : Computable fun a => rN (d a) (t a) :=
  computable_mul₃ (computable_mul₃ (computable_const₂ 22) (computable_add₂ ht (computable_const₂ 2))) (cpow (computable_const₂ 2) (computable_add₂ hd (computable_const₂ 2)))
theorem computable_lN (s : ℕ) {d t : α → ℕ} (hd : Computable d) (ht : Computable t) : Computable fun a => lN s (d a) (t a) :=
  computable_mul₃ (computable_mul₃ (computable_const₂ (40 * (s + 1))) (computable_add₂ ht (computable_const₂ 2))) (cpow (computable_const₂ 2) (computable_add₂ hd (computable_const₂ 2)))
theorem computable_kA (s : ℕ) {d r l m κ : α → ℕ} (hd : Computable d) (hr : Computable r) (hl : Computable l)
    (hm : Computable m) (hκ : Computable κ) : Computable fun a => kA (d a) (r a) s (l a) (m a) (κ a) :=
  computable_mul₃ (computable_mul₃ (computable_mul₃ (computable_const₂ 100) hd) (cpow hr (computable_const₂ 4)))
    (computable_add₂ (computable_mul₃ (computable_mul₃ (computable_const₂ 8) (cpow (computable_add₂ hm (computable_const₂ 1)) (computable_const₂ 2))) (computable_add₂ (computable_add₂ hl (computable_const₂ s)) (computable_const₂ 1)))
      (computable_mul₃ (cpow (computable_mul₃ (computable_const₂ 8) hd) (computable_add₂ hd (computable_const₂ 1))) (computable_add₂ hκ (computable_const₂ 1))))
theorem computable_aN {cF : ℕ → ℕ → ℕ} (hc : Computable₂ cF) {d t J Q : α → ℕ} (hd : Computable d) (ht : Computable t)
    (hJ : Computable J) (hQ : Computable Q) : Computable fun a => aN cF (d a) (t a) (J a) (Q a) :=
  computable_add₂ (computable_add₂ (computable_add₂ (computable_mul₃ (c_rN hd ht) (hc.comp hd (c_rN hd ht))) hJ) hQ) (computable_const₂ 1)
end Calculus

theorem uniformEff_of {szC integralCoordDegreeBound : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (cC : Computable szC) (cO : Computable integralCoordDegreeBound)
    (cc : Computable₂ cF) (hM : MachineEff) (hE : EffectiveCertificate) (hC : CalcOf szC) (hO : CalcOOf integralCoordDegreeBound)
    (hF : FieldStage cF) (hA : AlgStage) (hG : Glue) : AbcVojtaHyperbolicity.UniformEff := by
  obtain ⟨B, cB, mB, hB⟩ := hM
  obtain ⟨s, mf, kf, cm, ck, hs⟩ := hE
  let k : ℕ → ℕ → ℕ := fun d t => kA d (rN d t) s (lN s d t) (mf (lN s d t)) (kf (lN s d t))
  have cl := computable_lN s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  have hk : Computable fun a : ℕ × ℕ => k a.1 a.2 :=
    computable_kA s Computable.fst (c_rN Computable.fst Computable.snd) cl (cm.comp cl) (ck.comp cl)
  have h1 : Computable fun a : ℕ × ℕ => integralCoordDegreeBound (k a.1 a.2) := cO.comp hk
  have h2 : Computable fun a : ℕ × ℕ => szC (integralCoordDegreeBound (k a.1 a.2)) := cC.comp h1
  have h3 : Computable fun a : ℕ × ℕ => B (szC (integralCoordDegreeBound (k a.1 a.2))) := cB.comp h2
  refine ⟨fun d t => aN cF d t ((B (szC (integralCoordDegreeBound (k d t))) + B (szC (integralCoordDegreeBound (k d t))) + 1) * szC (integralCoordDegreeBound (k d t)))
    (((B (szC (integralCoordDegreeBound (k d t))) + 1) * szC (integralCoordDegreeBound (k d t)) + 1) * integralCoordDegreeBound (k d t)),
    computable_aN cc Computable.fst Computable.snd (computable_mul₃ (computable_add₂ (computable_add₂ h3 h3) (computable_const₂ 1)) h2)
      (computable_mul₃ (computable_add₂ (computable_mul₃ (computable_add₂ h3 (computable_const₂ 1)) h2) (computable_const₂ 1)) h1), fun d t => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact at_zero _ _
  obtain ⟨𝒯, hT, h⟩ := at_of_holds hC hO hF hA hG hd (hs (lN s d t))
  exact h _ _ fun T hT' => (hB T (hT T hT').1).mono (mB (hT T hT').2) (mB (hT T hT').2)

end AbcNumberFields
