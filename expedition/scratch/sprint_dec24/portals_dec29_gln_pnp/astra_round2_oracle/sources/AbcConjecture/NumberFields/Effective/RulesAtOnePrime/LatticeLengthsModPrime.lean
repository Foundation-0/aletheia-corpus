import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthStatement

noncomputable section
namespace AbcNumberFields.E.MachineQ.RulesAtPrimeProofs
open AbcFoundations
open AbcFoundations.WittJets (LatticeWord Scale)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

theorem abs_rel_sub_rel_valueModPrime_le (hEv : EvP) (hWo : WordsAdmissible) (hRC : RelClose) {T : AbcNumberFields.Template} {s : Scale} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : WordSlopeLaws T s m dp w ε) (hH : Hyp T s m) (hε : 0 ≤ ε)
    (hw : 35 * m ^ 3 ≤ w) {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} (ζ : Heights.Comb W T.n)
    (σ : ℝ) (E : G.BlockVariableName T.dep → JetTheory.NameSampleSpace → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (hRed : L.RedAt T (words T s) ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : LatticeWord (AbcNumberFields.Letter T.ι T.V)) (h₁ : up T s b u ∈ words T s)
    (h₂ : (up T s b u ⊓ up T s b' u') ∈ words T s) :
    |ValLat.rel (L.ev T b u) (L.ev T b' u') - ValLat.rel (G.evP s ζ E σ y' u) (G.evP s ζ E σ y' u')| ≤
      2 * (w * ε) := by
  have hAll := (hWo T s m hH).1
  have hsz : ∀ x ∈ words T s, (wordSize₂ x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (hAll x hx).2 hw) hε
  have e₁ := le_trans (hRed _ h₁) (hsz _ h₁)
  have e₂ := le_trans (hRed _ h₂) (hsz _ h₂)
  rw [hEv T s p W ζ σ E y' hy b u, hEv T s p W ζ σ E y' hy b' u']
  exact le_of_le_of_eq (hRC (L.ev T b u) (L.ev T b' u') _ _ (w * ε) (w * ε) e₁ e₂) (two_mul _).symm

theorem readRelOf : ReadRelOf := by
  intro hEv hWo hRC T s m dp w ε L hH hε hw p _ _ W ζ σ E y' hy hRed r hr
  have hmem := (hWo T s m hH).2.2 r hr
  have key := abs_rel_sub_rel_valueModPrime_le hEv hWo hRC L hH hε hw ζ σ E y' hy hRed
  exact ⟨key _ _ _ _ hmem.1 hmem.2.1, fun f hf =>
    ⟨key _ _ _ _ hmem.1 (hmem.2.2 f hf).1, key _ _ _ _ hmem.1 (hmem.2.2 f hf).2⟩⟩

end AbcNumberFields.E.MachineQ.RulesAtPrimeProofs
