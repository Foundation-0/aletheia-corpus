import AbcConjecture.NumberFields.AllDegrees.ScaleSystems.WittPointRules.WordValue
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LatticeLengthsModPrime
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.TemplateWords
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.ValuedLatticeArithmetic
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.WordSizes
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.AdmissibleAtoms
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.RuleWords

namespace AbcNumberFields.DegreeFree
open AbcFoundations AbcFoundations.Heights AbcNumberFields.E AbcNumberFields.E.MachineQ
open AbcFoundations.WittJets (LatticeWord Scale)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

variable {T : Template} {s : Scale} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} {p : ℕ}
  [Fact p.Prime] {W : JetTheory.ResData p} {A : Type} [Fintype A]

theorem abs_rel_sub_rel_wordValue_le (L : WordSlopeLaws T s m dp w ε) (hH : Hyp T s m) (hε : 0 ≤ ε)
    (hw : 35 * m ^ 3 ≤ w) (ξ : CombOver W T.n) (Z : A → NameSampleSpace → ZMod (p ^ T.n))
    (wr : G.BlockVariableName T.dep → A → Witt p) (σ : ℝ) (Y : T.V → T.ι → Witt p) (hY : Y T.o = 0)
    (hRead : ∀ x ∈ words T s, |ValLat.val (x.eval L.val) -
      ValLat.val ((x.map (G.Atom.map fun v : PointWithRole T => Y v.1)).eval (atomValue ξ Z wr σ))| ≤
        wordSize₂ x * ε) :
    ∀ r ∈ T.rules,
      |ValLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) -
          ValLat.rel (wordValue ξ Z wr σ s Y r.S) (wordValue ξ Z wr σ s Y (r.K T.o))| ≤
        2 * (w * ε) ∧
      ∀ f ∈ r.pl, |ValLat.rel (L.ev T true r.S) (L.ev T false f.P) -
          ValLat.rel (wordValue ξ Z wr σ s Y r.S) (wordValue ξ Z wr σ s Y f.P)| ≤ 2 * (w * ε) ∧
        |ValLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) -
          ValLat.rel (wordValue ξ Z wr σ s Y r.S)
            (wordValue ξ Z wr σ s Y (.atom (.t r.z {f.ϖ} r.θ)))| ≤ 2 * (w * ε) := by
  obtain ⟨hsize, -, hrules⟩ := RulesAtPrimeProofs.wordsAdmissibleReduction_holds wszUp smallWordsAdmissible_holds movingWordsAdmissible_holds ruleSize RulesAtPrimeProofs.rule_word_bounds T s m hH
  have hsz : ∀ x ∈ words T s, (wordSize₂ x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast (hsize x hx).2.trans hw) hε
  have key : ∀ (b b' : Bool) (u u' : LatticeWord (Letter T.ι T.V)), up T s b u ∈ words T s →
      (up T s b u ⊓ up T s b' u') ∈ words T s →
      |ValLat.rel (L.ev T b u) (L.ev T b' u') -
          ValLat.rel (wordValue ξ Z wr σ s Y u) (wordValue ξ Z wr σ s Y u')| ≤ 2 * (w * ε) := by
    intro b b' u u' h₁ h₂
    rw [wordValue_eq_eval_up ξ Z wr σ s Y hY b u, wordValue_eq_eval_up ξ Z wr σ s Y hY b' u']
    exact (relClose _ _ _ _ (w * ε) (w * ε) ((hRead _ h₁).trans (hsz _ h₁))
      ((hRead _ h₂).trans (hsz _ h₂))).trans_eq (two_mul _).symm
  intro r hr
  obtain ⟨hS, hK, hpl⟩ := hrules r hr
  exact ⟨key _ _ _ _ hS hK, fun f hf => ⟨key _ _ _ _ hS (hpl f hf).1, key _ _ _ _ hS (hpl f hf).2⟩⟩

end AbcNumberFields.DegreeFree
