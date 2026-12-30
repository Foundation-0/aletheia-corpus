import AbcConjecture.NumberFields.AllDegrees.ScaleSystems.WittPointRules.RelativeLengths
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LatticeLiouvilleInequality
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.PlaceLengthBound
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LetterLengthAtPlace
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.TightWordBounds
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.AdmissibleAtoms
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.WordSizes
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LatticeWordBound
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.JoinUpperBound
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.RuleWords
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.DepthAndPlaceSum

namespace AbcNumberFields.DegreeFree
open AbcFoundations AbcFoundations.Heights AbcNumberFields.E AbcNumberFields.E.MachineQ
open AbcFoundations.WittJets (Scale)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

variable {T : Template} {s : Scale} {m : ℕ} {dp : T.V → T.ι → ℝ} {p : ℕ} [Fact p.Prime]
  {W : JetTheory.ResData p} {A : Type} [Fintype A]

theorem rulesFor_wordValue (L : WordSlopeLaws T s m dp (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)))
    (hH : Hyp T s m) (hdp : ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ dp r.z f.ϖ ∧ dp r.z f.ϖ ≤ 1)
    (ξ : CombOver W T.n) (Z : A → NameSampleSpace → ZMod (p ^ T.n)) (wr : G.BlockVariableName T.dep → A → Witt p) (σ : ℝ)
    (Y : T.V → T.ι → Witt p) (hY : Y T.o = 0)
    (hRead : ∀ x ∈ words T s, |ValLat.val (x.eval L.val) -
      ValLat.val ((x.map (G.Atom.map fun v : PointWithRole T => Y v.1)).eval (atomValue ξ Z wr σ))| ≤
        wordSize₂ x * (1 / (1200 * (m : ℝ) ^ 6))) :
    E.RulesFor T (fun x x' => ValLat.rel (wordValue ξ Z wr σ s Y x) (wordValue ξ Z wr σ s Y x'))
      dp (1 / m) := by
  have hε : (0 : ℝ) ≤ (1 / (1200 * (m : ℝ) ^ 6)) := by positivity
  have hw : 14 * m ^ 3 ≤ 35 * m ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
  have hIo := RulesAtPrimeProofs.ioLeOf RulesAtPrimeProofs.tightWord
  have hCon := conTOf hIo scaleWordsAdmissible_holds movingWordsAdmissible_holds smallWordsAdmissible_holds wszUp ruleSize RulesAtPrimeProofs.rule_word_bounds
  have hPl := placeL_of hIo hCon smallWordsAdmissible_holds movingWordsAdmissible_holds wszUp ruleSize RulesAtPrimeProofs.rule_word_bounds RulesAtPrimeProofs.eval_up_le_eval_up_K
  have hR := lattice_rule_of_slope_laws hPl RulesAtPrimeProofs.tightWord smallWordsAdmissible_holds movingWordsAdmissible_holds wszUp RulesAtPrimeProofs.eval_up_le_eval_M
    RulesAtPrimeProofs.eval_M_le_corner ruleSize RulesAtPrimeProofs.rule_word_bounds RulesAtPrimeProofs.eval_up_le_eval_up_K
  have hrd := abs_rel_sub_rel_wordValue_le L hH hε le_rfl ξ Z wr σ Y hY hRead
  obtain ⟨-, -, hk⟩ := hH.wf.card
  intro r hr
  have hrule := hR T s m dp _ _ L hH hε hw r hr
  obtain ⟨-, -, -, hγ0, hγk, hlen, hpl⟩ := RulesAtPrimeProofs.rule_word_bounds T hH.wf T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ dp r.z f.ϖ * f.g ∧ dp r.z f.ϖ * f.g ≤ T.k := by
    intro f hf
    obtain ⟨hd0, hd1⟩ := hdp r hr f hf
    obtain ⟨hg0, hgk, -⟩ := hpl f hf
    exact ⟨mul_nonneg hd0 hg0, (mul_le_mul hd1 hgk hg0 zero_le_one).trans_eq (one_mul _)⟩
  obtain ⟨hC0, hC⟩ :=
    place_sum_bound r.pl (fun f => dp r.z f.ϖ * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, hr2⟩ := hrd r hr
  have ht := transferAdd r.pl (fun f => dp r.z f.ϖ * f.g)
    (fun f => ValLat.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => ValLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => ValLat.rel (wordValue ξ Z wr σ s Y r.S) (wordValue ξ Z wr σ s Y f.P))
    (fun f => ValLat.rel (wordValue ξ Z wr σ s Y r.S)
      (wordValue ξ Z wr σ s Y (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (ValLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (ValLat.rel (wordValue ξ Z wr σ s Y r.S) (wordValue ξ Z wr σ s Y (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity)
    (fun f hf => (hc f hf).1) hr1 hr2 hrule
  exact ht.trans (add_le_add le_rfl (lengthTransferErrorBound_holds T.k m _ r.γ s.N hk hH.k hH.mN hC0 hC hγ0 hγk))

end AbcNumberFields.DegreeFree
