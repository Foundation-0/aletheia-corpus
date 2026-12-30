import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthStatement

noncomputable section
namespace AbcNumberFields.E.MachineQ
open AbcFoundations
open AbcFoundations.WittJets (LatticeWord Scale)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

variable {T : AbcNumberFields.Template} {s : Scale} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem WordSlopeLaws.placeLength_nonpos_of_le (L : WordSlopeLaws T s m dp w ε) {r : AbcNumberFields.Rule T.ι T.V} (hr : r ∈ T.rules)
    {f : AbcNumberFields.RulePlace T.ι T.V} (hf : f ∈ r.pl) {S S' : L.𝔏} (h : S ≤ S') : L.ix r f S S' ≤ 0 := by
  have h0 : ValLat.rel S S' = 0 := by simp [ValLat.rel, inf_eq_left.mpr h]
  simpa [h0] using L.slopeIndexLe r hr f hf S S'

theorem conTOf : ConTOf := by
  intro hIo _ hMov hSmall hWsz hRule hWords T s m dp w ε L hH hε hw r hr f hf
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h' := hH.mN
      simp [h] at h'
      exact absurd h' (by norm_num)
    · exact h
  have hw7 : 7 * m ^ 2 ≤ w := by nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M : LatticeWord (At T) := G.Scale.M T.dep s (V := PointWithRole T)
  set O : LatticeWord (At T) := G.Scale.O T.dep s (V := PointWithRole T)
  set Y : LatticeWord (At T) := .atom (G.Scale.near T.dep s ((r.z, true) : PointWithRole T) {f.ϖ} r.θ)
  set Y' : LatticeWord (At T) := .atom (G.Scale.near T.dep s (0 : PointWithRole T) {f.ϖ} (f.g + r.θ))
  have hAZ : ((M ⊓ Y) ⊔ O).All (fun a => At.IsOccurringAtom T m a ∧ At.For T (some r.z) a) :=
    hMov T s m hH r.z {f.ϖ} r.θ ((hWords T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have hAO : ((M ⊓ Y') ⊔ O).All (fun a => At.IsOccurringAtom T m a ∧ At.For T none a) :=
    hSmall T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨((hRule T hH.wf r hr).2 f hf).2, hH.wf.zero⟩
  have sZ : wordSize₂ (M ⊓ Y) + wordSize₂ O ≤ w := by
    have h : wordSize₂ (M ⊓ Y) + wordSize₂ O ≤ 7 * m ^ 2 * 1 := hWsz T s m hH true (.atom (.t r.z {f.ϖ} r.θ))
    linarith
  have sO : wordSize₂ M + wordSize₂ Y' ≤ w := by
    have h : wordSize₂ M + wordSize₂ Y' + wordSize₂ O ≤ 7 * m ^ 2 * 1 :=
      hWsz T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    linarith
  have io1 := hIo T s m dp w ε L hε (some r.z) (M ⊓ Y) O hAZ.1 hAZ.2 sZ
  have io2 := hIo T s m dp w ε L hε none M Y' hAO.1.1 hAO.1.2 sO
  have con : L.ix r f (Y.eval L.val) (Y'.eval L.val) ≤ ε := L.con r hr f hf
  have split := L.slopeIndexSup r hr f hf (M ⊓ Y) O (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have meet := L.slopeIndexInf r hr f hf M Y' (M.eval L.val ⊓ Y.eval L.val)
  have tri1 := L.slopeIndexTriangle r hr f hf (M.eval L.val ⊓ Y.eval L.val) (M.eval L.val ⊓ Y'.eval L.val)
    (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have tri2 := L.slopeIndexTriangle r hr f hf (M.eval L.val ⊓ Y.eval L.val) (Y.eval L.val) (Y'.eval L.val)
  have h1 := L.placeLength_nonpos_of_le hr hf
    (le_sup_right : O.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h2 := L.placeLength_nonpos_of_le hr hf
    (le_sup_left : M.eval L.val ⊓ Y'.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h3 := L.placeLength_nonpos_of_le hr hf (inf_le_left : M.eval L.val ⊓ Y.eval L.val ≤ M.eval L.val)
  have h4 := L.placeLength_nonpos_of_le hr hf (inf_le_right : M.eval L.val ⊓ Y.eval L.val ≤ Y.eval L.val)
  simp only [LatticeWord.eval_inf, LatticeWord.eval_sup] at io1 io2 split meet
  have hwε : ε ≤ w * ε := by nlinarith
  show L.ix r f (M.eval L.val ⊓ Y.eval L.val ⊔ O.eval L.val) (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val) ≤ 7 * w * ε
  linarith

end AbcNumberFields.E.MachineQ
