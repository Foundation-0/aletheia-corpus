import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthStatement

noncomputable section
namespace AbcNumberFields.E.MachineQ
open AbcFoundations
open AbcFoundations.WittJets (LatticeWord Scale)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

private theorem rel_eq_zero_of_le {𝔏 : Type} [Lattice 𝔏] [ValLat 𝔏] {a b : 𝔏} (hab : a ≤ b) : ValLat.rel a b = 0 := by
  simp [ValLat.rel, inf_eq_left.mpr hab]

theorem placeL_of : PlaceLOf := by
  unfold PlaceLOf PlaceL
  intro hIo hCon hOk _ hWsz hRS hW hKGe T s m dp w ε L hH hε hw r hr f hf
  set S := L.ev T true r.S
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set tf := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, hRSf⟩ := hRS T hH.wf r hr
  obtain ⟨hPok, hOlet⟩ := hRSf f hf
  have hPsz : wordSize₂ f.P ≤ T.k := ((hW T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have hPup := hOk T s m hH f.P hPok
  have hOup := hOk T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨hOlet, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have hsz : wordSize₂ (up T s false f.P) + wordSize₂ (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := hWsz T s m hH false f.P
    have h2 := hWsz T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    have h3 : wordSize₂ (LatticeWord.atom (AbcNumberFields.Letter.t T.o {f.ϖ} (f.g + r.θ)) : LatticeWord (AbcNumberFields.Letter T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * wordSize₂ f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (hPsz.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * wordSize₂ f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.slopeIndexTriangle r hr f hf S (P ⊓ O) K
  have e2 := L.slopeIndexLe r hr f hf (P ⊓ O) K
  have hPOK : P ⊓ O ≤ K := (hKGe T s L.val r).2 f hf
  rw [rel_eq_zero_of_le hPOK, mul_zero] at e2
  have e3 := L.slopeIndexInf r hr f hf (up T s false f.P) (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have e4 := L.slopeIndexTriangle r hr f hf S tf O
  have e5 := L.slopeIndexLe r hr f hf S P
  have e6 := L.slopeIndexLe r hr f hf S tf
  have e7 := hCon T s m dp w ε L hH hε hw r hr f hf
  have e8 := hIo T s m dp w ε L hε none _ _ hPup hOup hsz
  change L.ix r f S (P ⊓ O) ≤ L.ix r f S P + L.ix r f S O + L.io P O at e3
  change L.io P O ≤ 3 * w * ε at e8
  change L.ix r f S K ≤ c * (ValLat.rel S P + ValLat.rel S tf) + 10 * w * ε
  rw [mul_add]
  linarith

end AbcNumberFields.E.MachineQ
