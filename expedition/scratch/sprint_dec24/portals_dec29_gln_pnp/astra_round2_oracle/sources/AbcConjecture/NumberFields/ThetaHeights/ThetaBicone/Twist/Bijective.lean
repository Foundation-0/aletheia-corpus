module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Statements

@[expose] public section

namespace AbcNumberFields.ThetaHeights

private theorem twistCharacteristic_injective {g M : ℕ} (hM : 0 < M) {k : ℕ}
    (hk : Nat.Coprime k M) : Function.Injective (twistCharacteristic (g := g) hM k) := by
  intro c c' h
  simp only [twistCharacteristic, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  refine Prod.ext h1 (funext fun j => Fin.ext ?_)
  have hj := congrArg (fun f => ((f j : Fin M) : ℕ)) h2
  simp only at hj
  have hmod : k * (c.2 j : ℕ) ≡ k * (c'.2 j : ℕ) [MOD M] := hj
  have hb := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hk) hmod
  unfold Nat.ModEq at hb
  rwa [Nat.mod_eq_of_lt (c.2 j).isLt, Nat.mod_eq_of_lt (c'.2 j).isLt] at hb

theorem twistBijective_holds : TwistBijective := by
  intro g M hM k hk
  have hfin : Finite (Characteristic g M) :=
    inferInstanceAs (Finite ((Fin g → Fin M) × (Fin g → Fin M)))
  exact ⟨Equiv.ofBijective _
    (Finite.injective_iff_bijective.mp (twistCharacteristic_injective hM hk)), fun _ => rfl⟩

end AbcNumberFields.ThetaHeights
