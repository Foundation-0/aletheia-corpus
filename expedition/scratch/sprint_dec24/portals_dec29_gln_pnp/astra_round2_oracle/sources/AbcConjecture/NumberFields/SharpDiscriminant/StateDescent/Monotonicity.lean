module
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Defs

@[expose] public section

namespace AbcNumberFields.SharpDiscriminant.StateDescentLemmas

theorem pow_le_pow_of_le_of_le {X X' b b' : ℕ} (hX : 1 ≤ X) (hXX : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  (Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left hXX b')

theorem Small.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : Small X b P) (hX : 1 ≤ X)
    (hXX : X ≤ X') (hb : b ≤ b') : Small X' b' P :=
  ⟨h.1.trans hb, h.2.trans (pow_le_pow_of_le_of_le hX hXX hb)⟩

theorem SmallPoly.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : SmallPoly X b q) (hX : 1 ≤ X) (hXX : X ≤ X') (hb : b ≤ b') : SmallPoly X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX hXX hb⟩

def State.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : State X b s r a) (hX : 1 ≤ X) (hXX : X ≤ X')
    (hb : b ≤ b') : State X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (pow_le_pow_of_le_of_le hX hXX hb),
    fun i j => (S.inv.2.2.2 i j).trans (pow_le_pow_of_le_of_le hX hXX hb)⟩
  scale := S.scale
  scale_spec := ⟨S.scale_spec.1, S.scale_spec.2.trans (pow_le_pow_of_le_of_le hX hXX hb)⟩
  eqn := S.eqn
  eqn_spec := fun i => ⟨(S.eqn_spec i).1, (S.eqn_spec i).2.1.mono hX hXX hb, (S.eqn_spec i).2.2⟩

theorem stateMono : StateMono :=
  ⟨fun _ _ _ _ _ _ _ _ S hX hXX hb => ⟨S.mono (by omega) hXX hb, rfl⟩,
    fun _ _ _ _ _ _ hX hXX hκ ⟨H, h0, hs, he⟩ => ⟨H, h0, hs.mono (by omega) hXX hκ, he⟩⟩

end AbcNumberFields.SharpDiscriminant.StateDescentLemmas
