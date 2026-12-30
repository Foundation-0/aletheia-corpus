module

public import AbcConjecture.Foundations.DiagonalArgument.Indicators

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit)
open Fintype (card)
noncomputable section

class Val where
  a : ℕ
  Tb : Type
  [fin : Fintype Tb]
  var : Tb → ℕ
  φ : Tb → (Fin a → F) → SignType × ℤ
attribute [instance] Val.fin

@[reducible] def Val.nil : Val := ⟨0, Empty, nofun, nofun⟩
def Val.IsBoundedValues (V : Val) (D lo hi : ℕ) : Prop := ∀ t : V.Tb, lo ≤ V.var t ∧ V.var t < hi ∧ ∀ v, |(V.φ t v).2| ≤ D
def Val.Has (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∃ (t : V.Tb) (e : κ ↪ Fin V.a), V.var t = i ∧ ∀ v, V.φ t v = ψ fun k => v (e k)
def Val.ValuesSubset (V V' : Val) : Prop := ∀ t : V.Tb, V'.Has (V.var t) (V.φ t)

section
variable [V : Val]
abbrev Ar := Fin 3 ⊕ Fin V.a
abbrev Fac := ((Fin 3 → F) → SignType) ⊕ V.Tb × (F → F) × (Fin V.a → F → F)
def Fac.ev (f : Fac) (v : Ar → F) : WeightRing :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (V.φ c.1 fun k => c.2.2 k (v (.inr k))) else 1

def IsPlainNet {ι : Type} (s : ℕ) (Φ : (ι → F) → WeightRing) : Prop :=
  ∃ (A Cn : Type) (_ : Fintype A) (_ : Fintype Cn) (arg : Cn → Ar → ι ⊕ A) (rel : Cn → Fac),
    card A ≤ s ∧ card Cn ≤ s ∧ ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)

def HasCoverNet {T : ℕ} {ι : Type} (s : ℕ) (Θ : (Bits T → ι → F) → WeightRing) : Prop :=
  ∃ (A Cn : Type) (_ : Fintype A) (_ : Fintype Cn) (arg : Cn → Ar → Bits T × (ι ⊕ A)) (rel : Cn → Fac),
    card A ≤ s ∧ card Cn ≤ s ∧ ∀ x, Θ x = ∑ u : Bits T → A → F, ∏ g, ∏ c, (rel c).ev fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2

def HasAdviceCoverNet {T : ℕ} {ι I : Type} (s α : ℕ) (Φ : I → (Bits T → ι → F) → WeightRing) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (Θ : (Bits T → D ⊕ ι → F) → WeightRing) (d : I → Bits T → D → F), card D ≤ α ∧ HasCoverNet s Θ ∧
    ∀ i x, Θ (fun g => Sum.elim (d i g) (x g)) = Φ i x
abbrev IsSingleAdviceNet {T : ℕ} {ι : Type} (s α : ℕ) (Φ : (Bits T → ι → F) → WeightRing) : Prop := HasAdviceCoverNet s α fun _ : Unit => Φ

abbrev BitWord (l : ℕ) := Bits l → F
def HasWordNet {ι : Type} {l : ℕ} (s : ℕ) (f : (ι → BitWord l) → WeightRing) : Prop :=
  IsPlainNet s fun x : ι × Bits l → F => f fun i p => x (i, p)
end

abbrev IsTableFreeNet {ι : Type} (s : ℕ) (Φ : (ι → F) → WeightRing) : Prop := @IsPlainNet Val.nil ι s Φ
def Fn {ι κ : Type} (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  IsTableFreeNet s fun x : ι ⊕ κ → F => ind ((fun k => x (.inr k)) = g fun i => x (.inl i))

end
end AbcFoundations.Diagonal
