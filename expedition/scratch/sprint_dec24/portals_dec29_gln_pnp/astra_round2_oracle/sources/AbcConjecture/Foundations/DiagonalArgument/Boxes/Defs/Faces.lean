module

public import AbcConjecture.Foundations.DiagonalArgument.Rewriting
public import AbcConjecture.Foundations.DiagonalArgument.Nets.Size
import AbcConjecture.Foundations.DiagonalArgument.Rewriting.Pushforward

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit)
open Fintype (card)
noncomputable section

lemma literal_comp_literal {ι κ : Type} {f : (ι → F) → F} {g : (κ → F) → ι → F} (hf : Lit f) (hg : ∀ i, Lit (g · i)) :
    Lit fun x => f (g x) :=
  let ⟨i, φ, e⟩ := hf
  let ⟨j, ψ, e'⟩ := hg i
  ⟨j, φ ∘ ψ, fun x => (e _).trans (congrArg φ (e' x))⟩

lemma HasAdviceCoverNet.of_nil [V : Val] {T s α : ℕ} {ι I : Type} {Φ : I → (Bits T → ι → F) → WeightRing} (H : @HasAdviceCoverNet Val.nil _ _ _ s α Φ) :
    HasAdviceCoverNet s α Φ := HasAdviceCoverNet.lift' (V := Val.nil) (fun t => Empty.elim t) H

lemma card_copies (T : ℕ) (A : Type) [Fintype A] : card (Bits T → A → F) = 2 ^ (card A * 2 ^ T) := by
  simp [pow_mul]

lemma sum_nrm_copies {D T m : ℕ} {A : Type} [Fintype A] {f : (Bits T → A → F) → WeightRing}
    (hf : ∀ u, nrm D (f u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, nrm D (f u) ≤ 2 ^ ((m + card A) * 2 ^ T) := by
  rw [add_comm, add_mul]
  exact sum_nrm_le_card (card_copies T A).le hf

def faceParts (X S S' : Type) : (X → S ⊕ S' → F) ≃ (X → S → F) × (X → S' → F) where
  toFun a := (fun g s => a g (.inl s), fun g s => a g (.inr s))
  invFun p g := Sum.elim (p.1 g) (p.2 g)
  left_inv a := by ext g (s | s) <;> rfl
  right_inv _ := rfl

lemma ind_faceParts {X S S' : Type} (a b : X → S ⊕ S' → F) :
    (ind (a = b) : WeightRing) = ind ((faceParts X S S' a).1 = (faceParts X S S' b).1) *
      ind ((faceParts X S S' a).2 = (faceParts X S S' b).2) := by
  rw [ind_mul, ← Prod.ext_iff, (faceParts X S S').apply_eq_iff_eq]

lemma equalityTestNet_equal [Val] {T : ℕ} {κ S : Type} [Fintype S] (l r : S → κ) :
    IsSingleAdviceNet (card S) 0 fun x : Bits T → κ → F => ind ((fun g s => x g (l s)) = fun g s => x g (r s)) :=
  (HasAdviceCoverNet.loc (isPlainNet_forall fun s : S => isPlainNet_one_ind (.var (l s)) (.var (r s)) (.var (r s)) fun a b _ => a = b)).mono
    (by simp) le_rfl fun _ x => by simp only [prod_ind, funext_iff]

namespace RewritesAtCenter
variable {Fr : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T] {Φ Φ' : Z → T → T → WeightRing}

lemma pad (H : RewritesAtCenter Fr h i k c Φ Φ') (T' : Type) [Fintype T'] :
    RewritesAtCenter Fr h i k c (fun z (a b : T × T') => Φ z a.1 b.1 * ind (a.2 = b.2))
      fun z a b => Φ' z a.1 b.1 * ind (a.2 = b.2) :=
  ((under (m := 0) (A := Unit) H (fun _ (a b : T') _ => ind (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (IsSignOrZero.ind _).ep) fun _ _ _ => by simpa using nrm_ind_le _).faces (.prodComm T T')).congr
    (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]

lemma sign (H : RewritesAtCenter Fr h i k c Φ Φ') (r : Z' → Z) {M : Z' → WeightRing} (hM : ∀ z, IsSignOrZero (M z)) :
    RewritesAtCenter Fr h i k c (fun z a b => Φ (r z) a b * M z) fun z a b => Φ' (r z) a b * M z :=
  ((under (m := 0) (A := Unit) H (fun z (_ _ : Unit) _ => M z) (fun z _ _ _ => r z)
    (fun z _ _ _ => (hM z).ep) fun z _ _ => by simpa using (hM z).nrm_le).faces (Equiv.punitProd T).symm).congr
    (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end RewritesAtCenter

end
end AbcFoundations.Diagonal
