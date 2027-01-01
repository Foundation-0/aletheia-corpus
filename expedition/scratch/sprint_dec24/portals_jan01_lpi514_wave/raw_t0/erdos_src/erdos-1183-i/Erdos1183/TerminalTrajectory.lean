import Erdos1183.TerminalSignature
import Erdos1183.TerminalMultiplicity
import Erdos1183.TerminalBundles

/-! Main trajectory consequences on translated ideal supports and
exposed independent lists. The modulus is chosen afresh for a
given finite palette, with no simultaneous selection requirement. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α ι : Type*} [DecidableEq α] [Fintype ι] {S B : Finset ℕ} {E : Finset ℤ}
variable {wt : α → ℕ} {Y : Finset α} {C : ℕ → Fin k → ℤ} {A : ℕ → ι → ℤ}
variable {D e l a K R : ℕ}

def PaletteBits (k R e l D : ℕ) := primeCap e l ^ (1+k+R) ≤ 2^D

theorem Palette.certificate (h : Palette S C A E)
    (he : E.card ≤ e) (hl : ∀ z ∈ E, z.natAbs ≤ 2^l)
    (hD : PaletteBits k (Fintype.card ι) e l D) :
    ∃ p, p.Prime ∧ p^(1+k+Fintype.card ι) ≤ 2^D ∧ Modular S (signature p C A) (liftQ A) := by
  obtain ⟨p,hp,hprime,hd⟩ := palette_prime he hl
  exact ⟨p,hprime,(Nat.pow_le_pow_left hp _).trans hD,h.modular hd⟩

theorem Modular.uniform_tests {β : Type*} [AddCommGroup β] [Fintype β]
    {tag : ℕ → β} {vec : ℕ → Fin R → ℚ} (h : Modular S tag vec)
    (hs : ∀ U ⊆ Y, a + weight wt U ∈ S) (hD : Fintype.card β ≤ 2^D) :
    ∃ code : Finset α → Fin (2^D), CodeTests wt Y code (fun U => vec (a+weight wt U)) D := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card β ≤ Fintype.card (Fin (2^D)) by simpa using hD)
  have ht := h.tests hs hD
  refine ⟨fun U => f (tag (a+weight wt U)),⟨(card_le_univ _).trans ?_,?_,?_⟩⟩
  · exact (Fintype.card_fin _).le
  · intro U hu V hv he
    exact ht.recover U hu V hv (f.injective he)
  · intro U hu V hv W hw Z hz hd h₁ h₂
    exact ht.orth U hu V hv W hw Z hz hd (f.injective h₁) (f.injective h₂)

theorem Palette.trajectory_tests (h : Palette S C A E)
    (he : E.card ≤ e) (hl : ∀ z ∈ E, z.natAbs ≤ 2^l)
    (hD : PaletteBits k (Fintype.card ι) e l D)
    (hs : ∀ U ⊆ Y, a + weight wt U ∈ S) :
    ∃ (code : Finset α → Fin (2^D)) (vec : Finset α → Fin (Fintype.card ι) → ℚ),
      CodeTests wt Y code vec D := by
  obtain ⟨p,hp,hcard,hm⟩ := h.certificate he hl hD
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨code,ht⟩ := hm.uniform_tests hs ((signature_card (p := p)).le.trans hcard)
  exact ⟨code,_,ht⟩

variable [PartialOrder α] [Fintype α]

theorem Palette.trajectory (h : Palette S C A E)
    (he : E.card ≤ e) (hl : ∀ z ∈ E, z.natAbs ≤ 2^l)
    (hD : PaletteBits k (Fintype.card ι) e l D)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hw : ∀ x, 0 < wt x) (hcap : ∀ e, 0 < e → RowBound S e K) :
    WidthLE α (bundleSize (Fintype.card ι) D (K+1)) ∧
      ∀ t, (rankFamily wt t).card ≤ 2^(D*bundleSize (Fintype.card ι) D (K+1)) := by
  obtain ⟨p,hp,hcard,hm⟩ := h.certificate he hl hD
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hb : Fintype.card (ModCode k ι p) ≤ 2^D := signature_card.le.trans hcard
  have hwidth := hm.width hs hw hb hcap
  exact ⟨hwidth,hm.rank_card hs hw hwidth hb⟩

end Erdos1183.Terminal
