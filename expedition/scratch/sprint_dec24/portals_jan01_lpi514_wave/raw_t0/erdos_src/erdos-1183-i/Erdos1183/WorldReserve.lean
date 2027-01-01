import Erdos1183.WorldInstrument
import Erdos1183.WorldPrior
import Erdos1183.WorldAdmission

/-! The source need only bound one old hit per observed base key,
even if a witness repeats a key many times. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {ι Y : Type*} {x y : ℕ}
variable {A B D U V : ℕ} {α Ξ : Type*} {R : α → Record}
variable [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι]

structure Presentation (P : World) (S : Finset ℕ) (A B D U V : ℕ) (R : α → Record)
    (Ξ Y ι : Type*) [Fintype Ξ] [Fintype Y] where
  source : Source α Ξ Y ι
  pins : Pins ι Y
  frozen : Ξ → Record
  valid : pins.Valid P S A B D U V
  reserved : ∀ ξ, pins.Reserved P S B V (source.old ξ)
  decoded : ∀ ξ y, pins.Decoded P S A B D U V (frozen ξ) y (source.bank ξ y) (R ∘ source.decode ξ y)

namespace Presentation
open Pins

variable (w : Presentation P S A B D J (nextEpoch J) R Ξ Y ι)
    (hc : Covers P L A B D J (nextEpoch J))

def bill (P : World) (p : Pins ι Y) (t : ℕ) (O : ℕ → ℕ) (ho : ∀ j, 2 ≤ O j)
    (hp : ∀ x u, 0 < p.cost x u) : Register ℕ Y where
  origin := O
  stop := t
  startOf := epoch P.B
  A u := budget u
  hit := p.hit
  mass j u := 2*p.cost j u
  residual j u := Zrate (epoch P.B u) / p.cost j u
  nn _ := Nat.cast_nonneg _
  basic j u := ⟨div_nonneg (Zrate_pos _).le (hp j u).le,mul_nonneg (by norm_num) (hp j u).le⟩
  restored j u := by
    rw [mul_left_comm,div_mul_cancel₀ _ (hp j u).ne']
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ho j) (Zrate_pos _).le

def apparatus (ξ : Ξ) (y : Y) : Circuit P S L J ι :=
  circuit (w.decoded ξ y) w.valid hc

theorem allocate (ξ : Ξ) (t : ℕ) (O : ℕ → ℕ) (ho : ∀ j, 2 ≤ O j) :
    Allocation (w.apparatus hc ξ) (w.source.bank ξ) t O
      (bill P w.pins t O ho (w.reserved ξ).pos) := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · intro y u hu x h
    change y ∈ w.pins.hit (pickKey _) u at h
    rw [(mask_eq w.valid hc hu x).2] at h
    exact h
  intro y u hu x
  change (∏ k ∈ w.pins.set P S u (P.phase.key S u 0 x), (w.source.bank ξ y k).1) ≤
    Zrate (epoch P.B u) / w.pins.cost x.val u
  rw [(mask_eq w.valid hc hu x).1]
  exact (le_div_iff₀ ((w.reserved ξ).pos _ _)).mpr
    ((w.decoded ξ y).price _ (hc.low hu) hu.1 _ x.property).le

variable [Fintype α] {μ : Law α} {c : ℝ}

def prior (ha : P.Against S A B R μ w.source.law c)
    (hn : 0 ≤ c) (hp : c * (4*2^nextEpoch J) ≤ 1) :
    P.Prior J S L R μ Ξ Y ι where
  source := w.source
  circuit := w.apparatus hc
  realizes ξ y := realizes (w.decoded ξ y) w.valid hc
  rate := c
  nn := hn
  light := hp
  compare _ ht := ha.sites ht
  reserve := by
    intro ξ t ht O ho I hi hin hm
    refine ⟨_,w.allocate hc ξ t O ho,?_⟩
    intro T tt sel hs
    refine (w.reserved ξ).selected T (Subset.trans tt hi) (hin.mono (coe_subset.mpr tt)) sel ?_
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (hs _ hx)
    have hh := hm _ (tt hx)
    exact ⟨(hc.first _ hh).trans ((epoch_le (hc.high _ hh)).trans
      ((Nat.le_add_right _ _).trans h₁.le)),h₂.trans_lt ht⟩

theorem admits (w : Presentation P S A B D J J R Ξ Y ι) (batch : P.Batch J S L)
    (hc : Covers P (Lid.newBands L J) A B D J J)
    (ha : P.Against S A B R μ w.source.law c)
    (hn : 0 ≤ c) (hp : c * (4*2^nextEpoch J) ≤ 1)
    (h : List (Lid.Sample P S L J)) (hh : h.length = moment J) :
    Nonempty (Lid.Prior P S L J R μ h Record.View Ξ Y ι) :=
  batch.entrance ha hn hp (fun ξ y => ⟨_,original (w.decoded ξ y) w.valid hc⟩) h hh

end Presentation
end World
end
end Erdos1183
