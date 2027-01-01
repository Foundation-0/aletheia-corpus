import Erdos1183.WorldStrip

/-! Use the actual key alphabet also for the imported trials.
No exposed entries are required at heights before all origins. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {ι Y : Type*} {x y : ℕ}

def Spans (P : World) (L : Finset ℕ) (J u : ℕ) :=
  u < nextEpoch J ∧ ∃ i ∈ L, epoch P.B i ≤ u

def Carries (P : World) (L : Finset ℕ) (J u l : ℕ) :=
  P.Spans L J u ∧ u < J ∧ l ≤ group u

structure Circuit (P : World) (S L : Finset ℕ) (J : ℕ) (ι : Type*) extends Strip P S L ι where
  trial : ∀ u l, P.KeysAt S u l → ι
  residual : ∀ u, P.KeysAt S u 0 → Finset ι
  allowed : ∀ u, P.KeysAt S u 0 → Prop
  inj : ∀ u l, P.Carries L J u l → Function.Injective (trial u l)
  sep : ∀ u l, P.Carries L J u l → ∀ t m, P.Carries L J t m →
    ∀ k q, trial u l k = trial t m q → u = t ∧ l = m
  late : ∀ i ∈ L, ∀ u l, P.Carries L J u l → epoch P.B i ≤ u →
    ∀ k, ∀ x ∈ S, trial u l k ∉ support i x
  diff : ∀ i ∈ L, ∀ u l, P.Carries L J u l →
    ∀ k, ∀ x ∈ S, trial u l k ≠ gpin i x
  raw : ∀ i ∈ L, ∀ x ∈ S, ∀ u, P.Spans L J u → ∀ k, gpin i x ∉ residual u k
  split : ∀ t l, P.Carries L J t l → ∀ q, ∀ u, P.Spans L J u →
    ∀ k, trial t l q ∉ residual u k
  keptTrial : ∀ u l, P.Carries L J u l → ∀ x : S,
    trial u l (P.phase.key S u l x) ∈ footprint x.val
  trackTrial : ∀ u l, P.Carries L J u l → ∀ k, ∀ x ∈ S,
    trial u l k ∈ footprint x → k.val = P.phase.name u l x
  keptMask : ∀ u, P.Spans L J u → ∀ x : S, residual u (P.phase.key S u 0 x) ⊆ footprint x.val
  trackMask : ∀ u, P.Spans L J u → ∀ x : S, ∀ y ∈ S, ∀ a ∈ residual u (P.phase.key S u 0 x),
    a ∈ footprint y → P.baseName x.val = P.baseName y

namespace Circuit
variable (c : Circuit P S L J ι)

def opens (f : ι → Bool) (u : ℕ) (k : P.KeysAt S u 0) : Bool :=
  decide (c.allowed u k ∧ f ∈ passes (c.residual u k))

structure Realizes (c : Circuit P S L J ι) (read : (ι → Bool) → Record) (p : Bank ι) : Prop
    extends c.toStrip.Realizes read p where
  rate : ∀ u l, P.Carries L J u l → ∀ k,
    (p (c.trial u l k)).1 = gate (epoch P.B u) u (budget u) l
  sample : ∀ f u l, P.Carries L J u l → ∀ x : S,
    (read f).trial u l x.val = f (c.trial u l (P.phase.key S u l x))
  cover : ∀ f u, P.Spans L J u → ∀ x : S,
    (read f).super (epoch P.B u) x.val = c.opens f u (P.phase.key S u 0 x)

end Circuit
end World
end
end Erdos1183
