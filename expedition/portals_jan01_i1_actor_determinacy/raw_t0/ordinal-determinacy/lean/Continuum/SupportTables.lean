import Continuum.CommonLinks
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {E₀ : Expanded} {L₀ : Language}
local notation "J₀" => E₀.carrier
local notation "K₀" => world V J₀ I
open CanonicalContinuum.Definition
variable {π : Z → Prop} {n : ℕ} {C : Z}
variable {C₁ C₂ D₁ D₂ q₁ q₂ c d e f g h w : Z}
local notation "Y₀" => lists V I X
variable {σ : Z → Z} {Δ : UniversalDet.Ord → Z} {θ : UniversalDet.Ord}
local notation "src" => rankIn V η
local notation "tgt" => rankIn V ν

variable {Ω : Cardinal.{0}}
local notation "V₀" => vonNeumann Ω.ord
open UniversalDet.Limit

variable {A₁ : ℕ → UniversalDet.Ord → Z} {F₁ R₁ : UniversalDet.Ord → UniversalDet.Ord}
local notation "D₀" => Δ 0
local notation "Good₀" => Limit.Good Ω Δ 0 A₁ F₁

variable {A₂ : ℕ → UniversalDet.Ord → Z} {φ ψ : Form (Fin 1)}
variable {S₁ S₂ : Stages.Series}

variable {s₀ s₁ : Presentation} {B₀ : UniversalDet.Ord → Prop}
variable {r₀ r₁ : Recurrence.Rule} {P₁ P₂ R₂ G₁ G₂ U₁ U₂ : Z}
open UniversalDet.Limit.Family

abbrev Package (Ω : Cardinal.{0}) (K : Z) (κ : UniversalDet.Ord) (s : Presentation) (P R : Z) :=
  PresentedFrame s (fun _ => K) (fun _ => 0) Ω.ord κ P R

def Supports (Ω : Cardinal.{0}) (K : Z) (s : Presentation) (P R : Z)
    (B : UniversalDet.Ord → Prop) :=
  ∃ a : Set Z, a.Countable ∧ ∀ (κ : UniversalDet.Ord) (c : Package Ω K κ s P R),
    (∀ x ∈ a, Limit.Named c.M c.π x) → c.Supported (B ∘ Limit.up c.π)

def tableBound (L : UniversalDet.Ord → Selection s₀ K P R (fun _ _ _ _ => True))
    (i : UniversalDet.Ord) := max (L i).index (max (L i).carrier.rank (L i).relation.rank)

theorem table_small (k : Stage Ω K)
    (L : UniversalDet.Ord → Selection s₀ K P R (fun _ _ _ _ => True)) (i : UniversalDet.Ord) :
    tableBound L i < Ω.ord := by
  have t := (L i).order
  exact max_lt ((k.same _).mpr t.high) (max_lt (mem_vonNeumann.mp (k.small t.base.conditions))
    (mem_vonNeumann.mp (k.small t.base.order)))

theorem support_tables (v : Vopenka Ω) (b : Basis K)
    (h : RankLinks Ω.ord K B₀) (o : OuterOrders s₀ K P R Ω.ord B₀)
    (f : ∀ D, Basis D → (D : Set Z).Countable → Formed s₀ D)
    (r : ∀ i, B₀ i → Reflected K i)
    (L : UniversalDet.Ord → Selection s₀ K P R (fun _ _ _ _ => True))
    (high : ∀ i < Ω.ord, i < (L i).index)
    (q : ∀ δ, B₀ δ → ∀ i < δ, tableBound L i < δ) : Supports Ω K s₀ P R B₀ := by
  obtain ⟨l,z⟩ := h.ladders (Cardinal.isSuccLimit_ord v.1.aleph0_lt.le).pos
  obtain ⟨a,ct,data⟩ := b.tables
  unfold OuterOrders at o
  choose! A S t ok using o
  have cnt := ((((ladderNames_countable l).union ((cutNames_countable (Θ := Ω.ord) L).union ct)).insert
    (table Ω.ord t)).insert (table Ω.ord S)).insert (table Ω.ord A)
  refine ⟨_,cnt,?_⟩
  intro κ c named
  have u (x) (hx : x ∈ ladderNames l ∪ (cutNames Ω.ord L ∪ a)) :=
    named x (Or.inr (Or.inr (Or.inr hx)))
  have base := data c.collapse.toMap c.presented.ground c.stage
    (fun _ hx => u _ (Or.inr (Or.inr hx)))
  have links : c.HasLinks (B₀ ∘ Limit.up c.π) :=
    ⟨c.pull_ladders l z (fun x hx => u x (.inl hx)),c.read_orders A S t
      (named _ (.inl rfl)) (named _ (.inr (.inl rfl))) (named _ (.inr (.inr (.inl rfl)))) ok⟩
  have reflect (i : UniversalDet.Ord) (hi : i < c.θ) (k : B₀ (Limit.up c.π i)) :
      Reflected (c.D c.κ) i := by
    have low := (c.point_iff _).mp hi
    have y := r _ k
    exact ⟨(Iteration.direct_map c.inner.elem base.model b.model low).mpr y.toDirect,
      cut_elementary c.inner.elem base.model b.model.trans low y.elem⟩
  exact ⟨base,links,c.structured_of (f _ base c.inner.count) reflect,
    c.small_from_tables L high (fun x hx => u x (.inr (.inl hx)))
      (fun i y j z => max_lt_iff.mp (q _ y _ z))⟩
end
end CanonicalContinuum.Long
