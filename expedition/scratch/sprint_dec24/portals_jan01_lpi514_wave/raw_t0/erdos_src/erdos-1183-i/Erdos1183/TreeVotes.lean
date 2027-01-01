import Erdos1183.TreeProjectRates
import Erdos1183.TreeGuards

/-! The actual votes. For each colour there is a full sparse test
and a finite menu of terminal tests. All types have logarithmic
labels; the read alphabet uses the relevant fair observation. -/

namespace Erdos1183.Tree.Compare.Clock.Labels
open Finset Filter Growth Growth.Time Growth.Design Word Terminal.Run Address
open Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {Ω : Type} {B H L N C i j m n : ℕ} {r : Address} {F : Profile B}
    {A : Setup F} {P : World} {S : Finset ℕ} {w : Ω → ℕ → Bool}
    {v : Kit H} {ω : Ω} {b : Bool}

abbrev Tag := ℕ × ℕ × Option Flavor × Bool
abbrev Test := Address × Tag
abbrev Name := (Address × Bool) ⊕ (History × Tag)

def types (n : ℕ) : Finset Tag :=
  range (idx n+1) ×ˢ range (idx n+4) ×ˢ univ

def form (P : World) (C n : ℕ) (t : Tag) :=
  t.1 = idx n ∧ match t.2.2.1 with
  | none => t.2.1 = 0
  | some f => ValidFlavor P C f t.2.1 n

def tests (F : Profile B) (P : World) (C N L : ℕ) (r : Address) : Finset Test :=
  ((types r.n).filter fun t =>
    Legal F N L r ∧ Past F r ∧ form P C r.n t).image fun t => (r,t)

def name (x : Test) : Name :=
  match x.2.2.2.1 with
  | none => Sum.inl (x.1,x.2.2.2.2)
  | some _ => Sum.inr (x.1.history,x.2)

def chosen (A : Setup F) (P : World) (S : Finset ℕ) (C N L : ℕ)
    (w : Ω → ℕ → Bool) (x : Test) : Set Ω :=
  let r := x.1
  let t := x.2
  let b := t.2.2.2
  {ω | Legal F N L r ∧ Past F r ∧ form P C r.n t ∧ Collar.Safe P.book C N r ∧
    Remote.Truncated P.book P.top (padAt r.n) r.region ∧
    match t.2.2.1 with
    | none => ¬ Setup.Thin P.kit P.top P.B r (w ω) b
    | some f => Bad A P S N C b f t.2.1 r.n (r.sites (w ω) b)}

def token (P : World) (i y : ℕ) :=
  (i,{x : ℕ | P.refined i x = P.refined i y})

theorem token_eq {x y : ℕ} :
    token P i x = token P j y ↔ i = j ∧ P.refined i x = P.refined i y := by
  constructor
  · intro h
    obtain ⟨rfl,he⟩ := Prod.mk.inj h
    exact ⟨rfl,show x ∈ {a : ℕ | P.refined i a = P.refined i y} by rw [← he]; exact rfl⟩
  rintro ⟨rfl,he⟩
  unfold token
  rw [he]

theorem types_mono : Monotone types := by
  intro n m h
  have hu : idx n ≤ idx m := lg_mono (lg_mono h)
  exact product_subset_product (range_mono (by omega)) (product_subset_product
    (range_mono (by omega)) (Subset.refl _))

theorem tagged {t : Tag} (h : t ∈ types n) :
    t.1 ≤ idx n ∧ t.2.1 ≤ idx n+3 := by
  simp [types] at h
  omega

def votes (A : Setup F) (P : World) (S : Finset ℕ) (C N L : ℕ)
    (w : Ω → ℕ → Bool) : Catalogue Test Tag Ω (ℕ × Set ℕ) where
  tests := tests F P C N L
  kind x := x.2
  types := types
  grows := types_mono
  sites x := x.1.region
  reads x := x.1.region.image (token P x.2.2.1)
  event := chosen A P S C N L w
  inside r x hx := by
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    exact Subset.refl _
  listed r x hx := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp ht).1

theorem mem_tests {x : Test} :
    x ∈ tests F P C N L r ↔ x.1 = r ∧ x.2 ∈ types r.n ∧
      Legal F N L r ∧ Past F r ∧ form P C r.n x.2 := by
  rcases x with ⟨u,t⟩
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨rfl,mem_filter.mp ha⟩
  rintro ⟨he,h⟩
  change u = r at he
  subst u
  exact mem_image.mpr ⟨_,mem_filter.mpr h,rfl⟩

theorem type_bits (n : ℕ) : Bits (types n).card (2*(idx n+4)+4) := by
  have hf : Fintype.card Flavor = 3 := by decide
  have hh : Fintype.card (Option Flavor × Bool) = 8 := by
    simp [Fintype.card_prod,Fintype.card_option,hf]
  rw [types,card_product,card_range,card_product,card_range,card_univ,hh]
  exact ((Bits.nat _).mul ((Bits.nat _).mul (Bits.refl 3))).mono (by omega)

theorem Scale.types_card {τ : ℕ} (h : Scale v τ F.R n) :
    (types n).card ≤ 2^units (lg n) F.c :=
  ((type_bits n).mono (h.digits.trans (units_mono F.positive.2.2.1
    (by have := F.chain;omega) _))).le

theorem Scale.types_le {τ : ℕ} (h : Scale v τ F.R n) :
    (types n).card ≤ n := by
  have hc : 2 ≤ F.c := by have := F.chain;omega
  have hh := h.large
  have hu : units (lg n) F.c ≤ lg n := by
    have : lg n / F.c ≤ lg n / 2 := Nat.div_le_div_left hc (by decide)
    unfold units
    omega
  have hn : 0 < n := lt_of_lt_of_le (by omega : 0 < lg n) (Nat.log_le_self 2 n)
  exact h.types_card.trans ((two_mono hu).trans (lg_lo hn))

end
end Erdos1183.Tree.Compare.Clock.Labels

