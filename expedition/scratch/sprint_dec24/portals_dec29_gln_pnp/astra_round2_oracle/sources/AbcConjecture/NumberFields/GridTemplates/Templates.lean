import AbcConjecture.NumberFields.Calculus.LocalAlgebraStatements

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC.Gridded
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

class Size where
  sz : ℕ → ℕ
  big : ∀ k, 100 * k ^ 3 + 24 ≤ sz k
  grid : ℕ → ℕ → ℕ → ℕ
  grid_le : ∀ d n M, grid d n M ≤ gridSizeBound d n M

variable [Size]

abbrev Idx (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (Size.sz k)) × (Fin s → Fin (k * k * Size.sz k + 1)) × (Fin s → φ → Fin (k + 1)) × (Fin s → φ → Bool)

def side (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := Size.grid (Fintype.card ι) n (gM k s)
def toLarge {ι : Type} [Fintype ι] {n s k : ℕ} (g : ι → Fin (side ι n s k + 1)) (m : ι) : Fin (bT ι n s k + 1) :=
  (g m).castLE (Nat.succ_le_succ (Size.grid_le _ _ _))

section tpl
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

structure Large : Prop where
  le : s ≤ k
  pos : 0 < thC k s
  count : rB k s s / Size.sz k < (thC k s / 2) ^ Fintype.card (Var (templateDepth ι κ φ n s))
  theta : 3 ≤ thC k s * Size.sz k
  grid : side ι n s k < Size.sz k
  log : (k + 1 : ℝ) * Real.log ((gB (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤ eC k / k * Size.sz k
  words : (k + 2) ^ s * ((1 + (side ι n s k + 1) ^ Fintype.card ι) + 4) ≤ Size.sz k

variable {ι κ φ s k}
def mainTowerWeight₂ (x : Idx ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) / (Size.sz k : ℝ≥0)
def templateWeight₂ (x : Idx ι φ s k) : TemplateTower ι κ φ s → ℝ≥0
  | .inl l => mainTowerWeight₂ x l
  | .inr (.inr (.inr (.inl (_, l)))) => mainTowerWeight₂ x l
  | _ => 1
def stageExponent₂ (x : Idx ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (Size.sz k : ℝ)

variable (κ)
open Classical in
def Gam (i : Fin s) : LatticeWord (Letter (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k))) :=
  .sups (.atom (.t (.inr (.inr (i, fun _ => 0))) (StageTowers κ i) (2 * thC k s)))
    ((Finset.univ : Finset (ι → Fin (side ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, toLarge g))) (StageTowers κ i) (2 * thC k s)))

open Classical in
def omT (x : Idx ι φ s k) (i : Fin s) : TemplateTower ι κ φ s → ℝ≥0 := fun l => if l ∈ StageTowers κ i then templateWeight₂ x l else 0

open Classical in
def ruleAt (x : Idx ι φ s k) (i : Fin s) (Pre : LatticeWord (Letter (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k)))) :
    Rule (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k)) where
  z := .inr (.inl i)
  T := StageTowers κ i
  θ := thC k s
  ω := omT κ x i
  γ := cutLetterExponent k s (i + 1) (stageExponent₂ x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := placeExponent k s (i + 1) (x.2.2.1 i f), P := Pre ⊓ Gam κ n i ⊓ RelationTowerWord κ n }

def prefixMeetWord (x : Idx ι φ s k) : ℕ → LatticeWord (Letter (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k)))
  | 0 => RelationTowerWord κ n
  | j + 1 => if h : j < s then prefixMeetWord x j ⊓ (ruleAt κ n x ⟨j, h⟩ (prefixMeetWord x j)).K (.inl ()) else prefixMeetWord x j

def Kw (x : Idx ι φ s k) (i : Fin s) : LatticeWord (Letter (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k))) :=
  (ruleAt κ n x i (prefixMeetWord κ n x i)).K (.inl ())

variable (ι φ s k)
open Classical in
def gridTemplate (x : Idx ι φ s k) : Template where
  ι := TemplateTower ι κ φ s
  V := TemplatePoint ι s (bT ι n s k)
  fin := inferInstance
  dec := decTw ι κ φ s
  k := Size.sz k
  n := n
  dep := templateDepth ι κ φ n s
  τ := templateWeight₂ x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => ruleAt κ n x i (prefixMeetWord κ n x i)
end tpl

end AbcNumberFields.BlockC.Gridded
