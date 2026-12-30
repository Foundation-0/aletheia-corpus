import AbcConjecture.NumberFields.Calculus.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

section consts
def eC (k : ℕ) : ℝ := 1 / (12 * (k : ℝ) ^ 2)
def qC (k : ℕ) : ℝ := (k : ℝ) ^ 2 + k
def cC (k s j : ℕ) : ℝ := if j = 0 then 0 else 1 / (4 * qC k) * (eC k / (k : ℝ) ^ 2) ^ (s - j)
def thC (k s : ℕ) : ℝ := cC k s 1 * eC k / (20 * (k : ℝ) ^ 2)
def muC (k s j : ℕ) : ℝ := (1 + 2 * ((s - j : ℕ) : ℝ)) * thC k s
def nuC (k s j : ℕ) : ℝ := thC k s + qC k * ∑ i ∈ Finset.Ioc j s, cC k s i
def mC (k s j : ℕ) (N : ℝ) : ℕ := ⌊cC k s j * N⌋₊
def gC (k s j G : ℕ) : ℝ := G * (cC k s j - 2 * cC k s (j - 1) - 4 * thC k s) - 4 * thC k s
def placeExponent (k s j G : ℕ) : ℝ := max 0 (gC k s j G)
def cutLetterExponent (k s j : ℕ) (γ' : ℝ) : ℝ := cC k s j * γ' + muC k s j + thC k s
def gM (k s : ℕ) : ℕ := ⌈(k : ℝ) / thC k s⌉₊
def gB (d n k s : ℕ) : ℕ := gridSizeBound d n (gM k s)
def rB (k s j : ℕ) : ℝ := ((k : ℝ) ^ 2 / (3 * eC k) + 2) ^ (j + 1) / (cC k s 1 * eC k)
end consts

def bT (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := gB (Fintype.card ι) n k s

abbrev TemplateTower (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit
noncomputable instance (priority := high) decTw (ι κ φ : Type) (s : ℕ) : DecidableEq (TemplateTower ι κ φ s) := Classical.decEq _

abbrev TemplatePoint (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))

abbrev Idx (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (szC k)) × (Fin s → Fin (k * k * szC k + 1)) × (Fin s → φ → Fin (k + 1)) × (Fin s → φ → Bool)

section tpl
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

def templateDepth : TemplateTower ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n

variable {ι κ φ s k}
def mainTowerWeight (x : Idx ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) / (szC k : ℝ≥0)
def templateWeight (x : Idx ι φ s k) : TemplateTower ι κ φ s → ℝ≥0
  | .inl l => mainTowerWeight x l
  | .inr (.inr (.inr (.inl (_, l)))) => mainTowerWeight x l
  | _ => 1
def stageCutParameter (x : Idx ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (szC k : ℝ)

variable (κ)
open Classical in
def StageTowers (i : Fin s) : Finset (TemplateTower ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True
open Classical in
def RelationTowers : Finset (TemplateTower ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False
variable {κ}

variable (κ)
def TruePointWord (i : Fin s) : LatticeWord (Letter (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k))) := .atom (.t (.inr (.inl i)) (StageTowers κ i) (thC k s))
open Classical in
def Gam (i : Fin s) : LatticeWord (Letter (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k))) :=
  .sups (.atom (.t (.inr (.inr (i, fun _ => 0))) (StageTowers κ i) (2 * thC k s)))
    ((Finset.univ : Finset (ι → Fin (bT ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, g))) (StageTowers κ i) (2 * thC k s)))
def RelationTowerWord : LatticeWord (Letter (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k))) := .atom (.t (.inl ()) (RelationTowers κ) (thC k s))

open Classical in
def omT (x : Idx ι φ s k) (i : Fin s) : TemplateTower ι κ φ s → ℝ≥0 := fun l => if l ∈ StageTowers κ i then templateWeight x l else 0

open Classical in
def ruleAt (x : Idx ι φ s k) (i : Fin s) (Pre : LatticeWord (Letter (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k)))) :
    Rule (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k)) where
  z := .inr (.inl i)
  T := StageTowers κ i
  θ := thC k s
  ω := omT κ x i
  γ := cutLetterExponent k s (i + 1) (stageCutParameter x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := placeExponent k s (i + 1) (x.2.2.1 i f), P := Pre ⊓ Gam κ n i ⊓ RelationTowerWord κ n }

def partialMeetWord (x : Idx ι φ s k) : ℕ → LatticeWord (Letter (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k)))
  | 0 => RelationTowerWord κ n
  | j + 1 => if h : j < s then partialMeetWord x j ⊓ (ruleAt κ n x ⟨j, h⟩ (partialMeetWord x j)).K (.inl ()) else partialMeetWord x j

def Kw (x : Idx ι φ s k) (i : Fin s) : LatticeWord (Letter (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k))) :=
  (ruleAt κ n x i (partialMeetWord κ n x i)).K (.inl ())

variable (ι φ s k)
open Classical in
def indexedTemplate (x : Idx ι φ s k) : Template where
  ι := TemplateTower ι κ φ s
  V := TemplatePoint ι s (bT ι n s k)
  fin := inferInstance
  dec := decTw ι κ φ s
  k := szC k
  n := n
  dep := templateDepth ι κ φ n s
  τ := templateWeight x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => ruleAt κ n x i (partialMeetWord κ n x i)

open Classical in
def templateList : List Template := (Finset.univ : Finset (Idx ι φ s k)).toList.map (indexedTemplate ι κ φ n s k)
end tpl

section vals
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
def yv (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => eval z (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => (g m : ℤ)
    | .inr (.inl c) => eval (fun m => (g m : ℤ)) (ρ c)
    | .inr (.inr (.inl (j, f))) => eval (fun m => (g m : ℤ)) (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then (g m : ℤ) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def mainTowerVarEmbedding (n : ℕ) (v : Var (fun _ : ι => n)) : Var (templateDepth ι κ φ n s) := ⟨(.inl v.1.1, v.1.2), v.2⟩
def emb (p : ℕ) [Fact p.Prime] (n : ℕ) : O (JetTheory.Kb p) (fun _ : ι => n) →ₐ[JetTheory.Kb p] O (JetTheory.Kb p) (templateDepth ι κ φ n s) :=
  rename (mainTowerVarEmbedding (κ := κ) (φ := φ) (s := s) n)
end vals

end AbcNumberFields.BlockC
