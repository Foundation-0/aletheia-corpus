import AbcConjecture.NumberFields.Effective.Scale.AuxiliaryLatticeStatement
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthDefs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)
open AbcFoundations.WittJets (LatticeWord)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

def ShapedMove : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (S : Lev d n) {dep : ι → ℕ}
  (F : BlockVariableName dep → IVar) (z : ι → ℤ) (g : GG) (y : A.M.F) (e p p' m : ℝ), (∀ α, Loc (F α)) → Off (mvF g F) (G.fr dep z F) p' →
  Spread.Shaped S F y e (p + p') m → Spread.Shaped S F (g⁻¹ • y) e p m
def FrameFacts : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (N q : ℕ) [NeZero N] (Mx : ι → ℕ) (z : ι → ℤ)
  (E : BlockVariableName dep → NameSampleSpace → ZMod N), IsUnit (q : ZMod N) →
  (Unif (fun ω α => E α ω) → Unif fun ω α => auxiliaryPrimeFrame q Mx z E α ω) ∧
  ∀ y : ι → ZMod N, (∀ l, (q : ZMod N) ^ Mx l * y l = z l) → G.fr dep y (auxiliaryPrimeFrame q Mx 0 E) = auxiliaryPrimeFrame q Mx z E
def FixFacts : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), (∀ z s t b, a.IsFixedByFamilyStabilizer₂ (a.stp z s t b)) ∧
  ∀ {α : Type} (U : α → UniformFamilySubobject₂ A n (BlockVariableName dep)) (x : LatticeWord α), (∀ i, a.IsFixedByFamilyStabilizer₂ (U i)) → a.IsFixedByFamilyStabilizer₂ fun P E => x.eval fun i => U i P E
def HeightLower : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ (N : ℕ) (s t : Blk dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.IsEffectiveStandardRep a.F ((N : ℝ≥0) • G.wt dep s t) y (N * K.er 50) 10 (K.Q ^ 10) →
  N * (K.hgt a.zF (G.wt dep s t) - 3 * K.er 9 * K.lam * K.J) ≤ d.D y
def TightLevel : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ (w : BlockVariableName dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ), K.IsEffectiveStandardRep a.F w x (K.er 60) 100 1 →
  nrm x.ctr ≤ K.Q * K.lam → TwistedHeight₂ d a.q a.Λ x ≤ 2 * K.er 9 * K.lam * K.J →
  ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.er 4 ∧ -(K.er 4 * K.J) ≤ Phi d a.q a.Λ (x.step l)
def ValsExist : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Std → Shape K dep τ → Nonempty a.Vals

def TrackStep : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ (N c : ℕ) (z : ι → ℤ) (s t : Blk dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b h : ℝ), 0 < N →
  AdmissibleWeights s t → K.IsEffectiveStandardRep (G.fr dep z a.F) ((N : ℝ≥0) • G.wt dep s t) y (N * K.er 52) 90 c → |(l : ℝ) / N - b| ≤ h →
  a.WordReducesWithinAuxPrime (y.step l) (a.stp z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam) (c + 2)
def TrackOps : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ (T T' : A.M.Sub Unit) (U U' : UniformFamilySubobject₂ A n (BlockVariableName dep)) (ϱ ϱ' : ℝ) (c c' : ℕ), a.WordReducesWithinAuxPrime T U ϱ c →
  (ϱ ≤ ϱ' → c ≤ c' → a.WordReducesWithinAuxPrime T U ϱ' c') ∧ (a.WordReducesWithinAuxPrime T' U' ϱ' c' → c + c' ≤ K.Q ^ 9 →
    a.WordReducesWithinAuxPrime (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + ϱ' + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
    a.WordReducesWithinAuxPrime (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + ϱ' + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1))
def TrackWords : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → (∀ {α : Type} (f : α → A.M.Sub Unit) (U : α → UniformFamilySubobject₂ A n (BlockVariableName dep)) (ϱ : ℝ) (c : ℕ) (x : LatticeWord α),
    x.All (fun i => a.WordReducesWithinAuxPrime (f i) (U i) ϱ c) → wordSize₂ x * (c + 1) ≤ K.Q ^ 9 →
    a.WordReducesWithinAuxPrime (x.eval f) (fun P E => x.eval fun i => U i P E) (wordSize₂ x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (wordSize₂ x * (c + 1))) ∧
  ∀ (T T' : A.M.Sub Unit) (U : UniformFamilySubobject₂ A n (BlockVariableName dep)) (ϱ ϱ' : ℝ) (c c' : ℕ), a.WordReducesWithinAuxPrime T U ϱ c → a.WordReducesWithinAuxPrime T' U ϱ' c' → c + c' ≤ K.Q ^ 9 →
    ValLat.d1 T T' ≤ 2 * (ϱ + ϱ' + 1 / (K.Q : ℝ) ^ 60)
def TrackVal : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ V : a.Vals, (∀ (g : GG) z s t (l : ℤ), AdmissibleWeights s t → Off (mvF g a.F) (G.fr dep z a.F) K.π →
    a.WordReducesWithinAuxPrime (mvS A g ((V.x s t).step l)) (a.stp z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    (s ≤ t → a.WordReducesWithinAuxPrime (mvS A g ((V.x s t).step l)) (a.stp 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3)) ∧
  ∀ x, a.IsAdmissibleAtomAuxPrime x → a.WordReducesWithinAuxPrime (V.val x) (V.fine x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    a.WordReducesWithinAuxPrime (V.val x) (a.stp x.y x.s x.t (x.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3
def WordShaped : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ V : a.Vals, ∀ x : LatticeWord (G.Atom dep (ι → ℤ)), x.All a.IsAdmissibleAtomAuxPrime → wordSize₂ x ≤ K.Q →
  A.Word (x.eval V.val) ∧ -d.deg (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    Spread.Shaped K.S a.F ((N : ℝ≥0) • Fil.ind (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
def UpperBoundAtSlabPoint : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ V : a.Vals, ∀ (ω : ι → ℝ≥0) (p : A.X a.q) (x : LatticeWord (G.Atom dep (ι → ℤ))), (∀ l, ω l ≤ 1) →
  (A.pl a.q).vol p = 0 → OnAuxiliaryCutRay K a.q a.Λ a.F ω p → x.All a.IsAdmissibleAtomAuxPrime → wordSize₂ x ≤ K.Q →
  Phi d a.q p (x.eval V.val) ≤ K.J * ip (Fil.ind (x.eval V.val)).ctr (V.x 0 fun β => ω (G.Blk.l β)).ctr + K.er 3 * K.J
def Corner : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ V : a.Vals, ∀ t : Blk dep → ℝ≥0, (∀ β, t β ≤ 1) → ∃ x' : A.M.F, dist (V.x 0 t) x' ≤ K.er 10 ∧
  ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0

section
variable {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : Anchor K dep τ} (V : a.Vals)
def TopAt : Prop := ∀ z (x : LatticeWord (G.Atom dep (ι → ℤ))), a.Adm z → x.All a.IsAdmissibleAtomAuxPrime → wordSize₂ x ≤ K.Q → a.Ψ z (x.eval V.val) ≤ K.er 2 * K.J
def TightAt : Prop := ∀ z (x : G.Atom dep (ι → ℤ)), a.Adm z → a.IsAdmissibleAtomAuxPrime x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ SmallN K a.q a.Mx x.y) → -(K.er 2 * K.J) ≤ a.Ψ z (V.val x)
def ConAt : Prop := ∀ (z : ι → ℤ) (l : ι) (u : ℕ) (g b : ℝ) (s : Blk dep → ℝ≥0), a.Adm z → dep l = 1 → 0 < z l → (u : ℤ) ∣ z l →
  0 ≤ g → g ≤ K.Q → (∀ β, s β = if G.Blk.l β = l then 1 else 0) →
  Steps.lenAt A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.er 2 * K.J
def EffectiveLiouvilleIndexBound : Prop := ∀ (z : ι → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : LatticeWord (G.Atom dep (ι → ℤ))), a.Adm z → a.HasNearlyFixedCutPoint ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.All a.IsAdmissibleAtomAuxPrime → x'.All a.IsAdmissibleAtomAuxPrime → wordSize₂ x + wordSize₂ x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) →
  (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.Blk.l β), γ⟩ ≤ x'.eval V.val →
  iotaOff A a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * ValLat.rel (x.eval V.val) (x'.eval V.val) -
    a.Ψ z (x.eval V.val) - a.Ψ 0 (x'.eval V.val) + K.er 2 * K.J
def RedAt : Prop := ∀ (𝒲 : List (LatticeWord (G.Atom dep (ι → ℤ)))) (M : ℤ), (∀ x ∈ 𝒲, x.All a.IsAdmissibleAtomAuxPrime) → (𝒲.map wordSize₂).sum ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) → ∃ P ∈ K.S.W, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
    ∃ E : BlockVariableName dep → NameSampleSpace → ZMod ((P : ℕ) ^ n), Unif (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |ValLat.val (x.eval V.val) -
      ValLat.val (x.eval fun i => a.stp i.y i.s i.t (i.β * K.sig) P E)| ≤ wordSize₂ x * (6 / (K.Q : ℝ) ^ 4)
end

def WordTop : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ V : a.Vals, TopAt V
def AtomTight : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ V : a.Vals, TightAt V
def Congruence : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Std → Shape K dep τ → ∀ V : a.Vals, ConAt V
def Liouville : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ V : a.Vals, EffectiveLiouvilleIndexBound V
def Reduction : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ V : a.Vals, RedAt V

def numer {ι V : Type} (q : ℕ) (Mx : ι → ℕ) (y : V → ι → ℤ) (e : V → ι → ℕ) (v : V) : ι → ℤ :=
  fun l => y v l * (q : ℤ) ^ (Mx l - e v l)
def TemplateShape : Prop := ∀ {A : Arith} {d : Degree A} (T : Template) (K : Ctx d T.n) (s : WittJets.Scale) (m : ℕ),
  MachineQ.Hyp T s m → K.Q = 100 * m ^ 3 → Shape K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧
    ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q
def Numerators : Prop := ∀ {A : Arith} {d : Degree A} (T : Template) {K : Ctx d T.n} (a : Anchor K T.dep T.τ) (Q' : ℕ)
  (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.Nums → K.Q ^ 12 ≤ Q' → ValQ T Q' K.J a.q y e →
  (∀ v l, e v l ≤ a.Mx l) ∧ (∀ v, a.Adm (numer a.q a.Mx y e v)) ∧ numer a.q a.Mx y e T.o = 0 ∧
    ∀ v ∈ T.small, SmallN K a.q a.Mx (numer a.q a.Mx y e v)
def NormalisedTemplateSlopeLaws : Prop := ∀ {A : Arith} {d : Degree A} (T : Template) {K : Ctx d T.n} (a : Anchor K T.dep T.τ) (V : a.Vals)
  (s : WittJets.Scale) (m Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.Nums → MachineQ.Hyp T s m → K.Q = 100 * m ^ 3 →
  K.Q ^ 12 ≤ Q' → ValQ T Q' K.J a.q y e → (∀ r ∈ T.rules, a.HasNearlyFixedCutPoint r.ω) → TopAt V → TightAt V → ConAt V → EffectiveLiouvilleIndexBound V →
  ∃ L : MachineQ.WordSlopeLaws T s m (fun v l => lp (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
    ∀ x : LatticeWord (MachineQ.At T), ValLat.val (x.eval L.val) =
      ValLat.val ((x.map (G.Atom.map fun v : MachineQ.PointWithRole T => numer a.q a.Mx y e v.1)).eval V.val)
def SlopeLawsAtOneStdScale : Prop := ∀ {A : Arith} {d : Degree A} (T : Template) (K : Ctx d T.n) (s : WittJets.Scale) (m Q' : ℕ), K.Std →
  MachineQ.Hyp T s m → K.Q = 100 * m ^ 3 → K.Q ^ 12 ≤ Q' → MachineQ.WordSlopeLawsAtScale T s m Q' K.J

end AbcNumberFields.E.Scale
