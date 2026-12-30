import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthBasic
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.StatementNamedBounds

noncomputable section
namespace AbcNumberFields.E.MachineQ
open AbcFoundations
open AbcFoundations.WittJets (LatticeWord Scale)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

def WordSlopeLawsWith (F : ℕ → ℕ) : Prop := ∀ (T : AbcNumberFields.Template) (s : Scale) (m : ℕ), T.IsWellFormedTemplate → (∀ l, T.τ l ≤ 1) → T.k ≤ m →
  s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N → ∀ J : ℝ, F m ≤ J → WordSlopeLawsAtScale T s m (F m) J
def PreQOf : Prop := ∀ F : ℕ → ℕ, WordSlopeLawsWith F → AbcNumberFields.E.PreQ F

def WordSizeUpBound : Prop := ∀ (T : AbcNumberFields.Template) (s : Scale) (m : ℕ), Hyp T s m → ∀ (b : Bool) (x : LatticeWord (AbcNumberFields.Letter T.ι T.V)),
  wordSize₂ (up T s b x) ≤ 7 * m ^ 2 * wordSize₂ x
def RuleSize : Prop := ∀ (T : AbcNumberFields.Template), T.IsWellFormedTemplate → ∀ r ∈ T.rules,
  wordSize₂ (r.K T.o) = 1 + (r.pl.map fun f => wordSize₂ f.P + 1).sum ∧
  ∀ f ∈ r.pl, f.P.All (fun a => a.IsBoundedAdmissibleLetter T.k ∧ a.IsCutOrAtPointIn T.small) ∧
    (AbcNumberFields.Letter.t T.o {f.ϖ} (f.g + r.θ) : AbcNumberFields.Letter T.ι T.V).IsBoundedAdmissibleLetter T.k

def ScaleWordsAdmissible : Prop := ∀ (T : AbcNumberFields.Template) (s : Scale) (m : ℕ), Hyp T s m →
  (G.Scale.M T.dep s : LatticeWord (At T)).All (fun a => At.IsOccurringAtom T m a ∧ At.Fixed T a) ∧
  (G.Scale.O T.dep s : LatticeWord (At T)).All (fun a => At.IsOccurringAtom T m a ∧ At.Fixed T a)
def SmallWordsAdmissible : Prop := ∀ (T : AbcNumberFields.Template) (s : Scale) (m : ℕ), Hyp T s m → ∀ x : LatticeWord (AbcNumberFields.Letter T.ι T.V),
  x.All (fun a => a.IsBoundedAdmissibleLetter T.k ∧ a.IsCutOrAtPointIn T.small) → (up T s false x).All (fun a => At.IsOccurringAtom T m a ∧ At.For T none a)
def MovingWordsAdmissible : Prop := ∀ (T : AbcNumberFields.Template) (s : Scale) (m : ℕ), Hyp T s m → ∀ (z : T.V) (U : Finset T.ι) (θ : ℝ),
  (AbcNumberFields.Letter.t z U θ : AbcNumberFields.Letter T.ι T.V).IsBoundedAdmissibleLetter T.k →
  (up T s true (.atom (.t z U θ))).All (fun a => At.IsOccurringAtom T m a ∧ At.For T (some z) a)
def LiftedWordsLeM : Prop := ∀ (T : AbcNumberFields.Template) (s : Scale) {𝔏 : Type} [Lattice 𝔏] (val : At T → 𝔏) (b : Bool)
  (x : LatticeWord (AbcNumberFields.Letter T.ι T.V)), (up T s b x).eval val ≤ (G.Scale.M T.dep s : LatticeWord (At T)).eval val
def LeZetaNonnegPart : Prop := ∀ (T : AbcNumberFields.Template) (s : Scale) {𝔏 : Type} [Lattice 𝔏] (val : At T → 𝔏) (β : G.Blk T.dep),
  (G.Scale.M T.dep s : LatticeWord (At T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩

def KGe : Prop := ∀ (T : AbcNumberFields.Template) (s : Scale) {𝔏 : Type} [Lattice 𝔏] (val : At T → 𝔏) (r : AbcNumberFields.Rule T.ι T.V),
  (up T s false (.atom (.c r.ω r.γ))).eval val ≤ (up T s false (r.K T.o)).eval val ∧
  ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓ (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))).eval val ≤
    (up T s false (r.K T.o)).eval val

def TightWord : Prop := ∀ (T : AbcNumberFields.Template) (s : Scale) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : WordSlopeLaws T s m dp w ε) (v : Option T.V) (x : LatticeWord (At T)), x.All (fun a => At.IsOccurringAtom T m a ∧ At.For T v a) → wordSize₂ x ≤ w →
  -((3 * (wordSize₂ x : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val)
def IotaWordBound : Prop := ∀ (T : AbcNumberFields.Template) (s : Scale) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : WordSlopeLaws T s m dp w ε), 0 ≤ ε → ∀ (v : Option T.V) (x x' : LatticeWord (At T)),
  x.All (fun a => At.IsOccurringAtom T m a ∧ At.For T v a) → x'.All (fun a => At.IsOccurringAtom T m a ∧ At.For T v a) → wordSize₂ x + wordSize₂ x' ≤ w →
  L.io (x.eval L.val) (x'.eval L.val) ≤ 3 * w * ε
def IotaWordBoundReduction : Prop := TightWord → IotaWordBound

def PlaceCongruenceBound : Prop := ∀ (T : AbcNumberFields.Template) (s : Scale) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : WordSlopeLaws T s m dp w ε), Hyp T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.ix r f (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) (L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ 7 * w * ε
def ConTOf : Prop := IotaWordBound → ScaleWordsAdmissible → MovingWordsAdmissible → SmallWordsAdmissible → WordSizeUpBound → RuleSize → RuleWordBounds → PlaceCongruenceBound
def PlaceL : Prop := ∀ (T : AbcNumberFields.Template) (s : Scale) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : WordSlopeLaws T s m dp w ε), Hyp T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.ix r f (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    dp r.z f.ϖ * (f.g * s.N) * (ValLat.rel (L.ev T true r.S) (L.ev T false f.P) +
      ValLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) + 10 * w * ε
def PlaceLOf : Prop := IotaWordBound → PlaceCongruenceBound → SmallWordsAdmissible → MovingWordsAdmissible → WordSizeUpBound → RuleSize → RuleWordBounds → KGe → PlaceL
def LatticeRuleInequality : Prop := ∀ (T : AbcNumberFields.Template) (s : Scale) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : WordSlopeLaws T s m dp w ε), Hyp T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules,
  ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * ValLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (ValLat.rel (L.ev T true r.S) (L.ev T false f.P) +
      ValLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum + 14 * (m : ℝ) * (w : ℝ) * ε / s.N
def RuleLOf : Prop := PlaceL → TightWord → SmallWordsAdmissible → MovingWordsAdmissible → WordSizeUpBound → LiftedWordsLeM → LeZetaNonnegPart → RuleSize → RuleWordBounds → KGe → LatticeRuleInequality

def EvP : Prop := ∀ (T : AbcNumberFields.Template) (s : Scale) (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p)
  (ζ : Heights.Comb W T.n) (σ : ℝ) (E : G.BlockVariableName T.dep → JetTheory.NameSampleSpace → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ),
  (∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) → ∀ (b : Bool) (x : LatticeWord (AbcNumberFields.Letter T.ι T.V)),
  G.evP s ζ E σ y' x =
    ((up T s b x).map (G.Atom.map fun v : PointWithRole T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))).eval (G.atP ζ E σ)
def ZeroRep : Prop := ∀ (T : AbcNumberFields.Template) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)
  (p : ℕ) (y' : T.V → T.ι → ℤ), T.IsWellFormedTemplate → AbcNumberFields.E.ValQ T Q J q y e →
  (∀ v, AbcNumberFields.E.Reps q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) → ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0
def WordsAdmissible : Prop := ∀ (T : AbcNumberFields.Template) (s : Scale) (m : ℕ), Hyp T s m →
  (∀ x ∈ words T s, x.All (At.IsOccurringAtom T m) ∧ wordSize₂ x ≤ 35 * m ^ 3) ∧ ((words T s).map wordSize₂).sum ≤ 35 * m ^ 3 ∧
  ∀ r ∈ T.rules, up T s true r.S ∈ words T s ∧ (up T s true r.S ⊓ up T s false (r.K T.o)) ∈ words T s ∧
    ∀ f ∈ r.pl, (up T s true r.S ⊓ up T s false f.P) ∈ words T s ∧
      (up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ words T s
def WordsAdmissibleReduction : Prop := WordSizeUpBound → SmallWordsAdmissible → MovingWordsAdmissible → RuleSize → RuleWordBounds → WordsAdmissible

def RelClose : Prop := ∀ {L₁ L₂ : Type} [Lattice L₁] [ValLat L₁] [Lattice L₂] [ValLat L₂] (a b : L₁) (a' b' : L₂)
  (α β : ℝ), |ValLat.val a - ValLat.val a'| ≤ α → |ValLat.val (a ⊓ b) - ValLat.val (a' ⊓ b')| ≤ β →
  |ValLat.rel a b - ValLat.rel a' b'| ≤ α + β
def ReadRel : Prop := ∀ (T : AbcNumberFields.Template) (s : Scale) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : WordSlopeLaws T s m dp w ε), Hyp T s m → 0 ≤ ε → 35 * m ^ 3 ≤ w →
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (ζ : Heights.Comb W T.n) (σ : ℝ)
    (E : G.BlockVariableName T.dep → JetTheory.NameSampleSpace → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ),
  (∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) →
  L.RedAt T (words T s) ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))) → ∀ r ∈ T.rules,
  |ValLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) -
      ValLat.rel (G.evP s ζ E σ y' r.S) (G.evP s ζ E σ y' (r.K T.o))| ≤ 2 * (w * ε) ∧
  ∀ f ∈ r.pl, |ValLat.rel (L.ev T true r.S) (L.ev T false f.P) -
      ValLat.rel (G.evP s ζ E σ y' r.S) (G.evP s ζ E σ y' f.P)| ≤ 2 * (w * ε) ∧
    |ValLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) -
      ValLat.rel (G.evP s ζ E σ y' r.S) (G.evP s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ)))| ≤ 2 * (w * ε)
def ReadRelOf : Prop := EvP → WordsAdmissible → RelClose → ReadRel
def TransferAdd : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R R' e δ : ℝ),
  0 ≤ δ → (∀ f ∈ pl, 0 ≤ c f) → |R - R'| ≤ δ → (∀ f ∈ pl, |a f - a' f| ≤ δ ∧ |b f - b' f| ≤ δ) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * R' ≤ (pl.map fun f => c f * (a' f + b' f)).sum + (e + (|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * δ)
def LengthTransferErrorBound : Prop := ∀ (k m : ℕ) (C γ sN : ℝ), 1 ≤ k → k ≤ m → 1 ≤ (m : ℝ) * sN → 0 ≤ C → C ≤ k * k → 0 ≤ γ → γ ≤ k →
  14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / sN +
    (|C - γ| + 2 * C) * (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) ≤ 1 / (m : ℝ)

end AbcNumberFields.E.MachineQ
