import AbcConjecture.NumberFields.Effective.Exact.StatementStages
import AbcConjecture.NumberFields.AllDegrees.Calculus
import AbcConjecture.NumberFields.AllDegrees.Lattice

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations HCone NumberField Module UniformInequality

abbrev Pair (F : Type) [Field F] : Type := Σ P : Nat.Primes, 𝓞 F →+* Witt P

def Pair.res {F : Type} [Field F] (π : Pair F) : 𝓞 F →+* Kbar π.1 := WittVector.constantCoeff.comp π.2

def PairCount : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (P : Nat.Primes) (s : Finset (𝓞 F →+* Witt P)), s.card ≤ finrank ℚ F) ∧
  (∀ P : Nat.Primes, ∃ s : Finset (𝓞 F →+* Witt P), finrank ℚ F ≤ s.card + 2 * padicValInt P (discr F)) ∧
  ∀ (P : Nat.Primes) (a : 𝓞 F) (s : Finset (𝓞 F →+* Witt P)), a ≠ 0 → (∀ τ ∈ s, ¬ IsUnit (τ a)) →
    s.card ≤ padicValInt P (Algebra.norm ℤ a)

def FrobeniusLaw (A : Arith) : Prop :=
  ∀ (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (Kbar P)) (S : A.M.Sub ι),
    FiniteLengthSystem.lg (M := (A.res P).M) ((A.red P S).map (t.map fun x => x ^ (P : ℕ))) =
      FiniteLengthSystem.lg (M := (A.res P).M) ((A.red P S).map t)

def ExistsFrobeniusArith : Prop := Nonempty Arith → ∃ A : Arith, FrobeniusLaw A

abbrev toField {F : Type} [Field F] {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix κ ι F := t.map (algebraMap (𝓞 F) F)

structure ArithOver (A : Arith) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] extends LeveledPartitionPartyModel 𝔽 where
  pl : Nat.Primes → Place (M.Sub Unit)
  B_univ : ∀ ℓ, (pl ℓ).B = Set.univ
  ell : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 →
    PP.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.pw (padicValInt ℓ q) S
  bar : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.toPP.Sub ι
  bar_unit : ∀ ℓ S, bar ℓ S = (pl ℓ).bar S
  bar_pure : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι), (pl ℓ).T.Pure (bar ℓ S) ∧ (pl ℓ).T.rk (bar ℓ S) = FiniteLengthSystem.lg S
  bar_oplus : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    bar ℓ (S.oplus S' : M.Sub (ι ⊕ κ)) = (bar ℓ S).oplus (bar ℓ S')
  bar_comap : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    bar ℓ (S ⊓ S'.comap (intCastMatrix₂ 𝔽 t)) = bar ℓ S ⊓ (bar ℓ S').comap t
  actT : ∀ ℓ, (pl ℓ).T.Act (GG Name)
  actT_bar : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι), (actT ℓ).app g (bar ℓ S) = bar ℓ ((act.hom g).app ι S)
  op : ∀ ℓ {ι κ : Type} [Fintype ι] [Fintype κ], Matrix κ ι (𝓞 𝔽) → (pl ℓ).T.toPP.Sub ι → (pl ℓ).T.toPP.Sub κ
  op_int : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, op ℓ (intCastMatrix₂ (𝓞 𝔽) t) S = S.map t
  op_mul : ∀ ℓ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) S,
    op ℓ (t * s) S = op ℓ t (op ℓ s S)
  op_sup : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) S S', op ℓ t (S ⊔ S') = op ℓ t S ⊔ op ℓ t S'
  op_add : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι (𝓞 𝔽)) S, op ℓ (t + t') S ≤ op ℓ t S ⊔ op ℓ t' S
  bar_op : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : M.Sub ι),
    op ℓ t (bar ℓ S) ≤ bar ℓ (S.map (toField t))
  rel_scalar : ∀ (ℓ : Nat.Primes) (a : 𝓞 𝔽) (S : M.Sub Unit), a ≠ 0 →
    (pl ℓ).T.rel (bar ℓ S) (op ℓ (Matrix.of fun _ _ : Unit => a) (pl ℓ).T.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * FiniteLengthSystem.lg S)
  red : ∀ (π : Pair 𝔽) {ι : Type} [Fintype ι], M.Sub ι →o (A.res π.1).M.Sub ι
  reduction_length : ∀ π {ι} [Fintype ι] (S : M.Sub ι), FiniteLengthSystem.lg (M := (A.res π.1).M) (red π S) = FiniteLengthSystem.lg S
  red_act : ∀ π g ι [Fintype ι] (S : M.Sub ι), red π ((act.hom g).app ι S) = ((A.res π.1).act.hom g).app ι (red π S)
  red_oplus : ∀ π {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red π (S.oplus S' : M.Sub (ι ⊕ κ)) = (red π S).oplus (red π S')
  red_op : ∀ (π : Pair 𝔽) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : M.Sub ι),
    (red π S).map (t.map π.res) ≤ red π (S.map (toField t))
  red_map : ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* Witt P)) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (red ⟨P, τ⟩ (S.map (intCastMatrix₂ 𝔽 t))) ((red ⟨P, τ⟩ S).map (intCastMatrix₂ _ t)) ≤
      finrank ℚ 𝔽 * (pl P).T.rel (bar P (S.map (intCastMatrix₂ 𝔽 t))) ((bar P S).map t)
  ext : A.M.Sub Unit →o M.Sub Unit
  ext_length : ∀ U, FiniteLengthSystem.lg (ext U) = FiniteLengthSystem.lg U
  ext_top : ext ⊤ = ⊤
  ext_word : ∀ U, A.Word U → toLeveledPartitionPartyModel.Word (ext U)
  red_ext : ∀ π U, red π (ext U) = A.red π.1 U

namespace ArithOver
variable {A : Arith} {F : Type} [Field F] [NumberField F] (B : ArithOver A F) {ι κ : Type} [Fintype ι] [Fintype κ]
def tauAtE (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.bar ℓ (S.map (intCastMatrix₂ F t))) ((B.bar ℓ S).map t)
def extendedTorsion (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * B.tauAtE ℓ t S
def tau (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * (B.tauAtE ℓ t S).toReal
theorem red_top_unit (π : Pair F) : B.red π (⊤ : B.M.Sub Unit) = ⊤ :=
  RkLat.eq_top_of_val (L := (A.res π.1).M.Sub Unit) (((B.reduction_length π ⊤).trans B.mass).trans (A.res π.1).mass.symm).ge
def reduceFiltration₃ (π : Pair F) (y : B.M.F) : (A.res π.1).M.F :=
  Fil.mapVal (L' := (A.res π.1).M.Sub Unit) (B.red π) (B.reduction_length π) (B.red_top_unit π) y
def extendFiltration (y : A.M.F) : B.M.F := Fil.mapVal (L' := B.M.Sub Unit) B.ext B.ext_length B.ext_top y
def Fin' (y : B.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, B.toLeveledPartitionPartyModel.Word (y.step a)
abbrev X (ℓ : Nat.Primes) := (B.pl ℓ).T.toNormSys.X
instance (ℓ : Nat.Primes) : MulAction (GG Name) (B.X ℓ) := (B.actT ℓ).mulAction
instance (ℓ : Nat.Primes) : IsIsometricSMul (GG Name) (B.X ℓ) := ⟨(B.actT ℓ).isometry_mvX⟩
abbrev mvS (g : GG Name) (T : B.M.Sub Unit) : B.M.Sub Unit := (B.act.hom g).app Unit T
def supDef (ℓ : Nat.Primes) (S S' : B.M.Sub ι) : ℝ := ((B.pl ℓ).T.rel (B.bar ℓ (S ⊔ S')) (B.bar ℓ S ⊔ B.bar ℓ S')).toReal
def iota (S S' : B.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * B.supDef ℓ S S'
def iotaOff (q : Nat.Primes) (S S' : B.M.Sub Unit) : ℝ := B.iota S S' - Real.log q * B.supDef q S S'
def col (ℓ : Nat.Primes) (y z : B.M.F) : ℝ :=
  ∫ c, (⨅ s : Finset ℝ, (B.pl ℓ).T.rel (B.bar ℓ ((y ⊞₂ z).step c))
    (s.sup fun a => B.bar ℓ (y.step a ⊓ z.step (c - a)))).toReal
def bAt (ℓ : Nat.Primes) (S : B.M.Sub ι) (n : B.X ℓ) : ℝ := (B.pl ℓ).T.bSub (B.bar ℓ S) n.pt.1
def lenMod (ℓ : Nat.Primes) (a : 𝓞 F) (U U' : B.M.Sub Unit) : ℝ :=
  ((B.pl ℓ).T.rel (B.bar ℓ U) (B.bar ℓ U' ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o)).toReal
open Classical in
def lenOff (q : Nat.Primes) (a : 𝓞 F) (U U' : B.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ (Heights.Setup.supp (Algebra.norm ℤ a).natAbs).erase q, Real.log ℓ * B.lenMod ℓ a U U'
def crossDefect (q : Nat.Primes) (z x : B.M.F) : ℝ := (B.pl q).b z ((B.pl q).nu x) - ip x.ctr z.ctr
structure IntegerNodeData₂ (k : ℕ) extends HarderNarasimhan.Data B.M k where
  gz : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  cast : ∀ v, g v = intCastMatrix₂ F (gz v)
  one : ∀ v, (gz v).det = 1
  fin : ∀ v, B.Fin' (z v)
  H : ℕ
  bound : ∀ v, supNorm (gz v) ≤ H
def IntegerNodeData₂.IsRed {B : ArithOver A F} {k} (E : B.IntegerNodeData₂ k) (π : Pair F) (E' : HarderNarasimhan.Data (A.res π.1).M k) : Prop :=
  (∀ v, E'.g v = intCastMatrix₂ _ (E.gz v)) ∧ (∀ v, E'.z v = B.reduceFiltration₃ π (E.z v)) ∧ E'.R = E.R
end ArithOver

def depthOff {F : Type} [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F) : ℝ :=
  logNorm a - padicValInt q (Algebra.norm ℤ a) / finrank ℚ F * Real.log q

def fieldLoss (F : Type) [Field F] [NumberField F] : ℝ := 9 * (1 + Real.log (finrank ℚ F)) ^ 2 + logRootDisc F

structure DegreeOver {A : Arith} (d : Degree A) {F : Type} [Field F] [NumberField F] (B : ArithOver A F) where
  deg : ∀ {ι : Type} [Fintype ι], B.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι), B.Word S → B.extendedTorsion t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : B.M.Sub ι), B.Word S → deg S ≤ 0
  oplus : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : B.M.Sub ι) (S' : B.M.Sub κ), B.Word S → B.Word S' →
    deg (S.oplus S' : B.M.Sub (ι ⊕ κ)) = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : B.M.Sub ι), B.Word S →
    deg (S.map (bijectionMatrix F e) : B.M.Sub κ) = deg S
  act : ∀ g {ι} [Fintype ι] (S : B.M.Sub ι), B.Word S → deg ((B.act.hom g).app ι S) = deg S
  img : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : B.M.Sub ι), B.Word S → Function.Injective g.mulVec →
    deg S + B.tau g S - FiniteLengthSystem.lg S * Real.log (supNorm g) - sumLogRowSupport g ≤ deg (S.map (intCastMatrix₂ F g) : B.M.Sub κ)
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : B.M.Sub (ι ⊕ κ)), B.Word S →
    deg S + B.tau (fstProjMatrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤
      deg (S.comap (intCastMatrix₂ F (inrMatrix ι κ)) : B.M.Sub κ) + deg (S.map (intCastMatrix₂ F (fstProjMatrix ι κ)) : B.M.Sub ι)
  img_over : ∀ {ι} [Fintype ι] (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ), B.Word S → Function.Injective g.mulVec →
    (∀ k i, lh (g k i) ≤ c) →
    deg S - Fintype.card ι * (c + fieldLoss F + Real.log (1 + Fintype.card ι)) ≤ deg (S.map (toField g) : B.M.Sub ι)
  deg_ext : ∀ U, A.Word U → deg (B.ext U) = d.deg U

def ExistsOver : Prop := ∀ (A : Arith) (d : Degree A) (F : Type) [Field F] [NumberField F], FrobeniusLaw A →
  ∃ B : ArithOver A F, Nonempty (DegreeOver d B)

end AbcNumberFields.DegreeFree
