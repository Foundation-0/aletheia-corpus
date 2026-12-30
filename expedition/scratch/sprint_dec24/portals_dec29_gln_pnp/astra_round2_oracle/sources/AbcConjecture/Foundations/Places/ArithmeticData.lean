module

public import AbcConjecture.Foundations.Places.Places
public import AbcConjecture.Foundations.Places.Bars
public import AbcConjecture.Foundations.HarderNarasimhan.Defs
import AbcConjecture.Foundations.Places.Real.Place.ConvexClosure

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

abbrev Kbar (P : Nat.Primes) : Type := @AlgebraicClosure (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
instance (P : Nat.Primes) : Field (Kbar P) :=
  @AlgebraicClosure.instField (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
instance (P : Nat.Primes) : Infinite (Kbar P) := IsAlgClosed.instInfinite
instance (P : Nat.Primes) : CharP (Kbar P) P.1 :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  (inferInstance : CharP (AlgebraicClosure (ZMod P.1)) P.1)

structure Arith extends LeveledPartitionPartyModel ℚ where
  prod : ProductLaw LeveledPartitionParty.Plus F
  dense : ∀ ι [Fintype ι] (S : M.Sub ι), ∀ ε > 0, ∃ S', toLeveledPartitionPartyModel.Word S' ∧ ValLat.d1 S S' < ε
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
    bar ℓ (S ⊓ S'.comap (intCastMatrix₂ ℚ t)) = bar ℓ S ⊓ (bar ℓ S').comap t
  bar_map : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (bar ℓ S).map t ≤ bar ℓ (S.map (intCastMatrix₂ ℚ t))
  actT : ∀ ℓ, (pl ℓ).T.Act (GG Name)
  actT_bar : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι), (actT ℓ).app g (bar ℓ S) = bar ℓ ((act.hom g).app ι S)
  weighted_index_sum_le_cost : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ) (U : ρ → M.Sub Unit) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ), (∀ j, U j ∈ toLeveledPartitionPartyModel.steps) → S 0 = HarderNarasimhan.directSumSub U →
    (∀ i : Fin n, S (i + 1) = S i ⊔ PP.Sub.col (fun j => (v j i : ℚ)) ⊤) → S n = ⊤ →
    ∃ w, IsCouplingForMatrix (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => FiniteLengthSystem.lg (U j)) fun i : Fin n => FiniteLengthSystem.lg (S (i + 1)) - FiniteLengthSystem.lg (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (pl ℓ).T.rel (bar ℓ (S (i + 1)))
        (bar ℓ (S i) ⊔ PP.Sub.col (fun j => v j i) (pl ℓ).T.o) ≤
      ENNReal.ofReal (couplingLogRatioSumCost (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w)
  res : ∀ P : Nat.Primes, LeveledPartitionPartyModel (Kbar P)
  red : ∀ P {ι : Type} [Fintype ι], M.Sub ι →o (res P).M.Sub ι
  reduction_length : ∀ P {ι} [Fintype ι] (S : M.Sub ι), FiniteLengthSystem.lg (M := (res P).M) (red P S) = FiniteLengthSystem.lg S
  red_F : ∀ P (x : LeveledPartitionParty Name) a, x.Plus → red P ((F x).step a) = ((res P).F x).step a
  red_act : ∀ P g ι [Fintype ι] (S : M.Sub ι),
    red P ((act.hom g).app ι S) = ((res P).act.hom g).app ι (red P S)
  red_oplus : ∀ P {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red P (S.oplus S' : M.Sub (ι ⊕ κ)) = (red P S).oplus (red P S')
  red_map : ∀ P {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (red P S).map (intCastMatrix₂ _ t) ≤ red P (S.map (intCastMatrix₂ ℚ t)) ∧
    (res P).M.rel (red P (S.map (intCastMatrix₂ ℚ t))) ((red P S).map (intCastMatrix₂ _ t)) ≤
      (pl P).T.rel (bar P (S.map (intCastMatrix₂ ℚ t))) ((bar P S).map t)

namespace Arith
variable (A : Arith) {ι κ : Type} [Fintype ι] [Fintype κ]
def tauAt (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.bar ℓ (S.map (intCastMatrix₂ ℚ t))) ((A.bar ℓ S).map t)).toReal
def tau (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.tauAt ℓ t S
theorem red_top_unit (P : Nat.Primes) : A.red P (⊤ : A.M.Sub Unit) = ⊤ :=
  RkLat.eq_top_of_val (L := (A.res P).M.Sub Unit) (((A.reduction_length P ⊤).trans A.mass).trans (A.res P).mass.symm).ge
def reduceFiltration (P : Nat.Primes) (y : A.M.F) : (A.res P).M.F :=
  Fil.mapVal (L' := (A.res P).M.Sub Unit) (A.red P) (A.reduction_length P) (A.red_top_unit P) y
def Fin' (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.toLeveledPartitionPartyModel.Word (y.step a)
abbrev X (ℓ : Nat.Primes) := (A.pl ℓ).T.toNormSys.X
instance (ℓ : Nat.Primes) : MulAction (GG Name) (A.X ℓ) := (A.actT ℓ).mulAction
instance (ℓ : Nat.Primes) : IsIsometricSMul (GG Name) (A.X ℓ) := ⟨(A.actT ℓ).isometry_mvX⟩
theorem vol_smul (ℓ) (g : GG Name) (n : A.X ℓ) :
    (A.pl ℓ).vol (g • n) = (A.pl ℓ).vol n ∧ g • (Chain.o : A.X ℓ) = Chain.o :=
  ⟨(A.actT ℓ).vol g n.pt.2, (A.actT ℓ).mvX_o g⟩
theorem atPrime (ℓ : Nat.Primes) : (A.pl ℓ).T.AtPrime ℓ := A.ell ℓ
theorem fixed_eq_zero (y : A.M.F) (h : ∀ g : GG Name, A.toLeveledPartitionPartyModel.mv g y = y) : y.ctr = 0 :=
  A.toLeveledPartitionPartyModel.fixed_eq_zero A.prod (A.dense Unit) y h
def bars (ℓ : Nat.Primes) : Bars A.M (A.pl ℓ).T :=
  ⟨A.bar ℓ, A.bar_pure ℓ, A.bar_oplus ℓ, A.bar_comap ℓ, A.bar_map ℓ⟩
theorem reduceFiltration_F (P : Nat.Primes) {x : LeveledPartitionParty Name} (h : x.Plus) : A.reduceFiltration P (A.F x) = (A.res P).F x :=
  Fil.ext (funext fun a => A.red_F P x a h)
private theorem join_equivariant (ℓ) (g : GG Name) {y : A.M.F} (hy : (Set.range y.step).Finite) :
    (A.pl ℓ).joinMap (A.toLeveledPartitionPartyModel.mv g y) = (A.actT ℓ).mvX g ((A.pl ℓ).joinMap y) := by
  have hy' : (Set.range (A.toLeveledPartitionPartyModel.mv g y).step).Finite :=
    (hy.image ((A.act.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  have hC : ∀ S, (A.pl ℓ).bar S ∈ (A.pl ℓ).T.C Unit := fun S => ((A.pl ℓ).pure S).1
  refine Chain.ext (Subtype.ext ((A.actT ℓ).eq_app_of_isLUB g (fun β => (A.pl ℓ).T.power_mem_aux _ _ (hC _))
    ((A.pl ℓ).T.L_le _ ((A.pl ℓ).joinMap y).pt.2) ((A.pl ℓ).T.L_le _ ((A.pl ℓ).joinMap _).pt.2) ((A.pl ℓ).nuTilde_isLUB y hy) ?_))
  simp only [(A.actT ℓ).pw g _ _ (hC _)]
  simpa only [← A.bar_unit, A.actT_bar, LeveledPartitionPartyModel.mv_step] using (A.pl ℓ).nuTilde_isLUB _ hy'
theorem nu_smul (ℓ) (g : GG Name) (y z : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).nu (A.toLeveledPartitionPartyModel.mv g y) = g • (A.pl ℓ).nu y ∧
    (A.pl ℓ).b (A.toLeveledPartitionPartyModel.mv g z) (g • n) = (A.pl ℓ).b z n := by
  have key := (A.pl ℓ).equivariant _ ((A.actT ℓ).isometry_mvX g) (A.toLeveledPartitionPartyModel.mv g)
    (A.toLeveledPartitionPartyModel.isometry_mv g).continuous (A.toLeveledPartitionPartyModel.mv_smul g)
    (fun y => by rw [Fil.ctr, Fil.ctr, A.toLeveledPartitionPartyModel.mean_mv, A.toLeveledPartitionPartyModel.mv_addConst])
    fun _ hy => A.join_equivariant ℓ g hy
  exact ⟨(key y n).1, (key z n).2⟩
end Arith

end AbcFoundations
