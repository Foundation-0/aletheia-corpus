module

public import AbcConjecture.Foundations.Places.Reduction.Defs
import AbcConjecture.Foundations.Places.Residue
import AbcConjecture.Foundations.Places.ReductionModPrime.Transport
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthBasic

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard

namespace Bars
variable {M : FiniteLengthSystem.{0} ℚ} {T : Closed} (b : Bars M T) {K : Type} [Field K] (r : T.Residue K)
  {ι κ : Type} [Fintype ι] [Fintype κ]

private def red : M.Sub ι →o r.M.Sub ι := r.ρ.comp b.bar

private theorem mem (S : M.Sub ι) : b.bar S ∈ T.C ι := (b.pure S).1.1
private theorem le_o (S : M.Sub ι) : b.bar S ≤ T.o.pow ι := (b.pure S).1.2.1

private theorem length_reduction (S : M.Sub ι) : FiniteLengthSystem.lg (b.red r S) = FiniteLengthSystem.lg S :=
  (r.length_residue _ (b.mem S) (b.le_o S)).trans (b.pure S).2

private theorem red_oplus (S : M.Sub ι) (S' : M.Sub κ) :
    b.red r (S.oplus S' : M.Sub (ι ⊕ κ)) = (b.red r S).oplus (b.red r S') :=
  (congrArg r.ρ (b.oplus S S')).trans (r.ρ_oplus _ (b.mem S) (b.le_o S) _ (b.mem S') (b.le_o S'))

private theorem red_map (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (b.red r S).map (intCastMatrix₂ K t) ≤ b.red r (S.map (intCastMatrix₂ ℚ t)) ∧
    r.M.rel (b.red r (S.map (intCastMatrix₂ ℚ t))) ((b.red r S).map (intCastMatrix₂ K t)) ≤
      T.rel (b.bar (S.map (intCastMatrix₂ ℚ t))) ((b.bar S).map t) := by
  have e : (b.red r S).map (intCastMatrix₂ K t) = r.ρ ((b.bar S).map t) := (r.ρ_map t _ (b.mem S) (b.le_o S)).symm
  rw [e]
  refine ⟨r.ρ.mono (b.map t S), ?_⟩
  exact (r.rel_ρ (b.mem _) (b.le_o _) (T.map_mem'' t _ (b.mem S)) ((b.map t S).trans (b.le_o _))).trans_le
    (T.rel_anti_right _ le_sup_left)

private theorem length_reduction_inf {S S' : M.Sub ι} (h : b.bar (S ⊔ S') = b.bar S ⊔ b.bar S') :
    FiniteLengthSystem.lg (b.red r S ⊓ b.red r S') = FiniteLengthSystem.lg (S ⊓ S') := by
  have sup : b.red r (S ⊔ S') = b.red r S ⊔ b.red r S' :=
    (congrArg r.ρ h).trans (r.ρ_sup _ (b.mem S) (b.le_o S) _ (b.mem S') (b.le_o S'))
  have mod := FiniteLengthSystem.length_modular₂ (b.red r S) (b.red r S')
  rw [← sup, b.length_reduction, b.length_reduction, b.length_reduction] at mod
  linarith [FiniteLengthSystem.length_modular₂ S S']

private theorem length_span_reduction (v : Matrix ι κ ℤ) (U : κ → M.Sub Unit) :
    FiniteLengthSystem.lg (M := r.M) (⨆ i, PP.Sub.col (fun j => intCastMatrix₂ K v j i) (b.red r (U i))) =
      T.rk (PP.Sub.span v fun i => b.bar (U i)) := by
  have mem := Closed.span_mem_C v fun i => b.mem (U i)
  have le : (PP.Sub.span v fun i => b.bar (U i)) ≤ T.o.pow ι := Finset.sup_le fun i _ =>
    (b.map (Matrix.of fun j _ => v j i) (U i)).trans (b.le_o _)
  rw [← r.length_residue _ mem le, r.ρ_span v fun i => ⟨b.mem _, b.le_o _⟩, FiniteLengthSystem.span_eq_iSup]
  rfl
end Bars

namespace Full.Local
variable {Z : Full} {P : ℕ} [hP : Fact P.Prime] (D : Z.Local P) (r : D.R.T.Residue (ZMod P))

private theorem carrier {a : FiniteLengthSystem.Act (GG Name) r.M}
    (ha : ∀ g S, (a.hom g).app Unit (D.bars.red r S) = D.bars.red r ((Z.partitionPartyModelAtZero.act.hom g).app Unit S)) :
    Z.partitionPartyModelAtZero.Carrier r.M (D.bars.red r) a where
  lg := D.bars.length_reduction r
  top := (congrArg r.ρ (D.bars.bar_top Z.rep.mass)).trans r.ρ_o
  act := ha
  pair _ _ hx hx' β β' := D.bars.length_reduction_inf r (D.bar_sup_step hP.out hx hx' β β')
  power c _ _ _ _ v x β hx := by
    obtain ⟨w, rfl⟩ : ∃ w, intCastMatrix₂ (ZMod P) w = v :=
      ⟨fun j i => (ZMod.intCast_surjective (v j i)).choose,
        Matrix.ext fun j i => (ZMod.intCast_surjective (v j i)).choose_spec⟩
    refine (D.bars.length_span_reduction r w _).trans (Eq.trans ?_ (D.bars.length_span_reduction r w _).symm)
    have pow := fun i => D.bar_step _ (β i) (c.plus_pow (hx i)).1
    have sum := fun i => D.bar_step _ (β i) (c.plus_pow (hx i)).2
    exact (congrArg (fun V => D.R.T.rk (PP.Sub.span w V)) (funext pow)).trans
      ((D.rk_span_pow hP.out c w x β hx).trans (congrArg (fun V => D.R.T.rk (PP.Sub.span w V)) (funext sum)).symm)

theorem exists_reduction_zmod : Nonempty (Reduction Z.partitionPartyModelAtZero D.bars (ZMod P)) := by
  obtain ⟨r⟩ := D.R.T.exists_residue_zmod P (D.atPrime hP.out)
  obtain ⟨a, lg_a, ρ_a⟩ := r.exists_act ZMod.intCast_surjective D.act
  have act : ∀ g ι [Fintype ι] (S : Z.M.Sub ι),
      (a.hom g).app ι (D.bars.red r S) = D.bars.red r ((Z.partitionPartyModelAtZero.act.hom g).app ι S) := fun g ι _ S =>
    (ρ_a g ι _ (D.bars.mem S) (D.bars.le_o S)).trans (congrArg r.ρ (D.act_bar hP.out g S))
  exact ⟨{ res := (D.carrier r (a := ⟨a, lg_a⟩) fun g => act g Unit).model
           red := D.bars.red r
           reduction_length := D.bars.length_reduction r
           red_F _ _ _ := rfl
           red_act g ι _ S := (act g ι S).symm
           red_oplus := D.bars.red_oplus r
           red_map := D.bars.red_map r }⟩
end Full.Local

end AbcFoundations
