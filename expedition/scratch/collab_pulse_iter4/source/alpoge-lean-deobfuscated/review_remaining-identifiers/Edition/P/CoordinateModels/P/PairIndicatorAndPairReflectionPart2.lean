/- Reading edition
Defines the indicator of a coordinate pair and a reflection swapping two basis directions,
computing its action on basis vectors, level sets, finitely generated twisted blocks and
modular images.
-/

module

public import P.CoordinateModels.F.FinitaryTransvectionsAndLevelSetsPart2

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.TwistedBlockOrbits
open AuxiliaryTheory.PrimeCoordinates
variable {p m a b : ℕ}

def selectedPoint (a b : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single b 1
theorem selectedPoint_apply (h : a ≠ b) (l : ℕ) : selectedPoint a b l = if l ∈ ({a, b} : Finset ℕ) then 1 else 0 := by
  simp only [selectedPoint, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finset.mem_insert,
    Finset.mem_singleton]
  split_ifs <;> omega
theorem levelSet_selectedPoint_one (h : a ≠ b) : levelSet p m (selectedPoint a b) 1 = .span _ {basisVector a, basisVector b} := by
  rw [levelSet, Finsupp.supported_eq_span_single, show {l | selectedPoint a b l = 1} = {a, b} from
    Set.ext fun l => by simp [selectedPoint_apply h, or_iff_not_imp_left], Set.image_pair]

theorem toFamily_neg (v : LevelVector p m) : toFamily2 (-v) = toFamily2 v := by
  rw [toFamily2, ← Set.neg_singleton, Submodule.span_neg]
theorem slopeBlock_fg (i : ℕ) (s : ZMod (p ^ (m + 1))) : (twistedBlock i a b s).FG := by
  exact (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
theorem fg_span_pair (v w : LevelVector p m) : (Submodule.span _ {v, w} : Condition p m).FG := by
  exact Submodule.fg_span (Set.toFinite _)
theorem twistedBlock_le_span_pair (i : ℕ) (s : ZMod (p ^ (m + 1))) : twistedBlock i a b s ≤ .span _ {basisVector a, basisVector b} := by
  have ha : basisVector a ∈ (.span _ {basisVector a, basisVector b} : Condition p m) := Submodule.subset_span (by simp)
  have hb : basisVector b ∈ (.span _ {basisVector a, basisVector b} : Condition p m) := Submodule.subset_span (by simp)
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (nsmul_mem (add_mem ha (Submodule.smul_mem _ _ hb)) _))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (nsmul_mem hb _))
theorem skewLattice_eq_twistedBlock {g : LinearGroup p m} (h₀ : PrimeCoordinates.survives g 0 = basisVector a) (h₁ : PrimeCoordinates.survives g 1 = basisVector b)
    (s : ZMod (p ^ (m + 1))) :
    skewLattice g s = twistedBlock 0 a b s := by
  simp [skewLattice, twistedBlock, h₀, h₁, Submodule.span_insert]

theorem hyp_sup_span_pair_eq_top [Fact p.Prime] : hyp 1 a ⊔ .span _ {basisVector a, basisVector b} = (⊤ : Condition p m) := by
  refine top_unique ((isCompl_span_hyp (1 : LinearGroup p m) a).symm.sup_eq_top.ge.trans (sup_le_sup_left ?_ _))
  exact Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
theorem hyp_inf_span_pair [Fact p.Prime] (h : a ≠ b) :
    hyp 1 a ⊓ .span _ {basisVector a, basisVector b} = (toFamily2 (basisVector b) : Condition p m) := by
  rw [Set.pair_comm, Submodule.span_insert, inf_comm, sup_inf_assoc_of_le _
      ((Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp_one_iff.2 (Finsupp.single_eq_of_ne h))),
    show Submodule.span _ {basisVector a} ⊓ hyp 1 a = ⊥ from (isCompl_span_hyp (1 : LinearGroup p m) a).inf_eq_bot,
    sup_bot_eq]

private theorem modularAction_sup (g : LinearGroup p m) (N N' : Condition p m) : modularAction g (N ⊔ N') = modularAction g N ⊔ modularAction g N' :=
  Submodule.map_sup _ _ _

theorem scaleCoordinate_twistedBlock (h : a ≠ b) (u : (ZMod (p ^ (m + 1)))ˣ) (i : ℕ) (s : ZMod (p ^ (m + 1))) :
    modularAction (scaleCoordinate b u) (twistedBlock i a b s) = twistedBlock i a b (s * u.1) := by
  rw [twistedBlock, twistedBlock, modularAction_sup, modularAction_span_singleton, modularAction_span_singleton, map_nsmul, map_nsmul, map_add, map_smul, scaleCoordinate_basis_of_ne u h,
    scaleCoordinate_basis_self, smul_smul, smul_comm (p ^ (i + 1)) u.1]
  exact congrArg (_ ⊔ ·) (Submodule.span_singleton_smul_eq u.isUnit _)

def pairReflection (p m a b : ℕ) : LinearGroup p m := transvectionElem a (basisVector b) * scaleCoordinate b (-1)
theorem pairReflection_basis_left (h : a ≠ b) : (pairReflection p m a b).1 (basisVector a) = basisVector a + basisVector b := by
  rw [pairReflection, LinearGroup.mul_apply2, scaleCoordinate_basis_of_ne _ h, shear_basis_self, Finsupp.erase_single_ne h]
theorem pairReflection_basis_right (h : a ≠ b) : (pairReflection p m a b).1 (basisVector b) = -basisVector b := by
  rw [pairReflection, LinearGroup.mul_apply2, scaleCoordinate_basis_self, Units.val_neg, Units.val_one, neg_one_smul, map_neg,
    shear_basis_of_ne _ h.symm]
theorem pairReflection_twistedBlock_one (h : a ≠ b) : modularAction (pairReflection p m a b) (twistedBlock 0 a b 1) = twistedBlock 0 a b 0 := by
  rw [twistedBlock, twistedBlock, modularAction_sup, modularAction_span_singleton, modularAction_span_singleton, map_nsmul, map_nsmul, map_add, map_smul, pairReflection_basis_left h, pairReflection_basis_right h,
  one_smul, add_neg_cancel_right, zero_smul, add_zero, smul_neg, toFamily_neg]
theorem pairReflection_mapsLevels (h : a ≠ b) : mapsLevels (pairReflection p m a b) (selectedPoint a b) (selectedPoint a b) := by
  refine (shear_preserves_grading ?_).mul (scaleCoordinate_preserves_grading _ b _)
  rw [Finsupp.erase_single_ne h, show selectedPoint a b a = 1 by simp [selectedPoint_apply h], levelSet_selectedPoint_one h]
  exact Submodule.subset_span (by simp)

end AuxiliaryTheory.CoordinateModels.TwistedBlockOrbits
