/- Reading edition
Defines group actions on a closed theory that preserve relations, origin, joins and
shifts, derives order and volume invariance, and induces an isometric action on the space
of imported chains.
-/

module
public import P.Analytic.S.SingleModuleReexportI
import P.Auxiliary.S.ShiftedCorrespondenceOfClosedSubobjects
import P.Auxiliary.B.BlockExpressionsAndClosedLattices

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace Closed2

structure GroupAction2 (T : Closed2) (Γ : Type) [Group Γ] where
  app : Γ → ∀ {ι : Type} [Fintype ι], T.Sub ι → T.Sub ι
  mem : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, app g S ∈ T.C ι
  one : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, app 1 S = S
  mul : ∀ g h {ι} [Fintype ι], ∀ S ∈ T.C ι, app (g * h) S = app g (app h S)
  rel : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, T.rel (app g S) (app g S') = T.rel S S'
  o : ∀ g ι [Fintype ι], app g (T.o.pow ι) = T.o.pow ι
  sup : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, app g (S ⊔ S') = app g S ⊔ app g S'
  map : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, app g (S.map t) = (app g S).map t
  inf_comap : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S ⊓ B.comap2 t) = app g S ⊓ (app g B).comap2 t
  blockSum : ∀ g {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S.blockSum B) = (app g S).blockSum (app g B)
  scale2 : ∀ g t {ι} [Fintype ι], ∀ S ∈ T.C ι, app g (T.scale2 t S) = T.scale2 t (app g S)

namespace GroupAction2
variable {T : Closed2} {Γ : Type} [Group Γ] (a : T.GroupAction2 Γ) {ι κ : Type} [Fintype ι] [Fintype κ]
  {S S' : T.Sub ι}
theorem inv_app_app (g : Γ) (hS : S ∈ T.C ι) : a.app g⁻¹ (a.app g S) = S := by
  rw [← a.mul g⁻¹ g S hS, inv_mul_cancel, a.one S hS]
theorem app_inv_app (g : Γ) (hS : S ∈ T.C ι) : a.app g (a.app g⁻¹ S) = S := by
  rw [← a.mul g g⁻¹ S hS, mul_inv_cancel, a.one S hS]
theorem app_le_app_iff (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g S ≤ a.app g S' ↔ S ≤ S' := by
  constructor <;> intro h <;> apply T.strict
  · rw [← a.rel g S hS S' hS']; exact T.rel_eq_zero_of_le h
  · rw [a.rel g S hS S' hS']; exact T.rel_eq_zero_of_le h
private theorem le_app_iff_inv_app_le (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    S ≤ a.app g S' ↔ a.app g⁻¹ S ≤ S' := by
  rw [← a.app_le_app_iff g (a.mem _ _ hS) hS', a.app_inv_app g hS]
theorem inf2 (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g (S ⊓ S') = a.app g S ⊓ a.app g S' := by
  have hI := (T.C ι).inf_mem hS hS'
  have hInfMem := (T.C ι).inf_mem (a.mem g S hS) (a.mem g S' hS')
  refine le_antisymm (le_inf ((a.app_le_app_iff g hI hS).2 inf_le_left) ((a.app_le_app_iff g hI hS').2 inf_le_right)) ?_
  rw [a.le_app_iff_inv_app_le g hInfMem hI]
  exact le_inf ((a.le_app_iff_inv_app_le g hInfMem hS).1 inf_le_left) ((a.le_app_iff_inv_app_le g hInfMem hS').1 inf_le_right)
theorem map_const_bot (g : Γ) : a.app g (⊥ : T.Sub ι) = ⊥ := by
  have h := T.bot_mem' ι
  exact le_bot_iff.1 (((a.app_le_app_iff g h (a.mem _ _ h)).2 bot_le).trans_eq (a.app_inv_app g h))
theorem rel_base_app (g : Γ) (hS : S ∈ T.C ι) : T.rel (T.o.pow ι) (a.app g S) = T.rel (T.o.pow ι) S := by
  rw [← a.rel g _ base_pow_mem_closed S hS, a.o]
theorem rel_app_base (g : Γ) (hS : S ∈ T.C ι) : T.rel (a.app g S) (T.o.pow ι) = T.rel S (T.o.pow ι) := by
  rw [← a.rel g S hS _ base_pow_mem_closed, a.o]
theorem app_mem (g : Γ) (hS : S ∈ T.L ι) : a.app g S ∈ T.L ι := by
  have hC := T.closure3 ι hS
  rw [mem_lattice_iff_rel_ne_top (a.mem g S hC), a.rel_base_app g hC]
  exact (mem_lattice_iff_rel_ne_top hC).1 hS
theorem volume3 (g : Γ) (hS : S ∈ T.L ι) : T.toMeasuredLattice.volume3 (a.app g S) = T.toMeasuredLattice.volume3 S := by
  rw [MeasuredLattice.volume3, MeasuredLattice.volume3, a.rel_base_app g (T.closure3 ι hS), a.rel_app_base g (T.closure3 ι hS)]
theorem app_tensorPow_base (g : Γ) (t : ℝ) : a.app g (T.scale2 t (T.o.pow ι)) = T.scale2 t (T.o.pow ι) := by
  rw [a.scale2 g t _ base_pow_mem_closed, a.o]
theorem stable_of_hypotheses (g : Γ) (h : T.isIntegralSaturated S) : T.isIntegralSaturated (a.app g S) ∧ T.growthRate (a.app g S) = T.growthRate S := by
  obtain ⟨hS, ho, hw⟩ := h
  have hp : ∀ t, T.scale2 t (T.o.pow ι) ∈ T.C ι := fun t => T.tensorPow_mem t _ base_pow_mem_closed
  refine ⟨⟨a.mem g S hS, ((a.app_le_app_iff g hS base_pow_mem_closed).2 ho).trans (a.o g ι).le, fun t ht => ?_⟩, ?_⟩
  · rw [← a.app_tensorPow_base g t, ← a.inf2 g hS (hp t), hw t ht, a.scale2 g t S hS]
  · rw [Closed2.growthRate, Closed2.growthRate, ← a.rel g S hS _ (hp 1), a.app_tensorPow_base]
private theorem saturation_app_le_app_saturation (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.hom_isSaturated (a.app g S) ≤ a.app g (T.hom_isSaturated S) := by
  obtain ⟨hp, hle, -⟩ := saturation_and_growth_limit hS ho
  exact saturation_le_of_le_saturated (a.mem g S hS) (a.stable_of_hypotheses g hp).1 ((a.app_le_app_iff g hS hp.1).2 hle)
theorem hom_isSaturated (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g (T.hom_isSaturated S) = T.hom_isSaturated (a.app g S) := by
  have hS' := a.mem g S hS
  have ho' : a.app g S ≤ T.o.pow ι := ((a.app_le_app_iff g hS base_pow_mem_closed).2 ho).trans (a.o g ι).le
  have hp := (saturation_and_growth_limit hS' ho').1.1
  have key := a.saturation_app_le_app_saturation g⁻¹ hS' ho'
  rw [a.inv_app_app g hS] at key
  refine le_antisymm ?_ (a.saturation_app_le_app_saturation g hS ho)
  rw [← a.app_inv_app g hp, a.app_le_app_iff g (saturation_and_growth_limit hS ho).1.1 (a.mem _ _ hp)]
  exact key
theorem preserves_family_relation (g : Γ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.isClosedGLB s S) :
    T.isClosedGLB (a.app g '' s) (a.app g S) := by
  obtain ⟨hS, low, hMinimal2⟩ := h
  refine ⟨a.mem g S hS, ?_, fun B hB hB' => ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact (a.app_le_app_iff g hS (hs A hA)).2 (low A hA)
  · rw [a.le_app_iff_inv_app_le g hB hS]
    exact hMinimal2 _ (a.mem _ _ hB) fun A hA => (a.le_app_iff_inv_app_le g hB (hs A hA)).1 (hB' _ ⟨A, hA, rfl⟩)

def actOnLattice (g : Γ) (A : T.L Unit) : T.L Unit := ⟨a.app g A.1, a.app_mem g A.2⟩
theorem actOnLattice_inf (g : Γ) (A B : T.L Unit) : a.actOnLattice g (A ⊓ B) = a.actOnLattice g A ⊓ a.actOnLattice g B :=
  Subtype.ext (a.inf2 g (T.closure3 _ A.2) (T.closure3 _ B.2))
theorem val_actOnLattice (g : Γ) (A : T.L Unit) : val (a.actOnLattice g A) = val A := a.volume3 g A.2
private theorem shift_val (s : ℝ) (A : T.L Unit) : (ShiftValuedLattice.shift s A).1 = T.scale2 (-s) A.1 := by
  show (T.shift s Unit A).1 = _
  rw [T.tensorPowEqShift, neg_neg]
theorem actOnLattice_shift (g : Γ) (s : ℝ) (A : T.L Unit) : a.actOnLattice g (ShiftValuedLattice.shift s A) = ShiftValuedLattice.shift s (a.actOnLattice g A) := by
  apply Subtype.ext
  show a.app g (ShiftValuedLattice.shift s A).1 = (ShiftValuedLattice.shift s (a.actOnLattice g A)).1
  rw [shift_val, shift_val]
  exact a.scale2 g _ _ (T.closure3 _ A.2)
theorem actOnLattice_base (g : Γ) : a.actOnLattice g ShiftValuedLattice.base = ShiftValuedLattice.base := Subtype.ext (a.o g Unit)
private theorem rel_actOnLattice (g : Γ) (A B : T.L Unit) : ValuedLattice.rel (a.actOnLattice g A) (a.actOnLattice g B) = ValuedLattice.rel A B := by
  rw [ValuedLattice.rel, ValuedLattice.rel, ← a.actOnLattice_inf, a.val_actOnLattice, a.val_actOnLattice]
theorem actOnLattice_le_shift (g : Γ) (n : T.X) (s : ℝ) (hs : 0 ≤ s) :
    a.actOnLattice g n.pt ≤ ShiftValuedLattice.shift s (a.actOnLattice g n.pt) := by
  rw [← a.actOnLattice_shift]
  exact (a.app_le_app_iff g (T.closure3 _ n.pt.2) (T.closure3 _ (ShiftValuedLattice.shift s n.pt).2)).2 (n.chain s hs)
theorem integrable_app_rel_shift_base (g : Γ) (n : T.X) : IntegrableOn
    (fun r => ValuedLattice.rel (a.actOnLattice g n.pt) (ShiftValuedLattice.shift r ShiftValuedLattice.base)) (Set.Ioi 0) := by
  refine n.integrableShift.congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only
  rw [← a.rel_actOnLattice g n.pt, a.actOnLattice_shift, a.actOnLattice_base]
theorem integrable_base_rel_shift_app (g : Γ) (n : T.X) : IntegrableOn
    (fun r => ValuedLattice.rel ShiftValuedLattice.base (ShiftValuedLattice.shift r (a.actOnLattice g n.pt))) (Set.Ioi 0) := by
  refine n.integrablePt.congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only
  rw [← a.rel_actOnLattice g ShiftValuedLattice.base, a.actOnLattice_base, a.actOnLattice_shift]
def actOnChains (g : Γ) (n : T.X) : T.X := ⟨a.actOnLattice g n.pt, a.actOnLattice_le_shift g n, a.integrable_app_rel_shift_base g n, a.integrable_base_rel_shift_app g n⟩
theorem actOnChains_one (n : T.X) : a.actOnChains 1 n = n := ImportedChain.ext (Subtype.ext (a.one _ (T.closure3 _ n.pt.2)))
theorem actOnChains_mul (g h : Γ) (n : T.X) : a.actOnChains (g * h) n = a.actOnChains g (a.actOnChains h n) := ImportedChain.ext (Subtype.ext (a.mul g h _ (T.closure3 _ n.pt.2)))
theorem isometry_actOnChains (g : Γ) : Isometry (a.actOnChains g) := Isometry.of_dist_eq fun n n' => by
  simp only [ImportedChain.dist_eq_sqrt_shiftOverlap, ImportedChain.shiftOverlap, actOnChains, ← a.actOnLattice_shift, a.rel_actOnLattice]
theorem actOnChains_origin (g : Γ) : a.actOnChains g ImportedChain.o = ImportedChain.o := ImportedChain.ext (a.actOnLattice_base g)
def toMulAction2 : MulAction Γ T.X where
  smul := a.actOnChains
  one_smul := a.actOnChains_one
  mul_smul := a.actOnChains_mul
theorem exists_isometry_action_hom : ∃ mv : Γ →* (T.X ≃ᵢ T.X), ∀ g n, mv g n = a.actOnChains g n :=
  ⟨{ toFun := fun g => ⟨⟨a.actOnChains g, a.actOnChains g⁻¹, fun n => by rw [← a.actOnChains_mul, inv_mul_cancel, a.actOnChains_one],
       fun n => by rw [← a.actOnChains_mul, mul_inv_cancel, a.actOnChains_one]⟩, a.isometry_actOnChains g⟩
     map_one' := IsometryEquiv.ext a.actOnChains_one
     map_mul' := fun g h => IsometryEquiv.ext (a.actOnChains_mul g h) }, fun _ _ => rfl⟩
end GroupAction2

theorem exists_lifted_group_action (T : Closed2) {A : Type} (U : A → T.Sub Unit) (gen : T.toMeasuredLattice.GeneralPosition2 U)
    {Γ : Type} [Group Γ] (ψ : Γ → A → A) (one : ∀ α, U (ψ 1 α) = U α)
    (mul : ∀ g h α, U (ψ (g * h) α) = U (ψ g (ψ h α)))
    (volume3 : ∀ g {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (α : κ → A), IsRightInvertible v →
      T.toMeasuredLattice.volume3 (SubmoduleModel.Sub.columnImageSpan v fun i => U (ψ g (α i))) = T.toMeasuredLattice.volume3 (SubmoduleModel.Sub.columnImageSpan v fun i => U (α i)))
    (base : ∃ α, U α = T.o ∧ ∀ g, U (ψ g α) = T.o)
    (shift : ∀ t α, ∃ α', U α' = T.scale2 t (U α) ∧ ∀ g, U (ψ g α') = T.scale2 t (U (ψ g α))) :
    ∃ a : T.GroupAction2 Γ, ∀ g α, a.app g (U α) = U (ψ g α) := by
  have c : ∀ g, ShiftCorrespondence.ShiftCompatibleCorrespondence U fun α => U (ψ g α) := fun g =>
    { gen
      mem := fun α => gen.1 _
      isom := fun ι _ e e' => by
        have h := (BlockExpr.volume_eval_scale T.toMeasuredLattice T.toMeasuredLattice U (fun α => U (ψ g α)) gen.1 (fun α => gen.1 _) 1
          (fun v α hAlpha => by simpa using volume3 g v α hAlpha) e e').2
        simpa using h
      base := let ⟨α, h, h'⟩ := base; ⟨α, h, h' g⟩
      shift := fun t α => let ⟨α', h, h'⟩ := shift t α; ⟨α', h, h' g⟩ }
  have c1 : ShiftCorrespondence.ShiftCompatibleCorrespondence U U := by
    have h := c 1
    rwa [show (fun α => U (ψ 1 α)) = U from funext one] at h
  have comp : ∀ g h, ((fun α => U (ψ g α)) ∘ ψ h) = fun α => U (ψ (g * h) α) :=
    fun g h => funext fun α => (mul g h α).symm
  have hExistsLift : ∀ g {ι : Type} [Fintype ι], ∀ Y ∈ T.C ι, ∃ X, ShiftCorrespondence.Corresponds2 U (fun α => U (ψ g α)) X Y := by
    intro g ι _ Y hY
    have h₁ := (c g⁻¹).corresponding_image hY
    have h₂ := (c g).corresponding_image h₁.right
    have h₃ := (c g).comp_reindex (f := ψ g⁻¹) h₁ h₂
    rw [comp, mul_inv_cancel, show (fun α => U (ψ 1 α)) = U from funext one] at h₃
    exact ⟨_, c1.unique2 h₃ (ShiftCorrespondence.Corresponds2.refl2 gen hY) ▸ h₂⟩
  refine ⟨{ app := fun g {ι} [Fintype ι] S => (c g).map_mem2 S
            mem := fun g {ι} [Fintype ι] S hS => ((c g).corresponding_image hS).right
            one := fun {ι} [Fintype ι] S hS => (c 1).image_eq2 (by
              rw [show (fun α => U (ψ 1 α)) = U from funext one]; exact ShiftCorrespondence.Corresponds2.refl2 gen hS)
            mul := fun g h {ι} [Fintype ι] S hS => (c (g * h)).image_eq2 (by
              have h' := (c g).comp_reindex (f := ψ h) ((c h).corresponding_image hS) ((c g).corresponding_image ((c h).corresponding_image hS).right)
              rwa [comp] at h')
            rel := fun g {ι} [Fintype ι] S hS S' hS' => (c g).rel_eq_scaled_rel ((c g).corresponding_image hS) ((c g).corresponding_image hS')
            o := fun g ι [Fintype ι] => (c g).image_eq2 (c g).corresponding_base_pow
            sup := fun g {ι} [Fintype ι] S hS S' hS' => (c g).image_eq2 (((c g).corresponding_image hS).sup2 ((c g).corresponding_image hS'))
            map := fun g {ι κ} [Fintype ι] [Fintype κ] t S hS => (c g).image_eq2 ((c g).corresponding_map t ((c g).corresponding_image hS))
            inf_comap := fun g {ι κ} [Fintype ι] [Fintype κ] t S hS B hB =>
              (c g).image_eq2 ((c g).corresponding_inf_comap (hExistsLift g) t ((c g).corresponding_image hS) ((c g).corresponding_image hB))
            blockSum := fun g {ι κ} [Fintype ι] [Fintype κ] S hS B hB => (c g).image_eq2 (((c g).corresponding_image hS).blockSum ((c g).corresponding_image hB))
            scale2 := fun g t {ι} [Fintype ι] S hS => (c g).image_eq2 ((c g).corresponding_shift t ((c g).corresponding_image hS)) },
    fun g α => (c g).image_eq2 ((c g).generators_correspond α)⟩
end Closed2

end AuxiliaryTheory
