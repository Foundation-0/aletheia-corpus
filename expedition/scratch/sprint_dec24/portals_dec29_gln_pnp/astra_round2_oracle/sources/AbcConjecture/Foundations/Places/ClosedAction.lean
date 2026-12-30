module

public import AbcConjecture.Foundations.Places.ClosedSubobjects
import AbcConjecture.Foundations.Places.ClosedAction.ChangeOfAtoms
import AbcConjecture.Foundations.Places.ModelTags.SpansAndVolumes

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

namespace Closed

structure Act (T : Closed) (Γ : Type) [Group Γ] where
  app : Γ → ∀ {ι : Type} [Fintype ι], T.Sub ι → T.Sub ι
  mem : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, app g S ∈ T.C ι
  one : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, app 1 S = S
  mul : ∀ g h {ι} [Fintype ι], ∀ S ∈ T.C ι, app (g * h) S = app g (app h S)
  rel : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, T.rel (app g S) (app g S') = T.rel S S'
  o : ∀ g ι [Fintype ι], app g (T.o.pow ι) = T.o.pow ι
  sup : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, app g (S ⊔ S') = app g S ⊔ app g S'
  map : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, app g (S.map t) = (app g S).map t
  inf_comap : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S ⊓ B.comap t) = app g S ⊓ (app g B).comap t
  oplus : ∀ g {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S.oplus B) = (app g S).oplus (app g B)
  pw : ∀ g t {ι} [Fintype ι], ∀ S ∈ T.C ι, app g (T.pw t S) = T.pw t (app g S)

namespace Act
variable {T : Closed} {Γ : Type} [Group Γ] (a : T.Act Γ) {ι κ : Type} [Fintype ι] [Fintype κ]
  {S S' : T.Sub ι}
theorem inv_app (g : Γ) (hS : S ∈ T.C ι) : a.app g⁻¹ (a.app g S) = S := by
  rw [← a.mul _ _ S hS, inv_mul_cancel, a.one S hS]
theorem app_inv (g : Γ) (hS : S ∈ T.C ι) : a.app g (a.app g⁻¹ S) = S := by
  rw [← a.mul _ _ S hS, mul_inv_cancel, a.one S hS]
theorem le_iff (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g S ≤ a.app g S' ↔ S ≤ S' :=
  ⟨fun h => T.strict (a.rel g S hS S' hS' ▸ T.rel_of_le h),
    fun h => T.strict ((a.rel g S hS S' hS').trans (T.rel_of_le h))⟩
theorem inf (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g (S ⊓ S') = a.app g S ⊓ a.app g S' := by
  classical
  simpa only [PP.Sub.comap_one] using a.inf_comap g 1 S hS S' hS'
theorem bot (g : Γ) : a.app g (⊥ : T.Sub ι) = ⊥ := by
  simpa only [PP.Sub.map_zero_matrix] using a.map g (0 : Matrix ι ι ℤ) ⊥ (T.bot_mem' ι)
theorem rel_o_left (g : Γ) (hS : S ∈ T.C ι) : T.rel (T.o.pow ι) (a.app g S) = T.rel (T.o.pow ι) S := by
  rw [← a.rel g _ o_mem_C S hS, a.o]
theorem rel_o_right (g : Γ) (hS : S ∈ T.C ι) : T.rel (a.app g S) (T.o.pow ι) = T.rel S (T.o.pow ι) := by
  rw [← a.rel g S hS _ o_mem_C, a.o]
theorem mem_L (g : Γ) (hS : S ∈ T.L ι) : a.app g S ∈ T.L ι := by
  have hC := T.L_le ι hS
  rw [mem_L_iff (a.mem g S hC), a.rel_o_left g hC]
  exact (T.fin S hS).2
theorem vol (g : Γ) (hS : S ∈ T.L ι) : T.toNormSys.vol (a.app g S) = T.toNormSys.vol S := by
  rw [NormSys.vol, NormSys.vol, a.rel_o_left g (T.L_le ι hS), a.rel_o_right g (T.L_le ι hS)]
theorem app_uniformizerPow_integers (g : Γ) (t : ℝ) : a.app g (T.pw t (T.o.pow ι)) = T.pw t (T.o.pow ι) := by rw [a.pw g t _ o_mem_C, a.o]
theorem pure (g : Γ) (h : T.Pure S) : T.Pure (a.app g S) ∧ T.rk (a.app g S) = T.rk S := by
  refine ⟨⟨a.mem g S h.1, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [← a.o g ι]
    exact (a.le_iff g h.1 o_mem_C).2 h.2.1
  · rw [← a.app_uniformizerPow_integers g t, ← a.inf g h.1 (T.power_mem_aux t _ o_mem_C), h.2.2 t ht, a.pw g t S h.1]
  · rw [rk, rk, ← a.rel g S h.1 _ (T.power_mem_aux 1 _ o_mem_C), a.app_uniformizerPow_integers]
private theorem sat_le_app (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.sat (a.app g S) ≤ a.app g (T.sat S) :=
  let ⟨p, le, _⟩ := pure_sat hS ho
  sat_le (a.mem g S hS) (a.pure g p).1 ((a.le_iff g hS p.1).2 le)
theorem sat (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g (T.sat S) = T.sat (a.app g S) := by
  have ho' : a.app g S ≤ T.o.pow ι := a.o g ι ▸ (a.le_iff g hS o_mem_C).2 ho
  have mem := (pure_sat (a.mem g S hS) ho').1.1
  have back := a.sat_le_app g⁻¹ (a.mem g S hS) ho'
  rw [a.inv_app g hS, ← a.le_iff g (pure_sat hS ho).1.1 (a.mem _ _ mem), a.app_inv g mem] at back
  exact le_antisymm back (a.sat_le_app g hS ho)
theorem isCInf (g : Γ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.IsCInf s S) :
    T.IsCInf (a.app g '' s) (a.app g S) := by
  refine ⟨a.mem g S h.1, Set.forall_mem_image.2 fun A hA => (a.le_iff g h.1 (hs A hA)).2 (h.2.1 A hA),
    fun B hB low => ?_⟩
  have hB' := a.mem g⁻¹ B hB
  rw [← a.app_inv g hB, a.le_iff g hB' h.1]
  refine h.2.2 _ hB' fun A hA => (a.le_iff g hB' (hs A hA)).1 ?_
  rw [a.app_inv g hB]
  exact low _ ⟨A, hA, rfl⟩

def actFiniteVolume (g : Γ) (A : T.L Unit) : T.L Unit := ⟨a.app g A.1, a.mem_L g A.2⟩
theorem actFiniteVolume_inf (g : Γ) (A B : T.L Unit) : a.actFiniteVolume g (A ⊓ B) = a.actFiniteVolume g A ⊓ a.actFiniteVolume g B :=
  Subtype.ext (a.inf g (T.L_le _ A.2) (T.L_le _ B.2))
theorem val_actFiniteVolume (g : Γ) (A : T.L Unit) : val (a.actFiniteVolume g A) = val A := a.vol g A.2
theorem actFiniteVolume_shift (g : Γ) (s : ℝ) (A : T.L Unit) : a.actFiniteVolume g (ShiftLat.shift s A) = ShiftLat.shift s (a.actFiniteVolume g A) := by
  have e : ∀ B : T.L Unit, (ShiftLat.shift s B).1 = T.pw (-s) B.1 := fun B => by rw [T.power_eq_shift, neg_neg]; rfl
  exact Subtype.ext ((congrArg (a.app g) (e A)).trans ((a.pw g _ _ (T.L_le _ A.2)).trans (e (a.actFiniteVolume g A)).symm))
theorem actFiniteVolume_base (g : Γ) : a.actFiniteVolume g ShiftLat.base = ShiftLat.base := Subtype.ext (a.o g Unit)
theorem actFiniteVolume_le_shift (g : Γ) (n : T.X) (s : ℝ) (hs : 0 ≤ s) :
    a.actFiniteVolume g n.pt ≤ ShiftLat.shift s (a.actFiniteVolume g n.pt) :=
  (Chain.mapFun _ (a.actFiniteVolume_inf g) (a.val_actFiniteVolume g) (a.actFiniteVolume_shift g) (a.actFiniteVolume_base g) n).chain s hs
theorem integrableOn_rel_actFiniteVolume_shift_base (g : Γ) (n : T.X) : IntegrableOn
    (fun r => ValLat.rel (a.actFiniteVolume g n.pt) (ShiftLat.shift r ShiftLat.base)) (Set.Ioi 0) :=
  (Chain.mapFun _ (a.actFiniteVolume_inf g) (a.val_actFiniteVolume g) (a.actFiniteVolume_shift g) (a.actFiniteVolume_base g) n).fin₁
theorem integrableOn_rel_base_shift_actFiniteVolume (g : Γ) (n : T.X) : IntegrableOn
    (fun r => ValLat.rel ShiftLat.base (ShiftLat.shift r (a.actFiniteVolume g n.pt))) (Set.Ioi 0) :=
  (Chain.mapFun _ (a.actFiniteVolume_inf g) (a.val_actFiniteVolume g) (a.actFiniteVolume_shift g) (a.actFiniteVolume_base g) n).fin₂
def mvX (g : Γ) (n : T.X) : T.X := ⟨a.actFiniteVolume g n.pt, a.actFiniteVolume_le_shift g n, a.integrableOn_rel_actFiniteVolume_shift_base g n, a.integrableOn_rel_base_shift_actFiniteVolume g n⟩
theorem mvX_one (n : T.X) : a.mvX 1 n = n := Chain.ext (Subtype.ext (a.one _ (T.L_le _ n.pt.2)))
theorem mvX_mul (g h : Γ) (n : T.X) : a.mvX (g * h) n = a.mvX g (a.mvX h n) :=
  Chain.ext (Subtype.ext (a.mul g h _ (T.L_le _ n.pt.2)))
theorem isometry_mvX (g : Γ) : Isometry (a.mvX g) :=
  Chain.isometry_mapFun _ (a.actFiniteVolume_inf g) (a.val_actFiniteVolume g) (a.actFiniteVolume_shift g) (a.actFiniteVolume_base g)
theorem mvX_o (g : Γ) : a.mvX g Chain.o = Chain.o := Chain.ext (a.actFiniteVolume_base g)
def mulAction : MulAction Γ T.X where
  smul := a.mvX
  one_smul := a.mvX_one
  mul_smul := a.mvX_mul
theorem exists_isom : ∃ mv : Γ →* (T.X ≃ᵢ T.X), ∀ g n, mv g n = a.mvX g n := by
  let e : Γ → (T.X ≃ᵢ T.X) := fun g =>
    { toFun := a.mvX g
      invFun := a.mvX g⁻¹
      left_inv := fun n => by rw [← mvX_mul, inv_mul_cancel, mvX_one]
      right_inv := fun n => by rw [← mvX_mul, mul_inv_cancel, mvX_one]
      isometry_toFun := a.isometry_mvX g }
  exact ⟨MonoidHom.mk' e fun g h => IsometryEquiv.ext (a.mvX_mul g h), fun _ _ => rfl⟩
end Act

theorem exists_act (T : Closed) {A : Type} (U : A → T.Sub Unit) (gen : T.toNormSys.Gen U)
    {Γ : Type} [Group Γ] (ψ : Γ → A → A) (one : ∀ α, U (ψ 1 α) = U α)
    (mul : ∀ g h α, U (ψ (g * h) α) = U (ψ g (ψ h α)))
    (vol : ∀ g {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (α : κ → A), Onto v →
      T.toNormSys.vol (PP.Sub.span v fun i => U (ψ g (α i))) = T.toNormSys.vol (PP.Sub.span v fun i => U (α i)))
    (base : ∃ α, U α = T.o ∧ ∀ g, U (ψ g α) = T.o)
    (shift : ∀ t α, ∃ α', U α' = T.pw t (U α) ∧ ∀ g, U (ψ g α') = T.pw t (U (ψ g α))) :
    ∃ a : T.Act Γ, ∀ g α, a.app g (U α) = U (ψ g α) := by
  have c : ∀ g, AtomChange.Change U (U ∘ ψ g) := fun g =>
    { gen := gen
      mem := fun α => gen.1 _
      isom := fun ι _ e e' => by
        simpa only [ENNReal.coe_one, one_mul] using (FormalExpr.vol_congr T.toNormSys T.toNormSys U (U ∘ ψ g) gen.1
          (fun α => gen.1 _) 1 (fun v α hv => by rw [NNReal.coe_one, one_mul]; exact vol g v α hv) e e').2
      base := base.imp fun _ h => ⟨h.1, h.2 g⟩
      shift := fun t α => (shift t α).imp fun _ h => ⟨h.1, h.2 g⟩ }
  have within_compl_one_corr_of_disjoint : ∀ {ι : Type} [Fintype ι] {S : T.Sub ι}, S ∈ T.C ι → AtomChange.ClosedWindowCorrespondence U (U ∘ ψ 1) S S := fun hS => by
    rw [show U ∘ ψ 1 = U from funext one]
    exact .refl gen hS
  have corr_mul : ∀ g h {ι : Type} [Fintype ι] {S S' S'' : T.Sub ι}, AtomChange.ClosedWindowCorrespondence U (U ∘ ψ h) S S' →
      AtomChange.ClosedWindowCorrespondence U (U ∘ ψ g) S' S'' → AtomChange.ClosedWindowCorrespondence U (U ∘ ψ (g * h)) S S'' := fun g h _ _ _ _ _ h₁ h₂ => by
    rw [show U ∘ ψ (g * h) = (U ∘ ψ g) ∘ ψ h from funext (mul g h)]
    exact (c g).correspondence_comp h₁ h₂
  have onto : ∀ g {ι : Type} [Fintype ι], ∀ S' ∈ T.C ι, ∃ S, AtomChange.ClosedWindowCorrespondence U (U ∘ ψ g) S S' := fun g _ _ S' hS' => by
    have h₁ := (c g⁻¹).correspondence_app hS'
    have h₂ := (c g).correspondence_app h₁.right
    have h := corr_mul g g⁻¹ h₁ h₂
    rw [mul_inv_cancel] at h
    exact ⟨_, (c 1).unique h (within_compl_one_corr_of_disjoint hS') ▸ h₂⟩
  exact ⟨{
    app := fun g => (c g).app
    mem := fun g _ _ _ hS => ((c g).correspondence_app hS).right
    one := fun _ hS => (c 1).app_eq (within_compl_one_corr_of_disjoint hS)
    mul := fun g h _ _ _ hS =>
      (c _).app_eq (corr_mul g h ((c h).correspondence_app hS) ((c g).correspondence_app ((c h).correspondence_app hS).right))
    rel := fun g _ _ _ hS _ hS' => (c g).rel_eq ((c g).correspondence_app hS) ((c g).correspondence_app hS')
    o := fun g _ _ => (c g).app_eq (c g).closedWindowCorrespondence_integers
    sup := fun g _ _ _ hS _ hS' => (c g).app_eq (((c g).correspondence_app hS).sup ((c g).correspondence_app hS'))
    map := fun g _ _ _ _ t _ hS => (c g).app_eq ((c g).closedWindowCorrespondence_map t ((c g).correspondence_app hS))
    inf_comap := fun g _ _ _ _ t _ hS _ hB =>
      (c g).app_eq ((c g).correspondence_inf_comap (onto g) t ((c g).correspondence_app hS) ((c g).correspondence_app hB))
    oplus := fun g _ _ _ _ _ hS _ hB => (c g).app_eq (((c g).correspondence_app hS).oplus ((c g).correspondence_app hB))
    pw := fun g t _ _ _ hS => (c g).app_eq ((c g).correspondence_piPow t ((c g).correspondence_app hS)) },
    fun g α => (c g).app_eq ((c g).correspondence_atom α)⟩
end Closed

end AbcFoundations
