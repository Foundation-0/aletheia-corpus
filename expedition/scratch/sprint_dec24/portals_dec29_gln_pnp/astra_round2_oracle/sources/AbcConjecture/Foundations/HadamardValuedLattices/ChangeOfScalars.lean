module

public import AbcConjecture.Foundations.HadamardValuedLattices.GeneratedSystems
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthBasic
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.InjectiveImageLength

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace FiniteLengthSystem
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
section Over
variable (M : FiniteLengthSystem.{u} R) [Module S M.W] [IsScalarTower R S M.W] [SMulCommClass S R M.W]
  (h : ∀ s : S, M.toPP.IsDef (DistribSMul.toLinearMap R M.W s))
private def scalarEnd (s : S) : M.toPP.defEnd := ⟨DistribSMul.toLinearMap R M.W s, h s⟩
omit [Algebra R S] [IsScalarTower R S M.W] in
private theorem actEnd_scalarEnd {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (x : ι → M.W) :
    PP.actEnd (t.map (scalarEnd M h)) x = act M.W t x := funext fun k => PP.actEnd_apply _ x k
private theorem restrict_map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (A : Submodule S (ι → M.W)) :
    (A.map (act M.W t)).restrictScalars R = (A.restrictScalars R).map (PP.actEnd (t.map (scalarEnd M h))) :=
  Submodule.ext fun y => by
    simp only [Submodule.restrictScalars_mem, Submodule.mem_map, actEnd_scalarEnd]
omit [SMulCommClass S R M.W] in
private theorem restrict_sup {ι : Type} (A B : Submodule S (ι → M.W)) :
    (A ⊔ B).restrictScalars R = A.restrictScalars R ⊔ B.restrictScalars R := Submodule.restrictScalars_sup R A B
private theorem restrict_comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (B : Submodule S (κ → M.W)) :
    (B.comap (act M.W t)).restrictScalars R = (B.restrictScalars R).comap (PP.actEnd (t.map (scalarEnd M h))) :=
  Submodule.ext fun y => by
    simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, actEnd_scalarEnd]
include h in
theorem isDefinableSystem_restrictScalars : IsPositivePrimitiveSystem S M.W fun ι => {A | A.restrictScalars R ∈ M.D ι} where
  bot_mem ι _ := M.bot_mem ι
  inf_mem hA hB := M.inf_mem hA hB
  sup_mem hA hB := by
    rw [Set.mem_ofPred_eq, Submodule.restrictScalars_sup]
    exact M.sup_mem hA hB
  map_mem t A hA := by
    rw [Set.mem_ofPred_eq, restrict_map M h]
    exact PP.map_actEnd_mem _ ⟨_, hA⟩
  comap_mem t B hB := by
    rw [Set.mem_ofPred_eq, restrict_comap M h]
    exact PP.comap_actEnd_mem _ ⟨_, hB⟩
def stableMemberSystem : PP.{u} S := PP.of M.W (fun ι => {A | A.restrictScalars R ∈ M.D ι}) (isDefinableSystem_restrictScalars M h)
def overRes {ι : Type} (A : (stableMemberSystem M h).Sub ι) : M.Sub ι := 
  ⟨Submodule.restrictScalars R (show Submodule S (ι → M.W) from A.1), A.2⟩
theorem isPreLen_over : IsPreLen (stableMemberSystem M h) fun A B => M.rel (overRes M h A) (overRes M h B) where
  rel_of_le hAB := M.rel_of_le hAB
  rel_inf A B := M.rel_inf (overRes M h A) (overRes M h B)
  rel_add hCB hBA := M.rel_add hCB hBA
  rel_map t A B := by
    have e : overRes M h (A.map t ⊔ B) = (overRes M h A).mapMat (t.map (scalarEnd M h)) ⊔ overRes M h B :=
      Subtype.ext ((restrict_sup (S := S) M _ _).trans (congrArg (· ⊔ (overRes M h B).1) (restrict_map M h t A.1)))
    have e' : overRes M h (B.comap t) = (overRes M h B).comapMat (t.map (scalarEnd M h)) :=
      Subtype.ext (restrict_comap M h t B.1)
    rw [e, e', M.toPreLen.rel_mapMat]
private def overLift {ι : Type} (B : M.Sub ι) (hB : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1) : (stableMemberSystem M h).Sub ι :=
  ⟨(⟨B.1.toAddSubmonoid, fun s {x} => hB s x⟩ : Submodule S (ι → M.W)), B.2⟩
private theorem mapEnd_le_of_tendsto {ι : Type} [Fintype ι] (f : M.toPP.defEnd) {A : ℕ → M.Sub ι} {B : M.Sub ι}
    (hA : ∀ n, (A n).mapEnd f ≤ A n) (hB : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) :
    B.mapEnd f ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun n => (M.rel_triangle _ (A n) B).trans ?_))
  rw [add_comm, ← M.toPreLen.rel_sup_left (B.mapEnd f), M.toPreLen.rel_mapEnd]
  exact add_le_add le_rfl (M.toPreLen.rel_anti_right B ((PP.Sub.gc_mapEnd f).le_u (hA n)))
theorem isFLen_over :
    IsFLen (PreLen.of (stableMemberSystem M h) (fun A B => M.rel (overRes M h A) (overRes M h B)) (isPreLen_over M h)) where
  strict e := M.strict e
  complete := PreLen.complete_of_lim fun ι _ A hA => by
    obtain ⟨B, hB⟩ := M.complete.exists_lim (fun n => overRes M h (A n)) hA
    refine ⟨overLift M h B fun s x hx => mapEnd_le_of_tendsto M (scalarEnd M h s) (fun n => ?_) hB ⟨x, hx, rfl⟩, hB⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (A n).1.smul_mem s hy
  fin := M.fin
def overRing : FiniteLengthSystem.{u} S := FiniteLengthSystem.of (PreLen.of (stableMemberSystem M h) (fun A B => M.rel (overRes M h A) (overRes M h B))
  (isPreLen_over M h)) (isFLen_over M h)
end Over

structure Rebase (M : FiniteLengthSystem.{u} R) (N : FiniteLengthSystem.{u} S) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o N.Sub ι
  length_app : ∀ ι [Fintype ι] A, lg (app ι A) = lg A
  app_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap R S))
  app_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.comap t) = (app κ B).comap (t.map (algebraMap R S))
section Fractions
variable (M : FiniteLengthSystem.{u} R) [Module S M.W] [IsScalarTower R S M.W] {s : S} {r q : R} (hq : IsUnit (algebraMap R S q))
  (e : s * algebraMap R S q = algebraMap R S r)
include hq e
omit [Module S M.W] [IsScalarTower R S M.W] in
private theorem eq_smul_iff {V : Type u} [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    {x y : V} : y = s • x ↔ q • y = r • x := by
  rw [← algebraMap_smul S q, ← algebraMap_smul S r, ← e, mul_comm, mul_smul, hq.smul_left_cancel]
private theorem isDef_smul : M.toPP.IsDef (DistribSMul.toLinearMap R M.W s) := by
  refine ⟨_, (PP.Sub.comap (Matrix.of fun _ : Unit => Sum.elim (fun _ : Unit => -r) fun _ : Unit => q)
    (⊥ : M.Sub Unit)).2, fun x => ?_⟩
  rw [PP.Sub.mem_comap, PP.Sub.mem_bot, DistribSMul.toLinearMap_apply, eq_smul_iff hq e]
  simp [funext_iff, act_apply, neg_add_eq_zero, @eq_comm _ (r • _)]
private theorem smul_mem_of_frac {ι : Type} [Fintype ι] (A : M.Sub ι) {x} (hx : x ∈ A.1) : s • x ∈ A.1 := by
  classical
  have ker : PP.Sub.comap (M := M.toPP) (q • (1 : Matrix ι ι R)) ⊥ = ⊥ := bot_unique fun y hy => by
    have := PP.Sub.mem_bot.1 (PP.Sub.mem_comap.1 hy)
    rw [act_smul, act_one, ← algebraMap_smul S q, ← smul_zero (algebraMap R S q), hq.smul_left_cancel] at this
    exact PP.Sub.mem_bot.2 this
  have onto : A.map (q • (1 : Matrix ι ι R)) = A :=
    eq_of_le_of_length_le₂ ((PP.Sub.map_smul_le q 1 A).trans (PP.Sub.map_one A).le) (length_map_of_ker ker A).ge
  obtain ⟨a, ha, ea⟩ := PP.Sub.mem_map.1 (onto.ge (A.1.smul_mem r hx))
  rw [act_smul, act_one, ← eq_smul_iff hq e] at ea
  exact ea ▸ ha
end Fractions
private theorem exists_rebase (M : FiniteLengthSystem.{u} R) [Module S M.W] [IsScalarTower R S M.W]
    (hf : ∀ s : S, ∃ r q : R, IsUnit (algebraMap R S q) ∧ s * algebraMap R S q = algebraMap R S r) :
    ∃ N : FiniteLengthSystem.{u} S, Nonempty (Rebase M N) := by
  choose r q hq e using hf
  have h : ∀ s : S, M.toPP.IsDef (DistribSMul.toLinearMap R M.W s) := fun s => isDef_smul M (hq s) (e s)
  have act_map : ∀ {ι κ : Type} [Fintype ι] (t : Matrix κ ι R) (x : ι → M.W),
      act M.W (t.map (algebraMap R S)) x = act M.W t x := fun t x => funext fun k => by simp [act_apply]
  refine ⟨overRing M h, ⟨⟨fun ι _ =>
    { toFun A := overLift M h A fun s _ => smul_mem_of_frac M (hq s) (e s) A
      invFun := overRes M h
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }, fun _ _ _ => rfl,
    fun t A => PP.Sub.ext fun y => ?_, fun t A => PP.Sub.ext fun x => ?_⟩⟩⟩
  · exact exists_congr fun x => and_congr_right' (by rw [← act_map t x]; rfl)
  · exact iff_of_eq (congrArg (· ∈ A.1) (act_map t x).symm)
private theorem exists_rebase_loc (M : FiniteLengthSystem.{u} R) (P : Submonoid R) [IsLocalization P S]
    (h : ∀ q ∈ P, PP.Sub.comap (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteLengthSystem.{u} S, Nonempty (Rebase M N) := by
  have act_of : ∀ (q : R) (x : Unit → M.W), act M.W (Matrix.of fun _ _ : Unit => q) x = fun _ => q • x () :=
    fun q x => funext fun _ => by simp [act_apply]
  have unit : ∀ q : P, IsUnit (algebraMap R (Module.End R M.W) q) := fun q => by
    refine (Module.End.isUnit_iff _).2 ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun w => ?_⟩
    · refine congrFun (PP.Sub.mem_bot.1 ((h q q.2).le (PP.Sub.mem_comap.2 (PP.Sub.mem_bot.2 ?_) :
        (fun _ : Unit => w) ∈ _))) ()
      rw [act_of]
      exact funext fun _ => hw
    · have onto := eq_of_le_of_length_le₂ le_top (length_map_of_ker (h q q.2) ⊤).ge
      obtain ⟨x, -, ex⟩ := PP.Sub.mem_map.1 (onto.ge (PP.Sub.mem_top fun _ => w))
      rw [act_of] at ex
      exact ⟨x (), congrFun ex ()⟩
  have : IsLocalizedModule P (LinearMap.id : M.W →ₗ[R] M.W) :=
    ⟨unit, fun y => ⟨(y, 1), one_smul _ y⟩, fun e => ⟨1, congrArg _ e⟩⟩
  let _ : Module S M.W := IsLocalizedModule.module P LinearMap.id
  have : IsScalarTower R S M.W := IsLocalizedModule.isScalarTower_module P LinearMap.id
  refine exists_rebase M fun s => ?_
  obtain ⟨x, e⟩ := IsLocalization.surj P s
  exact ⟨x.1, x.2, IsLocalization.map_units S x.2, e⟩
private theorem exists_rebase_quot (M : FiniteLengthSystem.{u} R) (q : R) (hs : Function.Surjective (algebraMap R S))
    (hk : ∀ r, algebraMap R S r = 0 → q ∣ r)
    (h : PP.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteLengthSystem.{u} S, Nonempty (Rebase M N) := by
  have kill : ∀ w : M.W, q • w = 0 := fun w => by
    simpa [act_apply] using congrFun (PP.Sub.mem_bot.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()
  have ker : RingHom.ker (algebraMap R S) ≤ RingHom.ker (algebraMap R (Module.End R M.W)) := fun r hr => by
    obtain ⟨c, rfl⟩ := hk r hr
    exact LinearMap.ext fun w => (mul_smul q c w).trans (kill _)
  let ψ : S →+* Module.End R M.W := (algebraMap R S).liftOfSurjective hs ⟨_, ker⟩
  have hψ : ∀ r, ψ (algebraMap R S r) = algebraMap R _ r := (algebraMap R S).liftOfSurjective_comp_apply hs ⟨_, ker⟩
  let _ : Module S M.W := Module.compHom M.W ψ
  have : IsScalarTower R S M.W := ⟨fun r s w => by
    change ψ (r • s) w = r • ψ s w
    rw [Algebra.smul_def, map_mul, hψ]
    rfl⟩
  refine exists_rebase M fun s => ?_
  obtain ⟨r, rfl⟩ := hs s
  exact ⟨r, 1, by simp, by simp⟩
theorem exists_rebase_rat (M : FiniteLengthSystem.{u} ℤ)
    (h : ∀ n : ℤ, n ≠ 0 → PP.Sub.comap (Matrix.of fun _ _ : Unit => n) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteLengthSystem.{u} ℚ, Nonempty (Rebase M N) :=
  exists_rebase_loc M (nonZeroDivisors ℤ) fun q hq => h q (nonZeroDivisors.ne_zero hq)
theorem exists_rebase_zmod (M : FiniteLengthSystem.{u} ℤ) (n : ℕ)
    (h : PP.Sub.map (Matrix.of fun _ _ : Unit => (n : ℤ)) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteLengthSystem.{u} (ZMod n), Nonempty (Rebase M N) :=
  exists_rebase_quot M n (ZMod.ringHom_surjective _) (fun r hr => (ZMod.intCast_zmod_eq_zero_iff_dvd r n).1 hr) h
end FiniteLengthSystem

end AbcFoundations
