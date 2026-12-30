module

public import AbcConjecture.Foundations.HadamardValuedLattices.DefinableSubmoduleCalculus
import AbcConjecture.Foundations.HadamardValuedLattices.PositivePrimitiveCalculus.SubquotientLift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace PP
variable {R : Type} [CommRing R] {M : PP.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem isDefinableSystem_pi {I : Type} (M : I → PP.{u} R) : IsPositivePrimitiveSystem R (∀ i, (M i).W)
    fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1} where
  bot_mem ι _ := ⟨fun _ => ⊥, fun x => ⟨fun hx i => funext fun k => congrFun (congrFun hx k) i,
    fun hx => funext fun k => funext fun i => congrFun (hx i) k⟩⟩
  inf_mem := by
    rintro ι _ A B ⟨S, hS⟩ ⟨T, hT⟩
    exact ⟨fun i => S i ⊓ T i, fun x => (and_congr (hS x) (hT x)).trans forall_and.symm⟩
  sup_mem := by
    rintro ι _ A B ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨fun i => S i ⊔ T i, fun x => Submodule.mem_sup.trans ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, z, hz, rfl⟩ i
      exact Submodule.add_mem_sup ((hS y).1 hy i) ((hT z).1 hz i)
    · choose y hy z hz e using fun i => Submodule.mem_sup.1 (hx i)
      exact ⟨fun k i => y i k, (hS _).2 hy, fun k i => z i k, (hT _).2 hz,
        funext fun k => funext fun i => congrFun (e i) k⟩
  map_mem := by
    rintro ι κ _ _ t A ⟨S, hS⟩
    refine ⟨fun i => (S i).map t, fun x => ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact ⟨_, (hS y).1 hy i, (PositivePrimitiveRelations.act_coord t y i).symm⟩
    · choose y hy e using hx
      exact ⟨fun k i => y i k, (hS _).2 hy,
        funext fun k => funext fun i => congrFun ((PositivePrimitiveRelations.act_coord t (fun k i => y i k) i).trans (e i)) k⟩
  comap_mem := by
    rintro ι κ _ _ t B ⟨S, hS⟩
    refine ⟨fun i => (S i).comap t, fun x => (hS _).trans (forall_congr' fun i => ?_)⟩
    rw [PositivePrimitiveRelations.act_coord, Sub.mem_comap]
def pi {I : Type} (M : I → PP.{u} R) : PP.{u} R := of (∀ i, (M i).W)
  (fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1}) (isDefinableSystem_pi M)
def liftSet (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) : Set (ι × κ → M.W) :=
  {x | ∃ h : ∀ i, (fun k => x (i, k)) ∈ A.1, (fun i => Submodule.Quotient.mk ⟨_, h i⟩) ∈ S}
omit [Fintype κ] in
theorem liftSet_add (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    {x y} (hx : x ∈ liftSet A B S) (hy : y ∈ liftSet A B S) : x + y ∈ liftSet A B S := by
  obtain ⟨h, hx⟩ := hx
  obtain ⟨h', hy⟩ := hy
  exact ⟨fun i => A.1.add_mem (h i) (h' i), S.add_mem hx hy⟩
omit [Fintype κ] in
theorem liftSet_zero (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    0 ∈ liftSet A B S := ⟨fun _ => A.1.zero_mem, S.zero_mem⟩
omit [Fintype κ] in
theorem liftSet_smul (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    (c : R) {x} (hx : x ∈ liftSet A B S) : c • x ∈ liftSet A B S := by
  obtain ⟨h, hx⟩ := hx
  exact ⟨fun i => A.1.smul_mem c (h i), S.smul_mem c hx⟩
def liftSq (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Submodule R (ι × κ → M.W) where
  carrier := liftSet A B S
  add_mem' := liftSet_add A B S
  zero_mem' := liftSet_zero A B S
  smul_mem' := liftSet_smul A B S
section LiftSq
variable (A B : M.Sub κ) {ι ι' : Type}
omit [Fintype κ] in
private theorem liftSq_eq (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    liftSq A B S = PositivePrimitiveRelations.above (PositivePrimitiveRelations.rowIncl A.1 ι) ((B.1.comap A.1.subtype).mkQ.compLeft ι) S :=
  Submodule.ext fun _ => ⟨fun ⟨h, hx⟩ => ⟨fun i => ⟨_, h i⟩, hx, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ ⟨fun i => (y i).2, hy⟩⟩
omit [Fintype κ] in
private theorem cls_surjective (ι : Type) : Function.Surjective ((B.1.comap A.1.subtype).mkQ.compLeft ι) :=
  PositivePrimitiveRelations.compLeft_surjective (Submodule.mkQ_surjective _)
omit [Fintype κ] in
private theorem liftSq_le {S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    liftSq A B S ≤ liftSq A B T ↔ S ≤ T := by
  rw [liftSq_eq, liftSq_eq, PositivePrimitiveRelations.above_le (PositivePrimitiveRelations.rowIncl_injective _) (cls_surjective A B ι)]
omit [Fintype κ] in
private theorem liftSq_inf (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    liftSq A B (S ⊓ T) = liftSq A B S ⊓ liftSq A B T := by
  rw [liftSq_eq, liftSq_eq, liftSq_eq, PositivePrimitiveRelations.above_inf (PositivePrimitiveRelations.rowIncl_injective _)]
omit [Fintype κ] in
private theorem liftSq_sup (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    liftSq A B (S ⊔ T) = liftSq A B S ⊔ liftSq A B T := by
  simp only [liftSq_eq, PositivePrimitiveRelations.above_sup (cls_surjective A B ι)]
omit [Fintype κ] in
private theorem mem_liftSq_top {x : ι × κ → M.W} : x ∈ liftSq A B ⊤ ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
omit [Fintype κ] in
private theorem mem_liftSq_bot (hBA : B.1 ≤ A.1) {x : ι × κ → M.W} :
    x ∈ liftSq A B ⊥ ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 :=
  ⟨fun ⟨_, hx⟩ i => (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun hx i),
    fun h => ⟨fun i => hBA (h i), funext fun i => (Submodule.Quotient.mk_eq_zero _).2 (h i)⟩⟩
private theorem mem_rows [Fintype ι] {x : ι × κ → M.W} :
    x ∈ ((Sub.pi fun _ : ι => A).comap (sel R Prod.swap)).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.mem_comap_selection_iff.trans Sub.mem_pi
private theorem liftSq_top [Fintype ι] :
    liftSq A B (ι := ι) ⊤ = ((Sub.pi fun _ : ι => A).comap (sel R Prod.swap)).1 :=
  Submodule.ext fun _ => (mem_liftSq_top A B).trans (mem_rows A).symm
private theorem liftSq_bot [Fintype ι] (hBA : B ≤ A) :
    liftSq A B (ι := ι) ⊥ = ((Sub.pi fun _ : ι => B).comap (sel R Prod.swap)).1 :=
  Submodule.ext fun _ => (mem_liftSq_bot A B hBA).trans (mem_rows B).symm
open Classical in
private theorem liftSq_map [Fintype ι] (t : Matrix ι' ι R) (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    liftSq A B (S.map (act _ t)) =
      (liftSq A B S).map (act M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊔ liftSq A B ⊥ := by
  simp only [liftSq_eq]
  exact PositivePrimitiveRelations.above_map (cls_surjective A B ι) (PositivePrimitiveRelations.act_compLeft _ t) (PositivePrimitiveRelations.act_rowIncl _ t) S
open Classical in
private theorem liftSq_comap [Fintype ι] (t : Matrix ι' ι R) (S : Submodule R (ι' → A.1 ⧸ B.1.comap A.1.subtype)) :
    liftSq A B (S.comap (act _ t)) =
      (liftSq A B S).comap (act M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊓ liftSq A B ⊤ := by
  simp only [liftSq_eq]
  exact PositivePrimitiveRelations.above_comap (PositivePrimitiveRelations.rowIncl_injective _) (PositivePrimitiveRelations.act_compLeft _ t) (PositivePrimitiveRelations.act_rowIncl _ t) S
omit [Fintype κ] in
private theorem exists_liftSq (X : Submodule R (ι × κ → M.W)) :
    ∃ S, liftSq A B S = X ⊓ liftSq A B ⊤ ⊔ liftSq A B ⊥ := by
  simp only [liftSq_eq]
  exact ⟨_, PositivePrimitiveRelations.above_trace X⟩
end LiftSq
theorem isDefinableSystem_subquotient (A B : M.Sub κ) (hBA : B ≤ A) : IsPositivePrimitiveSystem R (A.1 ⧸ B.1.comap A.1.subtype)
    fun ι => {S | liftSq A B S ∈ M.D (ι × κ)} := by
  have top : ∀ ι [Fintype ι], liftSq A B ⊤ ∈ M.D (ι × κ) := fun ι _ => by
    rw [liftSq_top]
    exact Subtype.prop _
  have bot : ∀ ι [Fintype ι], liftSq A B ⊥ ∈ M.D (ι × κ) := fun ι _ => by
    rw [liftSq_bot A B hBA]
    exact Subtype.prop _
  refine ⟨bot, fun hS hT => ?_, fun hS hT => ?_, fun t _ hS => ?_, fun t _ hS => ?_⟩ <;> rw [Set.mem_ofPred_eq]
  · exact liftSq_inf A B _ _ ▸ M.inf_mem hS hT
  · exact liftSq_sup A B _ _ ▸ M.sup_mem hS hT
  · exact liftSq_map A B t _ ▸ M.sup_mem (M.map_mem _ hS) (bot _)
  · exact liftSq_comap A B t _ ▸ M.inf_mem (M.comap_mem _ hS) (top _)
def sq (A B : M.Sub κ) (hBA : B ≤ A) : PP.{u} R :=
  of (A.1 ⧸ B.1.comap A.1.subtype) (fun ι => {S | liftSq A B S ∈ M.D (ι × κ)}) (isDefinableSystem_subquotient A B hBA)
def piSub {I : Type} {M : I → PP.{u} R} {ι : Type} (S : ∀ i, (M i).Sub ι) : (pi M).Sub ι :=
  ⟨(⨅ i, (S i).1.comap ((LinearMap.proj i : (∀ i, (M i).W) →ₗ[R] (M i).W).compLeft ι) :
    Submodule R (ι → ∀ i, (M i).W)), S, fun _ => Submodule.mem_iInf _⟩
section PiSub
variable {I : Type} {N : I → PP.{u} R}
omit [Fintype ι] in
theorem mem_piSub {S : ∀ i, (N i).Sub ι} {x} : x ∈ (piSub S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf (M := ι → ∀ i, (N i).W) _
omit [Fintype ι] in
private theorem exists_single (i : I) (x : ι → (N i).W) :
    ∃ y : ι → ∀ i, (N i).W, ∀ S : ∀ i, (N i).Sub ι, y ∈ (piSub S).1 ↔ x ∈ (S i).1 := by
  classical
  refine ⟨fun k => Pi.single i (x k), fun S => mem_piSub.trans ⟨fun h => by simpa using h i, fun h j => ?_⟩⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa using h
  · simp only [Pi.single_eq_of_ne hj]
    exact (S j).1.zero_mem
omit [Fintype ι] in
theorem piSub_bijective : Function.Bijective (piSub : (∀ i, (N i).Sub ι) → (pi N).Sub ι) := by
  refine ⟨fun S T e => funext fun i => Sub.ext fun x => ?_,
    fun ⟨A, S, hS⟩ => ⟨S, Sub.ext fun x => mem_piSub.trans (hS x).symm⟩⟩
  obtain ⟨y, hy⟩ := exists_single i x
  rw [← hy, ← hy, e]
theorem piSub_le {S T : ∀ i, (N i).Sub ι} : piSub S ≤ piSub T ↔ S ≤ T := by
  refine ⟨fun h i x hx => ?_, fun h x hx => mem_piSub.2 fun i => h i (mem_piSub.1 hx i)⟩
  obtain ⟨y, hy⟩ := exists_single i x
  exact (hy T).1 (h ((hy S).2 hx))
private def piIso : (∀ i, (N i).Sub ι) ≃o (pi N).Sub ι := ⟨Equiv.ofBijective piSub piSub_bijective, piSub_le⟩
theorem piSub_inf (S T : ∀ i, (N i).Sub ι) : piSub (S ⊓ T) = piSub S ⊓ piSub T := piIso.map_inf S T
theorem piSub_sup (S T : ∀ i, (N i).Sub ι) : piSub (S ⊔ T) = piSub S ⊔ piSub T := piIso.map_sup S T
theorem piSub_top : piSub (⊤ : ∀ i, (N i).Sub ι) = ⊤ := piIso.map_top
theorem piSub_bot : piSub (⊥ : ∀ i, (N i).Sub ι) = ⊥ := piIso.map_bot
theorem piSub_map (t : Matrix κ ι R) (S : ∀ i, (N i).Sub ι) : piSub (fun i => (S i).map t) = (piSub S).map t := by
  refine Sub.ext fun x => mem_piSub.trans ⟨fun hx => ?_, ?_⟩
  · choose y hy e using hx
    exact ⟨fun k i => y i k, mem_piSub.2 hy,
      funext fun k => funext fun i => congrFun ((PositivePrimitiveRelations.act_coord t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, mem_piSub.1 hy i, (PositivePrimitiveRelations.act_coord t y i).symm⟩
theorem piSub_comap (t : Matrix κ ι R) (S : ∀ i, (N i).Sub κ) :
    piSub (fun i => (S i).comap t) = (piSub S).comap t :=
  Sub.ext fun x => mem_piSub.trans <| (forall_congr' fun i =>
    iff_of_eq (congrArg (· ∈ (S i).1) (PositivePrimitiveRelations.act_coord t x i).symm)).trans (Sub.mem_comap.trans mem_piSub).symm
def piComp (A : (pi N).Sub ι) (i : I) : (N i).Sub ι := A.2.choose i
omit [Fintype ι] in
theorem piSub_piComp (A : (pi N).Sub ι) : piSub (piComp A) = A :=
  Sub.ext fun x => mem_piSub.trans (A.2.choose_spec x).symm
omit [Fintype ι] in
theorem piComp_piSub (S : ∀ i, (N i).Sub ι) : piComp (piSub S) = S := piSub_bijective.1 (piSub_piComp _)
def Hom.toPi (φ : ∀ i, M.Hom (N i)) : M.Hom (pi N) where
  app ι _ :=
    { toFun A := piSub fun i => (φ i).app ι A
      map_sup' A B := by rw [← piSub_sup]; congr; funext i; exact (φ i).app_sup A B
      map_inf' A B := by rw [← piSub_inf]; congr; funext i; exact (φ i).app_inf A B
      map_top' := by rw [← piSub_top]; congr; funext i; exact (φ i).app_top
      map_bot' := by rw [← piSub_bot]; congr; funext i; exact (φ i).app_bot }
  app_map t A := (congrArg piSub (funext fun i => (φ i).app_map t A)).trans (piSub_map t _)
  app_comap t A := (congrArg piSub (funext fun i => (φ i).app_comap t A)).trans (piSub_comap t _)
theorem Hom.toPi_app (φ : ∀ i, M.Hom (N i)) (A : M.Sub ι) : (Hom.toPi φ).app ι A = piSub fun i => (φ i).app ι A := rfl
theorem exists_projHom (i : I) : ∃ φ : (pi N).Hom (N i), ∀ ι [Fintype ι] S, φ.app ι (piSub S) = S i := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => piComp A i, fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_, fun t A => ?_⟩,
    fun ι _ S => congrFun (piComp_piSub S) i⟩
  · rw [← piSub_piComp A, ← piSub_piComp B, ← piSub_sup]
    simp only [piComp_piSub, Pi.sup_apply]
  · rw [← piSub_piComp A, ← piSub_piComp B, ← piSub_inf]
    simp only [piComp_piSub, Pi.inf_apply]
  · rw [← piSub_top]
    exact congrFun (piComp_piSub _) i
  · rw [← piSub_bot]
    exact congrFun (piComp_piSub _) i
  · change piComp (A.map t) i = (piComp A i).map t
    rw [← piSub_piComp A, ← piSub_map, piComp_piSub, piComp_piSub]
  · change piComp (A.comap t) i = (piComp A i).comap t
    rw [← piSub_piComp A, ← piSub_comap, piComp_piSub, piComp_piSub]
end PiSub
section Sq
variable {A B : M.Sub κ} {hBA : B ≤ A}
def sqLift (S : (sq A B hBA).Sub ι) : M.Sub (ι × κ) := ⟨liftSq A B S.1, S.2⟩
def Sub.rows (ι : Type) [Fintype ι] (A : M.Sub κ) : M.Sub (ι × κ) := (Sub.pi fun _ : ι => A).comap (sel R Prod.swap)
theorem Sub.mem_rows {A : M.Sub κ} {x} : x ∈ (A.rows ι).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.mem_comap_selection_iff.trans Sub.mem_pi
theorem sqLift_le {S T : (sq A B hBA).Sub ι} : sqLift S ≤ sqLift T ↔ S ≤ T := liftSq_le A B
theorem sqLift_inf (S T : (sq A B hBA).Sub ι) : sqLift (S ⊓ T) = sqLift S ⊓ sqLift T :=
  Subtype.ext (liftSq_inf A B S.1 T.1)
theorem sqLift_sup (S T : (sq A B hBA).Sub ι) : sqLift (S ⊔ T) = sqLift S ⊔ sqLift T :=
  Subtype.ext (liftSq_sup A B S.1 T.1)
theorem sqLift_top : sqLift (⊤ : (sq A B hBA).Sub ι) = A.rows ι := Subtype.ext (liftSq_top A B)
theorem sqLift_bot : sqLift (⊥ : (sq A B hBA).Sub ι) = B.rows ι := Subtype.ext (liftSq_bot A B hBA)
open Classical in
theorem sqLift_map {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (sq A B hBA).Sub ι) :
    sqLift (S.map t) = (sqLift S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.rows ι' :=
  Subtype.ext ((liftSq_map A B t S.1).trans (congrArg _ (liftSq_bot A B hBA)))
open Classical in
theorem sqLift_comap {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (sq A B hBA).Sub ι') :
    sqLift (S.comap t) = (sqLift S).comap (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.rows ι :=
  Subtype.ext ((liftSq_comap A B t S.1).trans (congrArg _ (liftSq_top A B)))
theorem exists_sqRes (hBA : B ≤ A) (X : M.Sub (ι × κ)) :
    ∃ S : (sq A B hBA).Sub ι, sqLift S = X ⊓ A.rows ι ⊔ B.rows ι := by
  obtain ⟨S, hS⟩ := exists_liftSq A B X.1
  rw [liftSq_top, liftSq_bot A B hBA] at hS
  have mem : liftSq A B S ∈ M.D (ι × κ) := Set.mem_of_eq_of_mem hS (X ⊓ A.rows ι ⊔ B.rows ι).2
  exact ⟨⟨S, mem⟩, Subtype.ext hS⟩
def sqRes (hBA : B ≤ A) (X : M.Sub (ι × κ)) : (sq A B hBA).Sub ι := (exists_sqRes hBA X).choose
theorem sqLift_sqRes (X : M.Sub (ι × κ)) : sqLift (sqRes hBA X) = X ⊓ A.rows ι ⊔ B.rows ι :=
  (exists_sqRes hBA X).choose_spec
private theorem sqLift_injective : Function.Injective (sqLift : (sq A B hBA).Sub ι → _) :=
  fun _ _ e => le_antisymm (sqLift_le.1 e.le) (sqLift_le.1 e.ge)
private theorem sqLift_sqRes_of_le {X : M.Sub (ι × κ)} (hB : B.rows ι ≤ X) (hA : X ≤ A.rows ι) :
    sqLift (sqRes hBA X) = X := by rw [sqLift_sqRes, inf_eq_left.2 hA, sup_eq_left.2 hB]
private theorem rows_le_sqLift (S : (sq A B hBA).Sub ι) : B.rows ι ≤ sqLift S :=
  sqLift_bot.ge.trans (sqLift_le.2 bot_le)
private theorem sqLift_le_rows (S : (sq A B hBA).Sub ι) : sqLift S ≤ A.rows ι :=
  (sqLift_le.2 le_top).trans sqLift_top.le
theorem sqRes_mono {X Y : M.Sub (ι × κ)} (h : X ≤ Y) : sqRes hBA X ≤ sqRes hBA Y :=
  sqLift_le.1 (by rw [sqLift_sqRes, sqLift_sqRes]; exact sup_le_sup_right (inf_le_inf_right _ h) _)
private theorem Hom.app_rows {N : PP.{u} R} (φ : M.Hom N) (A : M.Sub κ) :
    φ.app _ (A.rows ι) = (φ.app κ A).rows ι := by rw [Sub.rows, φ.app_comap, φ.app_pi, Sub.rows]
theorem Hom.exists_sq {N : PP.{u} R} (φ : M.Hom N) (hBA : B ≤ A) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') : ∃ ψ : (sq A B hBA).Hom (sq A' B' h'),
      ∀ ι [Fintype ι] S, sqLift (ψ.app ι S) = φ.app _ (sqLift S) := by
  subst hA hB
  have trace : ∀ ι [Fintype ι] (S : (sq A B hBA).Sub ι), ∃ T : (sq _ _ h').Sub ι, sqLift T = φ.app _ (sqLift S) :=
    fun ι _ S => ⟨_, sqLift_sqRes_of_le ((φ.app_rows B).ge.trans (φ.mono (rows_le_sqLift S)))
      ((φ.mono (sqLift_le_rows S)).trans (φ.app_rows A).le)⟩
  choose ψ lift using trace
  refine ⟨⟨fun ι _ => ⟨⟨⟨ψ ι, fun S T => sqLift_injective ?_⟩,
    fun S T => sqLift_injective ?_⟩, sqLift_injective ?_, sqLift_injective ?_⟩,
    fun t S => sqLift_injective ?_, fun t S => sqLift_injective ?_⟩, lift⟩
  · simp only [lift, sqLift_sup, app_sup]
  · simp only [lift, sqLift_inf, app_inf]
  · simp only [lift, sqLift_top, app_rows]
  · simp only [lift, sqLift_bot, app_rows]
  · refine (lift _ _).trans ?_
    rw [sqLift_map, sqLift_map, app_sup, φ.app_map, app_rows]
    exact congrArg (fun X => Sub.map _ X ⊔ _) (lift _ S).symm
  · refine (lift _ _).trans ?_
    rw [sqLift_comap, sqLift_comap, app_inf, φ.app_comap, app_rows]
    exact congrArg (fun X => Sub.comap _ X ⊓ _) (lift _ S).symm
theorem Act.exists_sq {G : Type} [Group G] (a : Act G M) (hBA : B ≤ A) (hA : ∀ g, (a.hom g).app κ A = A)
    (hB : ∀ g, (a.hom g).app κ B = B) : ∃ b : Act G (sq A B hBA),
      ∀ g ι [Fintype ι] S, sqLift ((b.hom g).app ι S) = (a.hom g).app _ (sqLift S) := by
  choose ψ hψ using fun g => (a.hom g).exists_sq hBA (hA g) (hB g) hBA
  refine ⟨⟨ψ, fun ι _ S => sqLift_injective ?_, fun g h ι _ S => sqLift_injective ?_⟩, hψ⟩
  · rw [hψ, a.one]
  · rw [hψ, hψ, hψ, a.mul]
end Sq
theorem Hom.exists_piMap {I : Type} {N N' : I → PP.{u} R} (φ : ∀ i, (N i).Hom (N' i)) :
    ∃ Φ : (pi N).Hom (pi N'), ∀ ι [Fintype ι] S, Φ.app ι (piSub S) = piSub fun i => (φ i).app ι (S i) := by
  choose π hπ using fun i => exists_projHom (N := N) i
  exact ⟨Hom.toPi fun i => (φ i).comp (π i), fun ι _ S => by simp only [Hom.toPi_app, Hom.comp_app, hπ]⟩
end PP

end AbcFoundations
