module

public import AbcConjecture.Foundations.HadamardValuedLattices.GeneratedSystems
public import AbcConjecture.Foundations.HadamardValuedLattices.Ultraproduct
import AbcConjecture.Foundations.HadamardValuedLattices.ScalarExtension.ExtendedSystem
import AbcConjecture.Foundations.HadamardValuedLattices.ScalarExtension.DenseCorrespondence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

structure FiniteLengthSystem.BaseChange {K K' : Type} [Field K] [Field K'] [Algebra K K'] (M : FiniteLengthSystem.{u} K) (N : FiniteLengthSystem.{u} K') where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  length_app : ∀ ι [Fintype ι] A, FiniteLengthSystem.lg (app ι A) = FiniteLengthSystem.lg A
  app_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap K K'))
  app_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) B,
    app ι (B.comap t) = (app κ B).comap (t.map (algebraMap K K'))
  reg : ∀ (F : IntermediateField K K') {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
    {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι F) (A : M.Sub ι),
    Fintype.card n * FiniteLengthSystem.lg (M := N) ((app ι A).map (t.map F.val)) = FiniteLengthSystem.lg (M := M)
      ((PP.Sub.pi fun _ : n => A).map
        (Matrix.of fun (k : κ × n) (i : ι × n) => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2))
  dense : ∀ ι [Fintype ι] (B : N.Sub ι), ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
    ValLat.d1 B ((app κ A).map t) < ε
theorem FiniteLengthSystem.exists_baseChange' {K K' : Type} [Field K] [Field K'] [Algebra K K'] [Algebra.IsAlgebraic K K']
    (M : FiniteLengthSystem.{u} K) : ∃ N : FiniteLengthSystem.{u} K', Nonempty (FiniteLengthSystem.BaseChange M N) := by
  obtain ⟨N, φ, dense, rel⟩ := (ScalarExt.extPre K' M).exists_completion'
  have fin : N.rel (⊤ : N.toPP.Sub Unit) ⊥ ≠ ∞ := by
    rw [← φ.app_top, ← φ.app_bot, rel]
    exact ScalarExt.rel_ne_top _ _
  obtain ⟨N, rfl⟩ : ∃ N' : FiniteLengthSystem.{u} K', N'.toLen = N := ⟨⟨N, fin⟩, rfl⟩
  have length_phi : ∀ ι [Fintype ι] S, lg (M := N) (φ.app ι S) = ((ScalarExt.extPre K' M).rel S ⊥).toReal :=
    fun ι _ S => by rw [← rel, φ.app_bot]; rfl
  refine ⟨N, ⟨
    { app ι _ := (φ.app ι).comp (ScalarExt.bcHom K' M ι)
      length_app ι _ A := (length_phi ι _).trans (ScalarExt.rel_bcHom A)
      app_map t A := (congrArg _ (ScalarExt.bcHom_map t A)).trans (φ.app_map _ _)
      app_comap t A := (congrArg _ (ScalarExt.bcHom_comap t A)).trans (φ.app_comap _ _)
      reg F _ _ _ b _ _ _ _ t A := ?_
      dense ι _ B ε hε := ?_ }⟩⟩
  · rw [BoundedLatticeHom.comp_apply, ← φ.app_map, length_phi]
    exact ScalarExt.rel_bcHom_map b t A
  · obtain ⟨S, hS⟩ := dense ι B (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    obtain ⟨κ, _, A, t, rfl⟩ := ScalarExt.exists_eq_map S
    refine ⟨κ, inferInstance, A, t, ?_⟩
    rw [BoundedLatticeHom.comp_apply, ← φ.app_map, ValLat.d1_eq, ← toReal_rel, ← toReal_rel,
      ← ENNReal.toReal_add (rel_ne_top _ _) (rel_ne_top _ _), add_comm]
    exact ENNReal.toReal_lt_of_lt_ofReal hS

namespace FiniteLengthSystem.BaseChange
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {M M' : FiniteLengthSystem.{u} K} {N N' : FiniteLengthSystem.{u} K'}
  (B : BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem app_oplus (A : M.Sub ι) (C : M.Sub κ) : B.app _ (A.oplus C) = (B.app ι A).oplus (B.app κ C) := by
  rw [PP.Sub.oplus_eq, PP.Sub.oplus_eq, InfHomClass.map_inf, B.app_comap, B.app_comap, selectionMatrix_map₄, selectionMatrix_map₄]
theorem app_pi {J : Type} [Fintype J] (A : J → M.Sub ι) :
    B.app _ (PP.Sub.pi A) = PP.Sub.pi fun j => B.app ι (A j) := by
  simp only [PP.Sub.pi_eq, map_finset_inf, Function.comp_def, B.app_comap, selectionMatrix_map₄]
variable [Algebra.IsAlgebraic K K']
private theorem length_map_congr (B' : BaseChange M' N') (A : M.Sub ι) (A' : M'.Sub ι) (t : Matrix κ ι K')
    (h : ∀ (F : IntermediateField K K') (n : ℕ) (b : Module.Basis (Fin n) K F) (s : Matrix κ ι F),
      lg (M := M) ((PP.Sub.pi fun _ : Fin n => A).map (ScalarExt.regularRepMatrix₂ b s)) =
        lg (M := M') ((PP.Sub.pi fun _ : Fin n => A').map (ScalarExt.regularRepMatrix₂ b s))) :
    lg (M := N) ((B.app ι A).map t) = lg (M := N') ((B'.app ι A').map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := ScalarExt.exists_field t (⊥ : IntermediateField K K')
  let b := Module.finBasis K F
  refine mul_left_cancel₀ (ScalarExt.card_pos b).ne' ?_
  rw [B.reg F b, B'.reg F b]
  exact h F _ b s
theorem congr₂ (B' : BaseChange M' N') {T : Type} (U : T → M.Sub Unit) (U' : T → M'.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      lg (M := M) (⨆ i, PP.Sub.col (fun r => t r i) (U (a i))) =
      lg (M := M') (⨆ i, PP.Sub.col (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    lg (M := N) (⨆ i, PP.Sub.col (fun r => t r i) (B.app Unit (U (a i)))) =
      lg (M := N') (⨆ i, PP.Sub.col (fun r => t r i) (B'.app Unit (U' (a i)))) := by
  rw [iSup_col, iSup_col, ← B.app_pi, ← B'.app_pi]
  refine B.length_map_congr B' _ _ _ fun F n b s => ?_
  have e : s = Matrix.of fun k (p : Unit × κ) => Matrix.of (fun k i => s k ((), i)) k p.2 := rfl
  rw [e, ScalarExt.pi_map_regularRepMatrix, ScalarExt.pi_map_regularRepMatrix]
  exact h _ fun p : κ × Fin n => a p.1
theorem congr {T : Type} (U U' : T → M.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      lg (M := M) (⨆ i, PP.Sub.col (fun r => t r i) (U (a i))) =
      lg (M := M) (⨆ i, PP.Sub.col (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    lg (M := N) (⨆ i, PP.Sub.col (fun r => t r i) (B.app Unit (U (a i)))) =
      lg (M := N) (⨆ i, PP.Sub.col (fun r => t r i) (B.app Unit (U' (a i)))) := B.congr₂ B U U' h t a
theorem existsUnique_map (B' : BaseChange M' N') (ψ : M.toPP.Hom M'.toPP) (hψ : PreservesLength ψ) :
    ∃! χ : N.toPP.Hom N'.toPP, PreservesLength χ ∧ ∀ ι [Fintype ι] A, χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) := by
  classical
  let P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop := fun ι _ T T' =>
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
      T = (B.app κ A).map t ∧ T' = (B'.app κ (ψ.app κ A)).map t
  have dense : ∀ ι [Fintype ι] (S : N.Sub ι), S ∈ ValLat.cl {T | ∃ T', P ι T T'} := fun ι _ S ε hε =>
    let ⟨κ, _, A, t, h⟩ := B.dense ι S ε hε
    ⟨_, ⟨_, κ, _, A, t, rfl, rfl⟩, h⟩
  have lg_eq : ∀ {ι} [Fintype ι] {T T'}, P ι T T' → lg T' = lg T := by
    rintro ι _ _ _ ⟨κ, _, A, t, rfl, rfl⟩
    refine B'.length_map_congr B _ _ t fun F n b s => ?_
    rw [← ψ.app_pi, ← ψ.app_map, hψ]
  have top : ∀ ι [Fintype ι], P ι ⊤ ⊤ := fun ι _ => ⟨ι, inferInstance, ⊤, 1, by simp, by simp⟩
  have sup : ∀ {ι} [Fintype ι] {S S' T T'}, P ι S S' → P ι T T' → P ι (S ⊔ T) (S' ⊔ T') := by
    rintro ι _ _ _ _ _ ⟨κ, _, A, t, rfl, rfl⟩ ⟨κ', _, A', t', rfl, rfl⟩
    refine ⟨κ ⊕ κ', inferInstance, A.oplus A', Matrix.fromCols t t', ?_, ?_⟩
    · rw [B.app_oplus, PP.Sub.map_fromCols]
    · rw [ψ.app_oplus, B'.app_oplus, PP.Sub.map_fromCols]
  have map : ∀ {ι ι'} [Fintype ι] [Fintype ι'] (s : Matrix ι' ι K') {T T'}, P ι T T' → P ι' (T.map s) (T'.map s) := by
    rintro ι ι' _ _ s _ _ ⟨κ, _, A, t, rfl, rfl⟩
    exact ⟨κ, inferInstance, A, s * t, PP.Sub.map_map .., PP.Sub.map_map ..⟩
  obtain ⟨χ, hχ, ext⟩ := ScalarExt.exists_hom_of_dense_correspondence lg_eq top sup map dense
  refine ⟨χ, ⟨hχ, fun ι _ A => ext ι _ _ ⟨ι, _, A, 1, (PP.Sub.map_one _).symm, (PP.Sub.map_one _).symm⟩⟩, ?_⟩
  rintro χ' ⟨hχ', e⟩
  refine PP.Hom.ext fun ι _ => ValLat.eq_of_dense (L := N.Sub ι) (L' := N'.Sub ι) (dense ι)
    (fun S T => (hχ'.d1 S T).le) (fun S T => (hχ.d1 S T).le) ?_
  rintro _ ⟨_, κ, _, A, t, rfl, rfl⟩
  rw [ext ι _ _ ⟨κ, _, A, t, rfl, rfl⟩, χ'.app_map, e]
theorem exists_act {G : Type} [Group G] (a : Act G M) :
    ∃ b : Act G N, ∀ g ι [Fintype ι] A, (b.hom g).app ι (B.app ι A) = B.app ι ((a.hom g).app ι A) := by
  choose χ hχ uniq using fun g => B.existsUnique_map B (a.hom g) (a.keepsLg g)
  refine ⟨⟨⟨χ, fun ι _ A => ?_, fun g h ι _ A => ?_⟩, fun g => (hχ g).1⟩, fun g => (hχ g).2⟩
  · rw [← uniq 1 (PP.Hom.id _) ⟨PreservesLength.id N, fun ι _ A => by rw [a.one]; rfl⟩]; rfl
  · rw [← uniq (g * h) ((χ g).comp (χ h)) ⟨(hχ h).1.comp (hχ g).1, fun ι _ A => by
      rw [PP.Hom.comp_app, (hχ h).2, (hχ g).2, a.mul]⟩]; rfl
end FiniteLengthSystem.BaseChange

end AbcFoundations
