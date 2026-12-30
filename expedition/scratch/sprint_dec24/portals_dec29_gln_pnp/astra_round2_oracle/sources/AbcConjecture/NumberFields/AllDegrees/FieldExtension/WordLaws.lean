import AbcConjecture.NumberFields.AllDegrees.ScalarExtension
import AbcConjecture.Foundations.HadamardValuedLattices.ScalarExtension.RegularRepresentation

noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module

private def basisRow {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (ι : Type) [DecidableEq ι] :
    Matrix ι (ι × n) 𝔽 :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

private theorem regular_algebraMap {𝔽 n ι κ : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n]
    (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℚ) :
    regular b (t.map (algebraMap ℚ 𝔽)) = Matrix.blockDiagonal fun _ : n => t :=
  ScalarExt.regularRepMatrix_algebraMap b t

private theorem pi_comap_blockDiagonal {M : FiniteLengthSystem.{0} ℚ} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] [DecidableEq J]
    (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (PP.Sub.pi fun _ : J => B).comap (Matrix.blockDiagonal fun _ : J => t) = PP.Sub.pi fun _ : J => B.comap t :=
  PP.Sub.ext fun x => by simp only [PP.Sub.mem_comap, PP.Sub.mem_pi, ScalarExt.act_blockDiagonal]

namespace PartitionModelExtensionParty
variable {A : Arith} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : PartitionModelExtensionParty A.toLeveledPartitionPartyModel 𝔽 ω)

private theorem card_pos : (0 : ℝ) < Fintype.card (Fin (finrank ℚ 𝔽)) := by
  rw [Fintype.card_fin]; exact_mod_cast Module.finrank_pos

private theorem e_le_iff {ι : Type} [Fintype ι] {S T : E.B.M.Sub ι} : E.st.e ι S ≤ E.st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (E.st.e ι) h⟩
  have h1 : E.st.e ι (S ⊓ T) = E.st.e ι S := by rw [map_inf, inf_eq_left.2 h]
  have h2 : FiniteLengthSystem.lg (S ⊓ T) = FiniteLengthSystem.lg S := by
    have h3 := congrArg FiniteLengthSystem.lg h1
    rw [E.st.lg, E.st.lg] at h3
    exact mul_left_cancel₀ card_pos.ne' h3
  exact inf_eq_left.1 (inf_le_left.eq_of_not_lt fun hlt => (FiniteLengthSystem.length_strictMono hlt).ne h2)

private theorem e_injective {ι : Type} [Fintype ι] : Function.Injective (E.st.e ι) := fun _ _ h =>
  le_antisymm (E.e_le_iff.1 h.le) (E.e_le_iff.1 h.ge)

private theorem ext_bot {ι : Type} [Fintype ι] : E.ext ι ⊥ = ⊥ :=
  E.e_injective (by rw [map_bot (E.st.e ι), E.e_ext]; exact PP.Sub.pi_bot)

private theorem ext_inf {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊓ V) = E.ext ι U ⊓ E.ext ι V :=
  E.e_injective (by rw [map_inf (E.st.e ι), E.e_ext, E.e_ext, E.e_ext]; exact PP.Sub.pi_inf (fun _ => U) fun _ => V)

private theorem ext_sup {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊔ V) = E.ext ι U ⊔ E.ext ι V :=
  E.e_injective (by rw [map_sup (E.st.e ι), E.e_ext, E.e_ext, E.e_ext]; exact PP.Sub.pi_sup (fun _ => U) fun _ => V)

private theorem ext_map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub ι) :
    E.ext κ (U.map t) = (E.ext ι U).map (t.map (algebraMap ℚ 𝔽)) :=
  E.e_injective (by rw [E.st.map, E.e_ext, E.e_ext, regular_algebraMap, ScalarExt.pi_map])

private theorem ext_comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub κ) :
    E.ext ι (U.comap t) = (E.ext κ U).comap (t.map (algebraMap ℚ 𝔽)) :=
  E.e_injective (by rw [E.st.comap, E.e_ext, E.e_ext, regular_algebraMap, pi_comap_blockDiagonal])

private theorem length_extension₂ {ι : Type} [Fintype ι] (U : A.M.Sub ι) : FiniteLengthSystem.lg (E.ext ι U) = FiniteLengthSystem.lg U := by
  have h := E.st.lg (E.ext ι U)
  rw [E.e_ext, FiniteLengthSystem.length_pi₂, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ card_pos.ne' h).symm

private theorem d1_ext {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : ValLat.d1 (E.ext ι U) (E.ext ι V) = ValLat.d1 U V := by
  rw [ValLat.d1, ValLat.d1, ← E.ext_sup, ← E.ext_inf, FiniteLengthSystem.val_eq_length, FiniteLengthSystem.val_eq_length, FiniteLengthSystem.val_eq_length,
    FiniteLengthSystem.val_eq_length, E.length_extension₂, E.length_extension₂]

private theorem map_smul_one_le {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝔽) (S : E.B.M.Sub ι) :
    S.map (c • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [act_smul, act_one]
  exact S.1.smul_mem c hx

private theorem sum_repr_one_mul {n : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (j k : n) :
    ∑ m, b.repr 1 m * b.repr (b j * b m) k = if j = k then 1 else 0 := by
  have h : ∑ m, b.repr 1 m • (b j * b m) = b j := by
    simp_rw [← mul_smul_comm, ← Finset.mul_sum, b.sum_repr, mul_one]
  have h2 := congrArg (fun y => b.repr y k) h
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    b.repr_self, Finsupp.single_apply] at h2
  exact h2

private theorem map_basisRow {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) :
    (E.ext _ (E.st.e ι S)).map (basisRow E.b ι) = S := by
  refine E.e_injective ?_
  rw [E.st.map, E.e_ext]
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, hv, rfl⟩
    have key : AbcFoundations.act A.M.W (regular E.b (basisRow E.b ι)) v =
        ∑ m, AbcFoundations.act A.M.W (regular E.b (E.b m • (1 : Matrix ι ι 𝔽))) fun p => v (p, m) := by
      funext ⟨i, k⟩
      simp only [act_apply, Finset.sum_apply, regular, basisRow, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply,
        zero_smul, apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    rw [key]
    refine (E.st.e ι S).1.sum_mem fun m _ => ?_
    have hle : (E.st.e ι S).map (regular E.b (E.b m • (1 : Matrix ι ι 𝔽))) ≤ E.st.e ι S := by
      rw [← E.st.map]; exact OrderHomClass.mono _ (E.map_smul_one_le _ S)
    exact hle ⟨_, PP.Sub.mem_pi.1 hv m, rfl⟩
  · refine ⟨fun q => E.b.repr 1 q.2 • x q.1, PP.Sub.mem_pi.2 fun m => (E.st.e ι S).1.smul_mem (E.b.repr 1 m) hx, ?_⟩
    funext ⟨i, k⟩
    simp only [act_apply, regular, basisRow, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_smul,
      apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, smul_smul, ← Finset.sum_smul]
    simp only [mul_comm _ (E.b.repr 1 _), sum_repr_one_mul, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

private theorem word_e {ι : Type} [Fintype ι] {S : E.B.M.Sub ι} (h : PP.Word E.B.steps ι S) :
    PP.Word A.steps (ι × Fin (finrank ℚ 𝔽)) (E.st.e ι S) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [E.step, E.e_ext]
    exact PP.Word.pi fun _ => PP.Word.gen ⟨x, a, hx, rfl⟩
  | bot => rw [map_bot]; exact PP.Word.bot _
  | inf _ _ a b => rw [map_inf]; exact a.inf b
  | sup _ _ a b => rw [map_sup]; exact a.sup b
  | map t _ a => rw [E.st.map]; exact a.map _
  | comap t _ a => rw [E.st.comap]; exact a.comap _

private theorem word_ext {ι : Type} [Fintype ι] {U : A.M.Sub ι} (h : PP.Word A.steps ι U) :
    PP.Word E.B.steps ι (E.ext ι U) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← E.step]
    exact PP.Word.gen ⟨x, a, hx, rfl⟩
  | bot => rw [E.ext_bot]; exact PP.Word.bot _
  | inf _ _ a b => rw [E.ext_inf]; exact a.inf b
  | sup _ _ a b => rw [E.ext_sup]; exact a.sup b
  | map t _ a => rw [E.ext_map]; exact a.map _
  | comap t _ a => rw [E.ext_comap]; exact a.comap _

private theorem exists_word_near {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ S', PP.Word E.B.steps ι S' ∧ ValLat.d1 S S' < ε := by
  classical
  obtain ⟨Y, hY, hd⟩ := A.dense _ (E.st.e ι S) ε hε
  refine ⟨(E.ext _ Y).map (basisRow E.b ι), (E.word_ext hY).map _, ?_⟩
  calc ValLat.d1 S ((E.ext _ Y).map (basisRow E.b ι))
      = ValLat.d1 ((E.ext _ (E.st.e ι S)).map (basisRow E.b ι)) ((E.ext _ Y).map (basisRow E.b ι)) := by
        rw [E.map_basisRow]
    _ ≤ ValLat.d1 (E.ext _ (E.st.e ι S)) (E.ext _ Y) := FiniteLengthSystem.d1_map _ _ _
    _ = ValLat.d1 (E.st.e ι S) Y := E.d1_ext _ _
    _ < ε := hd

end PartitionModelExtensionParty

theorem wordLawsHold : WordLawsHold := fun _ _ _ _ _ E =>
  ⟨fun _ _ _ h => E.word_e h, fun _ _ _ h => E.word_ext h, fun _ _ S ε hε => E.exists_word_near S ε hε⟩

end AbcNumberFields.DegreeFree
