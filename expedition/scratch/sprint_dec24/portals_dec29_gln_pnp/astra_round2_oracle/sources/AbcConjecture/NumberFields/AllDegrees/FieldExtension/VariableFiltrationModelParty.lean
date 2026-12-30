import AbcConjecture.NumberFields.AllDegrees.ScalarExtension
import AbcConjecture.Foundations.HadamardValuedLattices.ScalarExtension.RegularRepresentation
import AbcConjecture.Foundations.Places.ReductionModPrime.Transport

open scoped NNReal ENNReal BigOperators Kronecker
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module UniformInequality

section Stable
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : FiniteLengthSystem.{0} ℚ} {N : FiniteLengthSystem.{0} 𝔽}

private theorem regular_smul_one {ι : Type} [DecidableEq ι] (a : 𝔽) :
    regular b (a • (1 : Matrix ι ι 𝔽)) = (1 : Matrix ι ι ℚ) ⊗ₖ Algebra.leftMulMatrix b a := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : k = i
  · subst h
    simp [regular]
  · simp [regular, h]

private theorem regular_selection₂ {ι κ : Type} (f : κ → ι) :
    regular b (sel 𝔽 f) = sel ℚ fun p : κ × n => (f p.1, p.2) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : l' = l
    · subst h'
      simp [regular, sel]
    · simp [regular, sel, h', Matrix.one_apply_ne (Ne.symm h')]
  · simp [regular, sel, h]

private theorem pi_stable {ι : Type} [Fintype ι] [DecidableEq ι] (U : M.Sub ι) (a : 𝔽) :
    (PP.Sub.pi fun _ : n => U).map (regular b (a • (1 : Matrix ι ι 𝔽))) ≤ PP.Sub.pi fun _ : n => U := by
  rw [regular_smul_one]
  exact ScalarExt.pi_map_kron_le _ U

omit [Algebra ℚ 𝔽] in
private theorem map_smul_one_le {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    S.map (a • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [act_smul, act_one]
  exact S.1.smul_mem a hx

omit [DecidableEq n] in
private theorem card_cast_ne_zero [Nonempty n] : (Fintype.card n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

namespace IsStablePart
variable (st : IsStablePart b M N) [Nonempty n]

omit [Nonempty n] in
private theorem e_stable {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    (st.e ι S).map (regular b (a • (1 : Matrix ι ι 𝔽))) ≤ st.e ι S := by
  rw [← st.map]
  exact OrderHomClass.mono _ (map_smul_one_le S a)

include st in
private theorem e_le_iff {ι : Type} [Fintype ι] {S T : N.Sub ι} : st.e ι S ≤ st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono _ h⟩
  have l : FiniteLengthSystem.lg (S ⊓ T) = FiniteLengthSystem.lg S := by
    have e := congrArg FiniteLengthSystem.lg (show st.e ι (S ⊓ T) = st.e ι S by rw [map_inf, inf_eq_left.2 h])
    rw [st.lg, st.lg] at e
    exact mul_left_cancel₀ (card_cast_ne_zero (n := n)) e
  rcases (inf_le_left : S ⊓ T ≤ S).lt_or_eq with lt | eq
  · exact absurd l (FiniteLengthSystem.length_strictMono lt).ne
  · exact inf_eq_left.1 eq

private theorem e_injective {ι : Type} [Fintype ι] : Function.Injective (st.e ι) := fun _ _ h =>
  le_antisymm (st.e_le_iff.1 h.le) (st.e_le_iff.1 h.ge)

open Classical in
private def lift {ι : Type} [Fintype ι] (S : M.Sub (ι × n)) : N.Sub ι :=
  if h : ∃ T, st.e ι T = S then h.choose else ⊥

omit [Nonempty n] in
private theorem e_lift {ι : Type} [Fintype ι] {S : M.Sub (ι × n)} (h : ∃ T, st.e ι T = S) :
    st.e ι (st.lift S) = S := by
  simp only [lift, h, ↓reduceDIte]
  exact h.choose_spec

omit [Nonempty n] in
private theorem exists_pi {ι : Type} [Fintype ι] (U : M.Sub ι) : ∃ T, st.e ι T = PP.Sub.pi fun _ : n => U := by
  classical exact st.onto _ (pi_stable U)

omit [Nonempty n] in
private theorem exists_hom (φ : M.toPP.Hom M.toPP) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    ∃ T, st.e ι T = φ.app _ (st.e ι S) := by
  classical
  refine st.onto _ fun a => ?_
  rw [← φ.app_map]
  exact φ.mono (st.e_stable S a)

private def extend (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι where
  toFun U := st.lift (PP.Sub.pi fun _ : n => U)
  monotone' U V h := st.e_le_iff.1 (by
    rw [st.e_lift (st.exists_pi U), st.e_lift (st.exists_pi V)]
    exact PP.Sub.pi_mono fun _ => h)

private theorem e_extend {ι : Type} [Fintype ι] (U : M.Sub ι) :
    st.e ι (st.extend ι U) = PP.Sub.pi fun _ : n => U :=
  st.e_lift (st.exists_pi U)

private def transportApp (φ : M.toPP.Hom M.toPP) (ι : Type) [Fintype ι] (S : N.Sub ι) : N.Sub ι :=
  st.lift (φ.app _ (st.e ι S))

omit [Nonempty n] in
private theorem e_transportApp (φ : M.toPP.Hom M.toPP) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι (st.transportApp φ ι S) = φ.app _ (st.e ι S) :=
  st.e_lift (st.exists_hom φ S)

private def transport (φ : M.toPP.Hom M.toPP) : N.toPP.Hom N.toPP where
  app ι _ :=
    { toFun := st.transportApp φ ι
      map_sup' := fun S T => st.e_injective (by simp only [map_sup, e_transportApp])
      map_inf' := fun S T => st.e_injective (by simp only [map_inf, e_transportApp])
      map_top' := st.e_injective (by simp only [map_top, e_transportApp])
      map_bot' := st.e_injective (by simp only [map_bot, e_transportApp]) }
  app_map t S := st.e_injective (by
    show st.e _ (st.transportApp φ _ (S.map t)) = st.e _ ((st.transportApp φ _ S).map t)
    simp only [st.map, e_transportApp, φ.app_map])
  app_comap t S := st.e_injective (by
    show st.e _ (st.transportApp φ _ (S.comap t)) = st.e _ ((st.transportApp φ _ S).comap t)
    simp only [st.comap, e_transportApp, φ.app_comap])

private theorem e_transport (φ : M.toPP.Hom M.toPP) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι ((st.transport φ).app ι S) = φ.app _ (st.e ι S) :=
  st.e_transportApp φ S

private def action {G : Type} [Group G] (a : PP.Act G M.toPP)
    (hlg : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteLengthSystem.lg ((a.hom g).app ι S) = FiniteLengthSystem.lg S) : FiniteLengthSystem.Act G N where
  hom g := st.transport (a.hom g)
  one ι _ S := st.e_injective (by rw [e_transport, a.one])
  mul g h ι _ S := st.e_injective (by simp only [e_transport, a.mul])
  lg g ι _ S := mul_left_cancel₀ (card_cast_ne_zero (n := n)) (by rw [← st.lg, ← st.lg, e_transport, hlg])

private theorem length_extend {ι : Type} [Fintype ι] (U : M.Sub ι) : FiniteLengthSystem.lg (st.extend ι U) = FiniteLengthSystem.lg U := by
  refine mul_left_cancel₀ (card_cast_ne_zero (n := n)) ?_
  rw [← st.lg, e_extend, FiniteLengthSystem.length_pi₂]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem extend_top {ι : Type} [Fintype ι] : st.extend ι ⊤ = ⊤ :=
  st.e_injective (by rw [e_extend, PP.Sub.pi_top, map_top])

private theorem extend_inf {ι : Type} [Fintype ι] (U V : M.Sub ι) :
    st.extend ι (U ⊓ V) = st.extend ι U ⊓ st.extend ι V :=
  st.e_injective (by rw [map_inf (st.e ι), e_extend, e_extend, e_extend]; exact PP.Sub.pi_inf (fun _ => U) fun _ => V)

private theorem e_pi_extend {κ : Type} [Fintype κ] (U : κ → M.Sub Unit) :
    st.e (Unit × κ) (PP.Sub.pi fun i => st.extend Unit (U i)) = PP.Sub.pi fun _ : n => PP.Sub.pi U := by
  rw [PP.Sub.pi_eq, map_finset_inf]
  simp only [Function.comp_def, st.comap, st.e_extend, regular_selection₂]
  refine PP.Sub.ext fun x => ?_
  simp only [PP.Sub.coe_finsetInf, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    PP.Sub.mem_comap_selection_iff, PP.Sub.mem_pi, Function.comp_apply]
  exact forall_comm

private theorem length_iSup_col_eq_regular {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ 𝔽) (U : κ → M.Sub Unit) :
    (Fintype.card n : ℝ) * FiniteLengthSystem.lg (⨆ i, PP.Sub.col (fun r => v r i) (st.extend Unit (U i))) =
      FiniteLengthSystem.lg (⨆ p : κ × n, PP.Sub.col (fun r => regular b v r p) (U p.1)) := by
  rw [FiniteLengthSystem.iSup_col, ← st.lg, st.map, st.e_pi_extend]
  exact congrArg FiniteLengthSystem.lg (ScalarExt.pi_map_regularRepMatrix b v U)

private theorem carrier (A : LeveledPartitionPartyModel ℚ) (st : IsStablePart b A.M N) :
    A.Carrier N (st.extend Unit) (st.action A.act A.act_length) where
  lg := st.length_extend
  top := st.extend_top
  act g S := st.e_injective (by
    show st.e _ ((st.transport (A.act.hom g)).app Unit (st.extend Unit S)) = _
    rw [e_transport, e_extend, e_extend, PP.Hom.app_pi])
  pair _ _ _ _ a a' := by
    rw [← extend_inf, FiniteLengthSystem.val_eq_length, FiniteLengthSystem.val_eq_length, length_extend]
  power := fun {_} c {_ _} _ _ v x a hx => mul_left_cancel₀ (card_cast_ne_zero (n := n)) (by
    rw [st.length_iSup_col_eq_regular, st.length_iSup_col_eq_regular]
    exact A.power c (regular b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j)

end IsStablePart
end Stable

theorem existsPartitionModelExtensionParty_holds : ExistsPartitionModelExtensionParty := by
  intro stable A 𝔽 _ _ ω
  let b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽 := Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) 𝔽 ω
  have : Nonempty (Fin (finrank ℚ 𝔽)) := b.index_nonempty
  obtain ⟨N, ⟨st⟩⟩ := stable 𝔽 _ b A.M
  exact ⟨{ b := b
           b_eq := fun j => Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) 𝔽 ω j
           B := (IsStablePart.carrier A st).model
           st := st
           act := fun g _ _ S => st.e_transport (A.act.hom g) S
           ext := st.extend
           e_ext := fun _ _ U => st.e_extend U
           step := fun _ _ => rfl }⟩

end AbcNumberFields.DegreeFree
