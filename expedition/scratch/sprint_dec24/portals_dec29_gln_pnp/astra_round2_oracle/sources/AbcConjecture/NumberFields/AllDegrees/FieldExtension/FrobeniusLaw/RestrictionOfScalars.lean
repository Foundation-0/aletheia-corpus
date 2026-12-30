import AbcConjecture.Foundations.Places.Reduction.Defs
import AbcConjecture.Foundations.Places.ReductionModPrime.Transport

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations

section Tower
variable {K K' W : Type} [Field K] [Field K'] [Algebra K K'] [AddCommGroup W] [Module K' W] [Module K W]
  [IsScalarTower K K' W] {ι κ : Type}

theorem act_algebraMap [Fintype ι] (t : Matrix κ ι K) (x : ι → W) :
    act W (t.map (algebraMap K K')) x = act W t x := by
  funext k
  simp only [act_apply, Matrix.map_apply, algebraMap_smul]

theorem restrictScalars_map_act [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (ι → W)) :
    (B.map (act W (t.map (algebraMap K K')))).restrictScalars K = (B.restrictScalars K).map (act W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_map, act_algebraMap]

theorem restrictScalars_comap_act [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (κ → W)) :
    (B.comap (act W (t.map (algebraMap K K')))).restrictScalars K = (B.restrictScalars K).comap (act W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, act_algebraMap]

theorem restrictScalars_comap_funLeft (f : κ → ι) (B : Submodule K' (κ → W)) :
    (B.comap (LinearMap.funLeft K' W f)).restrictScalars K =
      (B.restrictScalars K).comap (LinearMap.funLeft K W f) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap]
  exact Iff.rfl
end Tower

theorem castMatrix_map_algebraMap {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type} (t : Matrix κ ι ℤ) :
    (intCastMatrix₂ K t).map (algebraMap K K') = intCastMatrix₂ K' t := by
  ext k i
  simp

section Restrict
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] (M : FiniteLengthSystem.{0} K')

@[reducible] def restrictModule : Module K M.W := Module.compHom M.W (algebraMap K K')

attribute [local instance 10] restrictModule

theorem restrictTower : IsScalarTower K K' M.W := IsScalarTower.of_algebraMap_smul fun _ _ => rfl

attribute [local instance] restrictTower

def restrictD (ι : Type) : Set (Submodule K (ι → M.W)) := {A | ∃ B ∈ M.D ι, B.restrictScalars K = A}

theorem isDefinableSystem_restrict : IsPositivePrimitiveSystem K M.W (restrictD K M) where
  bot_mem ι _ := ⟨⊥, M.bot_mem ι, by simp⟩
  inf_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊓ B, M.inf_mem hA hB, Submodule.restrictScalars_inf K A B⟩
  sup_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊔ B, M.sup_mem hA hB, Submodule.restrictScalars_sup K A B⟩
  map_mem t := by
    rintro A ⟨B, hB, rfl⟩
    exact ⟨_, M.map_mem (t.map (algebraMap K K')) hB, restrictScalars_map_act t B⟩
  comap_mem t := by
    rintro B ⟨C, hC, rfl⟩
    exact ⟨_, M.comap_mem (t.map (algebraMap K K')) hC, restrictScalars_comap_act t C⟩

def restrictScalarsSystem : PP.{0} K := PP.of M.W (restrictD K M) (isDefinableSystem_restrict K M)

theorem restrictScalarsSystem_mem {ι : Type} {A : Submodule K (ι → M.W)} (h : A ∈ (restrictScalarsSystem K M).D ι) :
    ∃ B ∈ M.D ι, B.restrictScalars K = A := h

def restrictIso (ι : Type) [Fintype ι] : M.Sub ι ≃o (restrictScalarsSystem K M).Sub ι where
  toFun B := ⟨B.1.restrictScalars K, B.1, B.2, rfl⟩
  invFun A := ⟨(restrictScalarsSystem_mem K M A.2).choose, (restrictScalarsSystem_mem K M A.2).choose_spec.1⟩
  left_inv B := Subtype.ext <| Submodule.restrictScalars_injective K _ _
    (show ∃ C ∈ M.D ι, C.restrictScalars K = B.1.restrictScalars K from ⟨B.1, B.2, rfl⟩).choose_spec.2
  right_inv A := Subtype.ext (restrictScalarsSystem_mem K M A.2).choose_spec.2
  map_rel_iff' := Iff.rfl

variable {K M} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem restrictIso_map (t : Matrix κ ι K) (B : M.Sub ι) :
    restrictIso K M κ (B.map (t.map (algebraMap K K'))) = (restrictIso K M ι B).map t :=
  Subtype.ext (restrictScalars_map_act t B.1)

theorem restrictIso_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    restrictIso K M ι (B.comap (t.map (algebraMap K K'))) = (restrictIso K M κ B).comap t :=
  Subtype.ext (restrictScalars_comap_act t B.1)

theorem restrictIso_symm_map (t : Matrix κ ι K) (A : (restrictScalarsSystem K M).Sub ι) :
    (restrictIso K M κ).symm (A.map t) = ((restrictIso K M ι).symm A).map (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, restrictIso_map, OrderIso.apply_symm_apply]

theorem restrictIso_symm_comap (t : Matrix κ ι K) (A : (restrictScalarsSystem K M).Sub κ) :
    (restrictIso K M ι).symm (A.comap t) = ((restrictIso K M κ).symm A).comap (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, restrictIso_comap, OrderIso.apply_symm_apply]

theorem restrictIso_oplus (B : M.Sub ι) (C : M.Sub κ) :
    restrictIso K M (ι ⊕ κ) (B.oplus C) = (restrictIso K M ι B).oplus (restrictIso K M κ C) :=
  Subtype.ext <| by
    show (AbcFoundations.oplus B.1 C.1).restrictScalars K = AbcFoundations.oplus (B.1.restrictScalars K) (C.1.restrictScalars K)
    simp only [AbcFoundations.oplus, Submodule.restrictScalars_inf, restrictScalars_comap_funLeft]

theorem restrictIso_pi {J : Type} [Fintype J] (B : J → M.Sub ι) :
    restrictIso K M (ι × J) (PP.Sub.pi B) = PP.Sub.pi fun j => restrictIso K M ι (B j) :=
  Subtype.ext <| by
    show (⨅ j, (B j).1.comap (LinearMap.funLeft K' M.W fun i => (i, j))).restrictScalars K =
      ⨅ j, ((B j).1.restrictScalars K).comap (LinearMap.funLeft K M.W fun i => (i, j))
    simp only [Submodule.restrictScalars_iInf, restrictScalars_comap_funLeft]

variable (K M) in
abbrev restrictRel {ι : Type} [Fintype ι] (A B : (restrictScalarsSystem K M).Sub ι) : ℝ≥0∞ :=
  M.rel ((restrictIso K M ι).symm A) ((restrictIso K M ι).symm B)

variable (K M) in
theorem isPreLen_restrict : IsPreLen (restrictScalarsSystem K M) (restrictRel K M) where
  rel_of_le h := M.rel_of_le ((restrictIso K M _).symm.monotone h)
  rel_inf A B := by simp only [restrictRel, map_inf, M.rel_inf]
  rel_add h h' := M.rel_add ((restrictIso K M _).symm.monotone h) ((restrictIso K M _).symm.monotone h')
  rel_map t A B := by
    simp only [restrictRel, map_sup, restrictIso_symm_map, restrictIso_symm_comap]
    exact M.rel_map _ _ _

variable (K M) in
theorem isFLen_restrict : IsFLen (PreLen.of (restrictScalarsSystem K M) (restrictRel K M) (isPreLen_restrict K M)) where
  strict h := (restrictIso K M _).symm.le_iff_le.1 (M.strict h)
  complete :=
    ⟨fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.up (fun n => (restrictIso K M _).symm (A n))
        ((restrictIso K M _).symm.monotone.comp hA) h
      exact ⟨restrictIso K M _ B, fun n => by simpa [restrictRel] using le n, by simpa [restrictRel] using lim⟩,
    fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.down (fun n => (restrictIso K M _).symm (A n))
        ((restrictIso K M _).symm.monotone.comp_antitone hA) h
      exact ⟨restrictIso K M _ B, fun n => by simpa [restrictRel] using le n, by simpa [restrictRel] using lim⟩⟩
  fin := by simpa [restrictRel] using M.fin

variable (K M) in
def restrictFLen : FiniteLengthSystem.{0} K :=
  FiniteLengthSystem.of (PreLen.of (restrictScalarsSystem K M) (restrictRel K M) (isPreLen_restrict K M)) (isFLen_restrict K M)

variable (K M) in
def restrictEquiv (ι : Type) [Fintype ι] : M.Sub ι ≃o (restrictFLen K M).Sub ι := restrictIso K M ι

theorem restrictEquiv_map (t : Matrix κ ι K) (B : M.Sub ι) :
    restrictEquiv K M κ (B.map (t.map (algebraMap K K'))) = (restrictEquiv K M ι B).map t :=
  restrictIso_map t B

theorem restrictEquiv_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    restrictEquiv K M ι (B.comap (t.map (algebraMap K K'))) = (restrictEquiv K M κ B).comap t :=
  restrictIso_comap t B

theorem restrictEquiv_symm_map (t : Matrix κ ι K) (A : (restrictFLen K M).Sub ι) :
    (restrictEquiv K M κ).symm (A.map t) = ((restrictEquiv K M ι).symm A).map (t.map (algebraMap K K')) :=
  restrictIso_symm_map t A

theorem restrictEquiv_symm_comap (t : Matrix κ ι K) (A : (restrictFLen K M).Sub κ) :
    (restrictEquiv K M ι).symm (A.comap t) = ((restrictEquiv K M κ).symm A).comap (t.map (algebraMap K K')) :=
  restrictIso_symm_comap t A

theorem restrictEquiv_oplus (B : M.Sub ι) (C : M.Sub κ) :
    restrictEquiv K M (ι ⊕ κ) (B.oplus C) = (restrictEquiv K M ι B).oplus (restrictEquiv K M κ C) :=
  restrictIso_oplus B C

theorem restrictEquiv_pi {J : Type} [Fintype J] (B : J → M.Sub ι) :
    restrictEquiv K M (ι × J) (PP.Sub.pi B) = PP.Sub.pi fun j => restrictEquiv K M ι (B j) :=
  restrictIso_pi B

theorem length_restrict₂ (A : (restrictFLen K M).Sub ι) :
    FiniteLengthSystem.lg (M := restrictFLen K M) A = FiniteLengthSystem.lg ((restrictEquiv K M ι).symm A) := by
  show (M.rel ((restrictIso K M ι).symm A) ((restrictIso K M ι).symm ⊥)).toReal = _
  rw [map_bot]
  rfl

theorem length_restrictEquiv (B : M.Sub ι) : FiniteLengthSystem.lg (M := restrictFLen K M) (restrictEquiv K M ι B) = FiniteLengthSystem.lg B := by
  rw [length_restrict₂, OrderIso.symm_apply_apply]

theorem iSup_col_restrictEquiv {ρ : Type} [Fintype ρ] (v : Matrix ρ κ K) (U : κ → M.Sub Unit) :
    (⨆ i, PP.Sub.col (fun r => v r i) (restrictEquiv K M Unit (U i)) : (restrictFLen K M).Sub ρ) =
      restrictEquiv K M ρ (⨆ i, PP.Sub.col (fun r => v.map (algebraMap K K') r i) (U i)) := by
  rw [FiniteLengthSystem.iSup_col (M := restrictFLen K M) v fun i => restrictEquiv K M Unit (U i),
    FiniteLengthSystem.iSup_col (M := M) (v.map (algebraMap K K')) U, ← restrictEquiv_pi, ← restrictEquiv_map]
  rfl

def restrictAct {G : Type} [Group G] (a : FiniteLengthSystem.Act G M) : FiniteLengthSystem.Act G (restrictFLen K M) where
  hom g :=
    { app ι _ :=
        { toFun A := restrictEquiv K M ι ((a.hom g).app ι ((restrictEquiv K M ι).symm A))
          map_sup' A B := by simp only [map_sup]
          map_inf' A B := by simp only [map_inf]
          map_top' := by simp only [map_top]
          map_bot' := by simp only [map_bot] }
      app_map t A := by
        show restrictEquiv K M _ ((a.hom g).app _ ((restrictEquiv K M _).symm (A.map t))) =
          (restrictEquiv K M _ ((a.hom g).app _ ((restrictEquiv K M _).symm A))).map t
        rw [restrictEquiv_symm_map, (a.hom g).app_map, restrictEquiv_map]
      app_comap t A := by
        show restrictEquiv K M _ ((a.hom g).app _ ((restrictEquiv K M _).symm (A.comap t))) =
          (restrictEquiv K M _ ((a.hom g).app _ ((restrictEquiv K M _).symm A))).comap t
        rw [restrictEquiv_symm_comap, (a.hom g).app_comap, restrictEquiv_comap] }
  one ι _ A := by
    show restrictEquiv K M ι ((a.hom 1).app ι ((restrictEquiv K M ι).symm A)) = A
    rw [a.one, OrderIso.apply_symm_apply]
  mul g h ι _ A := by
    show restrictEquiv K M ι ((a.hom (g * h)).app ι ((restrictEquiv K M ι).symm A)) =
      restrictEquiv K M ι ((a.hom g).app ι ((restrictEquiv K M ι).symm
        (restrictEquiv K M ι ((a.hom h).app ι ((restrictEquiv K M ι).symm A)))))
    rw [a.mul, OrderIso.symm_apply_apply]
  lg g ι _ A := by
    show FiniteLengthSystem.lg (M := restrictFLen K M) (restrictEquiv K M ι ((a.hom g).app ι ((restrictEquiv K M ι).symm A))) = _
    rw [length_restrictEquiv, a.lg, length_restrict₂]

end Restrict

section Reduction
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] {A : LeveledPartitionPartyModel ℚ} {T : Closed} {b : Bars A.M T}

theorem restrictCarrier (r : Reduction A b K') :
    r.res.Carrier (restrictFLen K r.res.M) ⟨restrictEquiv K r.res.M Unit, (restrictEquiv K r.res.M Unit).monotone⟩
      (restrictAct (⟨r.res.act, r.res.act_length⟩ : FiniteLengthSystem.Act (GG Name) r.res.M)) where
  lg := length_restrictEquiv
  top := (restrictEquiv K r.res.M Unit).map_top
  act g S := by
    show restrictEquiv K _ Unit ((r.res.act.hom g).app Unit ((restrictEquiv K _ Unit).symm (restrictEquiv K _ Unit S))) = _
    rw [OrderIso.symm_apply_apply]
    rfl
  pair _ _ _ _ a a' := by
    show FiniteLengthSystem.lg (restrictEquiv K _ Unit _ ⊓ restrictEquiv K _ Unit _) = FiniteLengthSystem.lg _
    rw [← map_inf, length_restrictEquiv]
  power c _ _ _ _ v x a hx := by
    show FiniteLengthSystem.lg (M := restrictFLen K r.res.M) (⨆ i, PP.Sub.col (fun k => v k i) (restrictEquiv K _ Unit _)) =
      FiniteLengthSystem.lg (M := restrictFLen K r.res.M) (⨆ i, PP.Sub.col (fun k => v k i) (restrictEquiv K _ Unit _))
    rw [iSup_col_restrictEquiv, iSup_col_restrictEquiv, length_restrictEquiv, length_restrictEquiv]
    exact r.res.power c (v.map (algebraMap K K')) x a hx

def restrictReduction (r : Reduction A b K') : Reduction A b K where
  res := (restrictCarrier K r).model
  red {ι} _ := ⟨fun S => restrictEquiv K r.res.M ι (r.red S), fun _ _ h => (restrictEquiv K r.res.M ι).monotone (r.red.monotone h)⟩
  reduction_length S := (length_restrictEquiv _).trans (r.reduction_length S)
  red_F x a hx := congrArg (restrictEquiv K r.res.M Unit) (r.red_F x a hx)
  red_act g ι _ S := by
    show restrictEquiv K _ ι (r.red _) = restrictEquiv K _ ι ((r.res.act.hom g).app ι
      ((restrictEquiv K _ ι).symm (restrictEquiv K _ ι (r.red S))))
    rw [OrderIso.symm_apply_apply, r.red_act]
  red_oplus S S' := by
    show restrictEquiv K _ _ (r.red (S.oplus S')) = (restrictEquiv K _ _ (r.red S)).oplus (restrictEquiv K _ _ (r.red S'))
    rw [r.red_oplus, restrictEquiv_oplus]
  red_map t S := by
    obtain ⟨le, rel⟩ := r.red_map t S
    have e : (restrictEquiv K r.res.M _ (r.red S)).map (intCastMatrix₂ K t) =
        restrictEquiv K r.res.M _ ((r.red S).map (intCastMatrix₂ K' t)) := by
      rw [← restrictEquiv_map, castMatrix_map_algebraMap]
    refine ⟨?_, ?_⟩
    · show (restrictEquiv K r.res.M _ (r.red S)).map (intCastMatrix₂ K t) ≤ restrictEquiv K r.res.M _ (r.red _)
      rw [e]
      exact (restrictEquiv K r.res.M _).monotone le
    · show (restrictFLen K r.res.M).rel (restrictEquiv K r.res.M _ (r.red _))
        ((restrictEquiv K r.res.M _ (r.red S)).map (intCastMatrix₂ K t)) ≤ _
      rw [e]
      show r.res.M.rel ((restrictEquiv K r.res.M _).symm (restrictEquiv K r.res.M _ _))
        ((restrictEquiv K r.res.M _).symm (restrictEquiv K r.res.M _ _)) ≤ _
      rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
      exact rel

end Reduction

def arithReduction (A : Arith) (P : Nat.Primes) : Reduction A.toLeveledPartitionPartyModel (A.bars P) (Kbar P) where
  res := A.res P
  red := A.red P
  reduction_length := A.reduction_length P
  red_F := A.red_F P
  red_act := A.red_act P
  red_oplus := A.red_oplus P
  red_map := A.red_map P

end AbcNumberFields.DegreeFree
