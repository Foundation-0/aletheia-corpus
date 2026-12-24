/- Reading edition
Builds the block-diagonal embedding of two g×g matrices into size 2g as an algebra map,
proving entry, transpose, map and multiplication rules, compatibility with the standard
symplectic form, and a symplectic group homomorphism.
-/

import P.Siegel.S.SiegelPeriodComparisonStatements
set_option autoImplicit false

noncomputable section
namespace Siegel2.IsKeyConsistent
open Matrix Complex Filter Topology Metric Siegel2.uniformHeightOrSubspace
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev copyIndexMap (j : Bool) : hNLeMul3 g → hNLeMul3 (g + g) := Sum.map (copyIndex j) (copyIndex j)
theorem finSumFinEquiv_symm_copyIndex (j : Bool) (a : Fin g) : finSumFinEquiv.symm (copyIndex j a) = cond j (.inr a) (.inl a) := Equiv.symm_apply_apply _ _
theorem e2_spliceInputs (j : Bool) (p : hNLeMul3 g) : e2 g (copyIndexMap j p) = cond j (.inr p) (.inl p) := by
  cases j <;> cases p <;> simp [e2, finSumFinEquiv_symm_copyIndex]
theorem copyIndex_inj {i j : Bool} {a b : Fin g} : copyIndex i a = copyIndex j b ↔ i = j ∧ a = b := by
  rw [copyIndex, copyIndex, Equiv.apply_eq_iff_eq]; cases i <;> cases j <;> simp
theorem exists_spliceInputs_eq (x : hNLeMul3 (g + g)) : ∃ j p, x = copyIndexMap j p := by
  rcases h : e2 g x with p | p
  exacts [⟨false, p, (e2 g).injective (h.trans (e2_spliceInputs false p).symm)⟩, ⟨true, p, (e2 g).injective (h.trans (e2_spliceInputs true p).symm)⟩]
section
variable {R : Type} [CommRing R]
theorem blockDiag_apply_splice (a : Bool → MatrixFamily g R) (i j : Bool) (p q : hNLeMul3 g) : blockDiagPair a (copyIndexMap i p) (copyIndexMap j q) = if i = j then a j p q else 0 := by
  rw [blockDiagPair, submatrix_apply, e2_spliceInputs, e2_spliceInputs]; cases i <;> cases j <;> simp
theorem ext_splice {A B : MatrixFamily (g + g) R} (h : ∀ i j p q, A (copyIndexMap i p) (copyIndexMap j q) = B (copyIndexMap i p) (copyIndexMap j q)) : A = B := by
  ext x y
  obtain ⟨i, p, rfl⟩ := exists_spliceInputs_eq x
  obtain ⟨j, q, rfl⟩ := exists_spliceInputs_eq y
  exact h i j p q
def blockDiagAlgHom (g : ℕ) (R : Type) [CommRing R] : (Bool → MatrixFamily g R) →ₐ[R] MatrixFamily (g + g) R := .ofLinearMap
  { toFun := blockDiagPair
    map_add' := fun a b => ext_splice fun i j p q => by simp only [Matrix.add_apply, blockDiag_apply_splice]; split_ifs <;> simp
    map_smul' := fun c a => ext_splice fun i j p q => by simp only [Matrix.smul_apply, blockDiag_apply_splice]; split_ifs <;> simp }
  (by simp [blockDiagPair]) fun a b => by simp [blockDiagPair, fromBlocks_multiply]
theorem blockDiag_transpose (a : Bool → MatrixFamily g R) : (blockDiagPair a)ᵀ = blockDiagPair fun j => (a j)ᵀ := by simp [blockDiagPair, fromBlocks_transpose]
theorem blockDiag_J : blockDiagPair (fun _ => J (Fin g) R) = J (Fin (g + g)) R := ext_splice fun i j p q => by
  rw [blockDiag_apply_splice]; cases p <;> cases q <;> by_cases h : i = j <;> simp [J, Matrix.one_apply, copyIndex_inj, h]
theorem blockDiag_map {R' : Type} [CommRing R'] (f : R → R') (h : f 0 = 0) (a : Bool → MatrixFamily g R) :
    (blockDiagPair a).map f = blockDiagPair fun j => (a j).map f := ext_splice fun i j p q => by
  simp only [Matrix.map_apply, blockDiag_apply_splice]; split_ifs <;> simp [h]
theorem blockDiag_mul (a b : Bool → MatrixFamily g R) : blockDiagPair a * blockDiagPair b = blockDiagPair fun j => a j * b j := ((blockDiagAlgHom g R).map_mul a b).symm
end
def blockDiagSympHom (g : ℕ) : (Bool → SubFamily g) →* SubFamily (g + g) where
  toFun γ := ⟨blockDiagPair fun j => (γ j).1, SymplecticGroup.mem_iff.2 (by
    rw [← blockDiag_J, blockDiag_transpose, blockDiag_mul, blockDiag_mul]; exact congrArg blockDiagPair (funext fun j => SymplecticGroup.mem_iff.1 (γ j).2))⟩
  map_one' := Subtype.ext (blockDiagAlgHom g ℤ).map_one
  map_mul' γ δ := Subtype.ext (blockDiag_mul (fun j => (γ j).1) fun j => (δ j).1).symm

theorem blockDiag_package : BlockDiagonalSymplecticEmbedding := fun g => ⟨fun R _ => ⟨blockDiagAlgHom g R, fun _ => rfl, blockDiag_transpose, blockDiag_J, blockDiag_apply_splice⟩, exists_spliceInputs_eq, blockDiagSympHom g, fun _ => rfl⟩

def symmetrizeMap (g : ℕ) : Point3 g →ₗ[ℂ] CoordinateFamily g where
  toFun := sym
  map_add' v w := by ext i j; simp only [sym, of_apply, Matrix.add_apply]; split_ifs <;> rfl
  map_smul' c w := by ext i j; simp only [sym, of_apply, Matrix.smul_apply]; split_ifs <;> rfl
theorem sym_of_isSymm {τ : CoordinateFamily g} (h : τ.IsSymm) : sym (upperTriangularCoords τ) = τ := by
  ext i j; simp only [sym, of_apply, upperTriangularCoords]; split_ifs; exacts [rfl, h.apply i j]
theorem fromBlocks_posDef {A B : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef) (hB : B.PosDef) : (fromBlocks A 0 0 B).PosDef := by
  refine .of_dotProduct_mulVec_pos (hA.1.fromBlocks (by simp) hB.1) fun x hx => ?_
  have a := hA.posSemidef.dotProduct_mulVec_nonneg (x ∘ .inl)
  have b := hB.posSemidef.dotProduct_mulVec_nonneg (x ∘ .inr)
  rw [star_trivial, fromBlocks_mulVec, dotProduct_block, zero_mulVec, zero_mulVec, add_zero, zero_add]
  by_cases h : x ∘ .inl = 0
  · exact add_pos_of_nonneg_of_pos a (hB.dotProduct_mulVec_pos fun h' => hx (funext (Sum.rec (congrFun h) (congrFun h'))))
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h) b

theorem doubling_compatibility_assembly : SiegelProductReduction := by
  intro l1 hSum8 hAux _ g
  have hSumSpec := fun {g} v => ((hSum8 g).2.1 v).2
  have sd : ∀ v : Bool → Point3 g, sym (blockDiagPoint v) = _ := fun v => sym_of_isSymm (((hSumSpec _).fromBlocks (by simp) (hSumSpec _)).submatrix _)
  have hs : ∀ v : Bool → Point3 g, (∀ j, v j ∈ heightSubmodule g) → blockDiagPoint v ∈ heightSubmodule (g + g) := fun v h => ⟨hSumSpec _, by
    have := (fromBlocks_posDef (h false).2 (h true).2).submatrix finSumFinEquiv.symm.injective
    rw [sd, ← submatrix_map, fromBlocks_map]
    simpa using this⟩
  have hMapPair : ∀ v : Bool → Point3 g, (∀ j, v j ∈ heightSubmodule g) → imagPartMatrix (blockDiagPoint v) = blockDiagPair fun j => imagPartMatrix (v j) := fun v h => by
    refine ((((l1 _).1 _ (hs v h)).2.2.2.2 _).1 ?_).symm
    have c := fun j => (((l1 _).1 _ (h j)).2.2.2.2 (imagPartMatrix (v j))).2 rfl
    unfold isComplexStructureAt at c
    have e : fromRows (sym (blockDiagPoint v)) (1 : CoordinateFamily (g + g)) = (fromBlocks (fromRows (sym (v false)) (1 : CoordinateFamily g)) 0 0
        (fromRows (sym (v true)) (1 : CoordinateFamily g))).submatrix (e2 g) finSumFinEquiv.symm := by
      ext x y
      obtain ⟨i, p, rfl⟩ := exists_spliceInputs_eq x
      rw [submatrix_apply, e2_spliceInputs, sd, ← submatrix_one_equiv finSumFinEquiv.symm, ← fromBlocks_one]
      cases i <;> cases p <;> simp only [Sum.map_inl, Sum.map_inr, fromRows_apply_inl, fromRows_apply_inr, submatrix_apply,
        finSumFinEquiv_symm_copyIndex] <;> rcases finSumFinEquiv.symm y with _ | _ <;> rfl
    rw [isComplexStructureAt, e, blockDiag_map _ ofReal_zero, blockDiagPair, submatrix_mul_equiv, fromBlocks_multiply, c, c]
    ext x y
    simp only [submatrix_apply, Matrix.smul_apply]
    rcases e2 g x with _ | _ <;> rcases finSumFinEquiv.symm y with _ | _ <;> simp
  refine ⟨fun j => ⟨LinearMap.toContinuousLinearMap
      { toFun := blockComponent3 j
        map_add' := fun v w => congrArg (fun τ : CoordinateFamily (g + g) => upperTriangularCoords (τ.submatrix (copyIndex j) (copyIndex j))) ((symmetrizeMap _).map_add v w)
        map_smul' := fun v w => congrArg (fun τ : CoordinateFamily (g + g) => upperTriangularCoords (τ.submatrix (copyIndex j) (copyIndex j))) ((symmetrizeMap _).map_smul v w) },
      fun _ => rfl⟩, ⟨LinearMap.toContinuousLinearMap
      { toFun := blockDiagPoint
        map_add' := fun v w => funext fun p => ?_
        map_smul' := fun v w => funext fun p => ?_ }, fun _ => rfl⟩, fun j v h => ⟨hSumSpec _, ?_⟩,
    fun v => ⟨fun j => ?_, fun h => ⟨hs v h, hMapPair v h, fun γ δ e => ?_, fun κ v' h' e j x => ?_⟩⟩⟩
  · have a : ∀ a b : Point3 g, sym (a + b) = sym a + sym b := (symmetrizeMap g).map_add
    simp only [blockDiagPoint, upperTriangularCoords, submatrix_apply, Pi.add_apply, a]
    rcases finSumFinEquiv.symm p.1.1 with _ | _ <;> rcases finSumFinEquiv.symm p.1.2 with _ | _ <;> simp
  · have a : ∀ b : Point3 g, sym (v • b) = v • sym b := (symmetrizeMap g).map_smul v
    simp only [blockDiagPoint, upperTriangularCoords, submatrix_apply, Pi.smul_apply, a]
    rcases finSumFinEquiv.symm p.1.1 with _ | _ <;> rcases finSumFinEquiv.symm p.1.2 with _ | _ <;> simp
  · rw [blockComponent3, sym_of_isSymm ((hSumSpec v).submatrix _)]
    exact h.2.submatrix fun a b e => (copyIndex_inj.1 e).2
  · rw [blockComponent3, sd, ← ((hSum8 g).2.1 (v j)).1]
    congr 1; ext a b; cases j <;> simp [finSumFinEquiv_symm_copyIndex]
  · obtain rfl : γ = blockDiagSympHom g δ := Subtype.ext e
    have a := fun j => ((hSum8 g).2.2.2 (δ j) _ (h j)).2.1
    have s : ∀ δ, repMatrix ℝ (blockDiagSympHom g δ) = blockDiagPair fun j => repMatrix ℝ (δ j) := fun δ => blockDiag_map Int.cast Int.cast_zero fun j => (δ j).1
    rw [← ((hSum8 _).2.1 (act5 _ _)).1, (l1 _).2.1 ((hSum8 _).2.2.2 _ _ (hs v h)).2.1 (hs _ a) ?_, ((hSum8 _).2.1 _).1]
    refine (((hAux _).2.2 _).2 _ (hs v h)).trans (Eq.trans ?_ (hMapPair _ a).symm)
    rw [conjAction3, ← map_inv, s, s, hMapPair v h, blockDiag_mul, blockDiag_mul]
    exact congrArg blockDiagPair (funext fun j => (((hAux _).2.2 _).2 _ (h j)).symm)
  · have q : ∀ v : Bool → Point3 g, (∀ j, v j ∈ heightSubmodule g) → ∀ x y, (Sum.elim x y ∘ e2 g) ⬝ᵥ extendModuli (sym (blockDiagPoint v)) *ᵥ (Sum.elim x y ∘ e2 g) =
        x ⬝ᵥ extendModuli (sym (v false)) *ᵥ x + y ⬝ᵥ extendModuli (sym (v true)) *ᵥ y := fun v h x y => by
      rw [show extendModuli (sym (blockDiagPoint v)) = blockDiagPair fun j => extendModuli (sym (v j)) from (congrArg₂ (fun a b => -(a * b)) blockDiag_J.symm (hMapPair v h)).trans
        ((congrArg _ (blockDiag_mul _ _)).trans (map_neg (blockDiagAlgHom g ℝ) fun j => J (Fin g) ℝ * imagPartMatrix (v j)).symm), blockDiagPair, submatrix_mulVec_equiv,
        comp_equiv_dotProduct_comp_equiv]
      simp [Function.comp_assoc, fromBlocks_mulVec]
    cases j
    · simpa [q v h, q v' h'] using e (Sum.elim x 0 ∘ e2 g)
    · simpa [q v h, q v' h'] using e (Sum.elim 0 x ∘ e2 g)

theorem model_pair_construction_holds : ModelPairConstruction := by
  intro hSum8 _ hDecomp g d e _ _ h S Γ H U
  obtain ⟨hProj, ⟨ι, hι⟩, -, b⟩ := hDecomp g
  choose π hπ using hProj
  have inj : Function.Injective (blockDiagSympHom g) := fun γ δ e => funext fun j => Subtype.ext (Matrix.ext fun p q => by
    simpa [blockDiagSympHom, blockDiag_apply_splice] using congrArg (fun a : SubFamily (g + g) => a.1 (copyIndexMap j p) (copyIndexMap j q)) e)
  let E := (Subgroup.pi Set.univ Γ).equivMapOfInjective (blockDiagSympHom g) inj
  have hMemHeight : ∀ {p : ParameterFiberPair (g + g) d e} {v : Bool → Point3 g}, (∀ j, (p.1, (v j, p.2.2)) ∈ S j) → ∀ j, v j ∈ heightSubmodule g :=
    fun a j => (H j).2 _ (a j)
  refine ⟨_, fun j => (Pi.evalMonoidHom _ j).comp ((Subgroup.subtype _).comp E.symm.toMonoidHom),
    ⟨(H false).1.ne, fun p ⟨v, a, c⟩ => ⟨((H false).1.mem _ (c false)).1, fun γ _ => ((hSum8 _).2.2.2 γ _ (a ▸ ((b v).2 (hMemHeight c)).1)).1⟩,
      ?_, fun sigmaPair h0 => ?_, fun p ⟨v, a, c⟩ => ?_⟩, fun γ => congrArg (·.1.1) (E.apply_symm_apply γ).symm,
    fun j γ => (E.symm γ).2 j trivial, fun δ a => ⟨E ⟨δ, fun j _ => a j⟩, fun j => congrArg (·.1 j) (E.symm_apply_apply _)⟩⟩
  · rintro _ ⟨δ, a, rfl⟩ p ⟨v, c, c'⟩
    exact ⟨_, (congrArg _ c).trans (((b v).2 (hMemHeight c')).2.2.1 _ δ rfl), fun j => (H j).1.exists_stabilize_of_monotone _ (a j trivial) _ (c' j)⟩
  · choose r hRadiusPos8 B hBOne hMonoParams hInitialBound3 using fun j => (H j).1.loc sigmaPair h0
    have hContAt : ∀ j, ∀ σ ∈ B j, ContinuousAt (fun w => (σ w).2) sigmaPair := fun j σ a =>
      ((hMonoParams j σ a).1 sigmaPair (mem_ball_self (hRadiusPos8 j))).continuousAt.snd
    have hEventuallyBall : ∀ᶠ w in 𝓝 sigmaPair, ∀ j, w ∈ ball sigmaPair (r j) := eventually_all.2 fun j => ball_mem_nhds _ (hRadiusPos8 j)
    have fin := Set.Finite.pi' hBOne
    have ev : ∀ᶠ w in 𝓝 sigmaPair, ∀ σ ∈ {σ : Bool → _ | ∀ j, σ j ∈ B j}, ∀ j,
        ((σ j w).2 = (σ false w).2 ↔ (σ j sigmaPair).2 = (σ false sigmaPair).2) :=
      (eventually_all_finite fin).2 fun σ a => eventually_all.2 fun j => by
        by_cases c : (σ j sigmaPair).2 = (σ false sigmaPair).2
        · obtain ⟨W, hWNhds, hWSub⟩ := U (sigmaPair, (σ false sigmaPair).2) h0
          filter_upwards [hEventuallyBall, (continuousAt_id.prodMk (hContAt _ _ (a false))).preimage_mem_nhds hWNhds,
            (continuousAt_id.prodMk (hContAt _ _ (a j))).preimage_mem_nhds (c ▸ hWNhds)] with w x y z
          exact iff_of_true (Prod.ext_iff.1 (hWSub ⟨z, j, _, (hMonoParams j _ (a j)).2 w (x j)⟩
            ⟨y, false, _, (hMonoParams _ _ (a false)).2 w (x false)⟩ rfl)).2 c
        · exact (((hContAt _ _ (a j)).ne_iff_eventually_ne (hContAt _ _ (a false))).1 c).mono fun w x => iff_of_false x c
    obtain ⟨s, s0, hs⟩ := Metric.mem_nhds_iff.1 (hEventuallyBall.and ev)
    refine ⟨s, s0, _, (fin.inter_of_left {σ | ∀ j, (σ j sigmaPair).2 = (σ false sigmaPair).2}).image
      fun σ w => (ι fun j => (σ j w).1, (σ false w).2), ?_, fun p ⟨v, a, c⟩ x => ?_⟩
    · rintro _ ⟨σ, ⟨a, c⟩, rfl⟩
      have hEtaleSpec := fun j w x => (hMonoParams j _ (a j)).1 w ((hs x).1 j)
      refine ⟨fun w x => ((ι.analyticAt _).comp (AnalyticAt.pi fun j => analyticAt_fst.comp (hEtaleSpec j w x))).prod
        (analyticAt_snd.comp (hEtaleSpec false w x)), fun w x => ⟨_, hι _, fun j => ?_⟩⟩
      have := (hMonoParams j _ (a j)).2 w ((hs x).1 j)
      rwa [← Prod.mk.eta (p := σ j w), ((hs x).2 σ a j).2 (c j)] at this
    · choose δ d1 σ d2 d3 using fun j => hInitialBound3 j _ (c j) ((hs x).1 j)
      have u := fun j => congrArg Prod.snd (d3 j)
      refine ⟨blockDiagSympHom g δ, ⟨δ, fun j _ => d1 j, rfl⟩, _, ⟨σ, ⟨d2, fun j => ((hs x).2 σ d2 j).1 ((u j).symm.trans (u false))⟩, rfl⟩,
        Prod.ext (a.trans ?_) (u false)⟩
      refine Eq.trans (congrArg blockDiagPoint (funext fun j => congrArg Prod.fst (d3 j))) (Eq.trans ?_ (congrArg (act5 _) (hι _).symm))
      exact (((b _).2 fun j => (H j).2 _ ((hMonoParams j _ (d2 j)).2 _ ((hs x).1 j))).2.2.1 _ δ rfl).symm
  · choose W hWNhds hWSub using fun j => (H j).1.inj _ (c j)
    have hProjEq : ∀ {p : ParameterFiberPair (g + g) d e} {v}, p.2.1 = blockDiagPoint v → ∀ j, π j p.2.1 = v j := fun {p v} a j => by rw [hπ, a, (b v).1]
    refine ⟨{q | ∀ j, (q.1, (π j q.2.1, q.2.2)) ∈ W j}, eventually_all.2 fun j => ContinuousAt.preimage_mem_nhds
      (f := fun q : ParameterFiberPair (g + g) d e => (q.1, (π j q.2.1, q.2.2))) (by fun_prop) (by rw [hProjEq a]; exact hWNhds j), ?_⟩
    rintro q ⟨⟨x, x1, hXBound⟩, hQSpec⟩ q' ⟨⟨y, hOneLeY, y2⟩, hQPrimeSpec⟩ e
    have u := fun j => hWSub j ⟨hXBound j, hProjEq x1 j ▸ hQSpec j⟩ ⟨y2 j, hProjEq hOneLeY j ▸ hQPrimeSpec j⟩ e
    exact Prod.ext e (Prod.ext (x1.trans ((congrArg blockDiagPoint (funext fun j => congrArg (·.2.1) (u j))).trans hOneLeY.symm))
      (congrArg (·.2.2) (u false)))

end Siegel2.IsKeyConsistent
