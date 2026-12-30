import ZilberPink.Siegel.HeightBound.PunctureStatements
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.SiegelGenusDoubling
open Matrix Complex Filter Topology Metric SiegelZilberPink.SiegelHeightBound
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev io (j : Bool) : NN g → NN (g + g) := Sum.map (emb j) (emb j)
theorem emb_symm (j : Bool) (a : Fin g) : finSumFinEquiv.symm (emb j a) = cond j (.inr a) (.inl a) := Equiv.symm_apply_apply _ _
theorem doublingEquiv_inclusion (j : Bool) (p : NN g) : e2 g (io j p) = cond j (.inr p) (.inl p) := by
  cases j <;> cases p <;> simp [e2, emb_symm]
theorem emb_inj {i j : Bool} {a b : Fin g} : emb i a = emb j b ↔ i = j ∧ a = b := by
  rw [emb, emb, Equiv.apply_eq_iff_eq]; cases i <;> cases j <;> simp
theorem exists_eq_io (x : NN (g + g)) : ∃ j p, x = io j p := by
  rcases h : e2 g x with p | p
  exacts [⟨false, p, (e2 g).injective (h.trans (doublingEquiv_inclusion false p).symm)⟩, ⟨true, p, (e2 g).injective (h.trans (doublingEquiv_inclusion true p).symm)⟩]
section
variable {R : Type} [CommRing R]
theorem dblM_io_io (a : Bool → Mat g R) (i j : Bool) (p q : NN g) : doublingMatrix a (io i p) (io j q) = if i = j then a j p q else 0 := by
  rw [doublingMatrix, submatrix_apply, doublingEquiv_inclusion, doublingEquiv_inclusion]; cases i <;> cases j <;> simp
theorem ext_of_io_entries {A B : Mat (g + g) R} (h : ∀ i j p q, A (io i p) (io j q) = B (io i p) (io j q)) : A = B := by
  ext x y
  obtain ⟨i, p, rfl⟩ := exists_eq_io x
  obtain ⟨j, q, rfl⟩ := exists_eq_io y
  exact h i j p q
def genusDoublingAlgHom (g : ℕ) (R : Type) [CommRing R] : (Bool → Mat g R) →ₐ[R] Mat (g + g) R := .ofLinearMap
  { toFun := doublingMatrix
    map_add' := fun a b => ext_of_io_entries fun i j p q => by simp only [Matrix.add_apply, dblM_io_io]; split_ifs <;> simp
    map_smul' := fun c a => ext_of_io_entries fun i j p q => by simp only [Matrix.smul_apply, dblM_io_io]; split_ifs <;> simp }
  (by simp [doublingMatrix]) fun a b => by simp [doublingMatrix, fromBlocks_multiply]
theorem dbl_T (a : Bool → Mat g R) : (doublingMatrix a)ᵀ = doublingMatrix fun j => (a j)ᵀ := by simp [doublingMatrix, fromBlocks_transpose]
theorem dbl_J : doublingMatrix (fun _ => J (Fin g) R) = J (Fin (g + g)) R := ext_of_io_entries fun i j p q => by
  rw [dblM_io_io]; cases p <;> cases q <;> by_cases h : i = j <;> simp [J, Matrix.one_apply, emb_inj, h]
theorem dbl_map {R' : Type} [CommRing R'] (f : R → R') (h : f 0 = 0) (a : Bool → Mat g R) :
    (doublingMatrix a).map f = doublingMatrix fun j => (a j).map f := ext_of_io_entries fun i j p q => by
  simp only [Matrix.map_apply, dblM_io_io]; split_ifs <;> simp [h]
theorem dbl_mul (a b : Bool → Mat g R) : doublingMatrix a * doublingMatrix b = doublingMatrix fun j => a j * b j := ((genusDoublingAlgHom g R).map_mul a b).symm
end
def genusDoublingSymplecticHom (g : ℕ) : (Bool → Sp g) →* Sp (g + g) where
  toFun γ := ⟨doublingMatrix fun j => (γ j).1, SymplecticGroup.mem_iff.2 (by
    rw [← dbl_J, dbl_T, dbl_mul, dbl_mul]; exact congrArg doublingMatrix (funext fun j => SymplecticGroup.mem_iff.1 (γ j).2))⟩
  map_one' := Subtype.ext (genusDoublingAlgHom g ℤ).map_one
  map_mul' γ δ := Subtype.ext (dbl_mul (fun j => (γ j).1) fun j => (δ j).1).symm

theorem DB1_holds : DoublingMatrixAlgebra := fun g => ⟨fun R _ => ⟨genusDoublingAlgHom g R, fun _ => rfl, dbl_T, dbl_J, dblM_io_io⟩, exists_eq_io, genusDoublingSymplecticHom g, fun _ => rfl⟩

def symmetricMatrixLinearMap (g : ℕ) : SymmetricCoordinateSpace g →ₗ[ℂ] Pt g where
  toFun := sym
  map_add' v w := by ext i j; simp only [sym, of_apply, Matrix.add_apply]; split_ifs <;> rfl
  map_smul' c w := by ext i j; simp only [sym, of_apply, Matrix.smul_apply]; split_ifs <;> rfl
theorem sym_upperTriangleCoords_of_isSymm {τ : Pt g} (h : τ.IsSymm) : sym (upperTriangleCoords τ) = τ := by
  ext i j; simp only [sym, of_apply, upperTriangleCoords]; split_ifs; exacts [rfl, h.apply i j]
theorem blk_pos {A B : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef) (hB : B.PosDef) : (fromBlocks A 0 0 B).PosDef := by
  refine .of_dotProduct_mulVec_pos (hA.1.fromBlocks (by simp) hB.1) fun x hx => ?_
  have a := hA.posSemidef.dotProduct_mulVec_nonneg (x ∘ .inl)
  have b := hB.posSemidef.dotProduct_mulVec_nonneg (x ∘ .inr)
  rw [star_trivial, fromBlocks_mulVec, dotProduct_block, zero_mulVec, zero_mulVec, add_zero, zero_add]
  by_cases h : x ∘ .inl = 0
  · exact add_pos_of_nonneg_of_pos a (hB.dotProduct_mulVec_pos fun h' => hx (funext (Sum.rec (congrFun h) (congrFun h'))))
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h) b

theorem DB2_of_holds : DoublingSiegelSpaceOfParts := by
  intro l1 j2 j3 _ g
  have sy := fun {g} v => ((j2 g).2.1 v).2
  have sd : ∀ v : Bool → SymmetricCoordinateSpace g, sym (doublingVector v) = _ := fun v => sym_upperTriangleCoords_of_isSymm (((sy _).fromBlocks (by simp) (sy _)).submatrix _)
  have hs : ∀ v : Bool → SymmetricCoordinateSpace g, (∀ j, v j ∈ HS g) → doublingVector v ∈ HS (g + g) := fun v h => ⟨sy _, by
    have := (blk_pos (h false).2 (h true).2).submatrix finSumFinEquiv.symm.injective
    rw [sd, ← submatrix_map, fromBlocks_map]
    simpa using this⟩
  have jd : ∀ v : Bool → SymmetricCoordinateSpace g, (∀ j, v j ∈ HS g) → SiegelComplexStructureOfCoords (doublingVector v) = doublingMatrix fun j => SiegelComplexStructureOfCoords (v j) := fun v h => by
    refine ((((l1 _).1 _ (hs v h)).2.2.2.2 _).1 ?_).symm
    have c := fun j => (((l1 _).1 _ (h j)).2.2.2.2 (SiegelComplexStructureOfCoords (v j))).2 rfl
    unfold IsComplexStructureOf at c
    have e : fromRows (sym (doublingVector v)) (1 : Pt (g + g)) = (fromBlocks (fromRows (sym (v false)) (1 : Pt g)) 0 0
        (fromRows (sym (v true)) (1 : Pt g))).submatrix (e2 g) finSumFinEquiv.symm := by
      ext x y
      obtain ⟨i, p, rfl⟩ := exists_eq_io x
      rw [submatrix_apply, doublingEquiv_inclusion, sd, ← submatrix_one_equiv finSumFinEquiv.symm, ← fromBlocks_one]
      cases i <;> cases p <;> simp only [Sum.map_inl, Sum.map_inr, fromRows_apply_inl, fromRows_apply_inr, submatrix_apply,
        emb_symm] <;> rcases finSumFinEquiv.symm y with _ | _ <;> rfl
    rw [IsComplexStructureOf, e, dbl_map _ ofReal_zero, doublingMatrix, submatrix_mul_equiv, fromBlocks_multiply, c, c]
    ext x y
    simp only [submatrix_apply, Matrix.smul_apply]
    rcases e2 g x with _ | _ <;> rcases finSumFinEquiv.symm y with _ | _ <;> simp
  refine ⟨fun j => ⟨LinearMap.toContinuousLinearMap
      { toFun := prV j
        map_add' := fun v w => congrArg (fun τ : Pt (g + g) => upperTriangleCoords (τ.submatrix (emb j) (emb j))) ((symmetricMatrixLinearMap _).map_add v w)
        map_smul' := fun v w => congrArg (fun τ : Pt (g + g) => upperTriangleCoords (τ.submatrix (emb j) (emb j))) ((symmetricMatrixLinearMap _).map_smul v w) },
      fun _ => rfl⟩, ⟨LinearMap.toContinuousLinearMap
      { toFun := doublingVector
        map_add' := fun v w => funext fun p => ?_
        map_smul' := fun v w => funext fun p => ?_ }, fun _ => rfl⟩, fun j v h => ⟨sy _, ?_⟩,
    fun v => ⟨fun j => ?_, fun h => ⟨hs v h, jd v h, fun γ δ e => ?_, fun κ v' h' e j x => ?_⟩⟩⟩
  · have a : ∀ a b : SymmetricCoordinateSpace g, sym (a + b) = sym a + sym b := (symmetricMatrixLinearMap g).map_add
    simp only [doublingVector, upperTriangleCoords, submatrix_apply, Pi.add_apply, a]
    rcases finSumFinEquiv.symm p.1.1 with _ | _ <;> rcases finSumFinEquiv.symm p.1.2 with _ | _ <;> simp
  · have a : ∀ b : SymmetricCoordinateSpace g, sym (v • b) = v • sym b := (symmetricMatrixLinearMap g).map_smul v
    simp only [doublingVector, upperTriangleCoords, submatrix_apply, Pi.smul_apply, a]
    rcases finSumFinEquiv.symm p.1.1 with _ | _ <;> rcases finSumFinEquiv.symm p.1.2 with _ | _ <;> simp
  · rw [prV, sym_upperTriangleCoords_of_isSymm ((sy v).submatrix _)]
    exact h.2.submatrix fun a b e => (emb_inj.1 e).2
  · rw [prV, sd, ← ((j2 g).2.1 (v j)).1]
    congr 1; ext a b; cases j <;> simp [emb_symm]
  · obtain rfl : γ = genusDoublingSymplecticHom g δ := Subtype.ext e
    have a := fun j => ((j2 g).2.2.2 (δ j) _ (h j)).2.1
    have s : ∀ δ, spR ℝ (genusDoublingSymplecticHom g δ) = doublingMatrix fun j => spR ℝ (δ j) := fun δ => dbl_map Int.cast Int.cast_zero fun j => (δ j).1
    rw [← ((j2 _).2.1 (actV _ _)).1, (l1 _).2.1 ((j2 _).2.2.2 _ _ (hs v h)).2.1 (hs _ a) ?_, ((j2 _).2.1 _).1]
    refine (((j3 _).2.2 _).2 _ (hs v h)).trans (Eq.trans ?_ (jd _ a).symm)
    rw [AdR, ← map_inv, s, s, jd v h, dbl_mul, dbl_mul]
    exact congrArg doublingMatrix (funext fun j => (((j3 _).2.2 _).2 _ (h j)).symm)
  · have q : ∀ v : Bool → SymmetricCoordinateSpace g, (∀ j, v j ∈ HS g) → ∀ x y, (Sum.elim x y ∘ e2 g) ⬝ᵥ qf (sym (doublingVector v)) *ᵥ (Sum.elim x y ∘ e2 g) =
        x ⬝ᵥ qf (sym (v false)) *ᵥ x + y ⬝ᵥ qf (sym (v true)) *ᵥ y := fun v h x y => by
      rw [show qf (sym (doublingVector v)) = doublingMatrix fun j => qf (sym (v j)) from (congrArg₂ (fun a b => -(a * b)) dbl_J.symm (jd v h)).trans
        ((congrArg _ (dbl_mul _ _)).trans (map_neg (genusDoublingAlgHom g ℝ) fun j => J (Fin g) ℝ * SiegelComplexStructureOfCoords (v j)).symm), doublingMatrix, submatrix_mulVec_equiv,
        comp_equiv_dotProduct_comp_equiv]
      simp [Function.comp_assoc, fromBlocks_mulVec]
    cases j
    · simpa [q v h, q v' h'] using e (Sum.elim x 0 ∘ e2 g)
    · simpa [q v h, q v' h'] using e (Sum.elim 0 x ∘ e2 g)

theorem doublingPairOfParts_holds : DoublingPairOfParts := by
  intro j2 _ db g d e _ _ h S Γ H U
  obtain ⟨b1, ⟨ι, hι⟩, -, b⟩ := db g
  choose π hπ using b1
  have inj : Function.Injective (genusDoublingSymplecticHom g) := fun γ δ e => funext fun j => Subtype.ext (Matrix.ext fun p q => by
    simpa [genusDoublingSymplecticHom, dblM_io_io] using congrArg (fun a : Sp (g + g) => a.1 (io j p) (io j q)) e)
  let E := (Subgroup.pi Set.univ Γ).equivMapOfInjective (genusDoublingSymplecticHom g) inj
  have hv : ∀ {p : Tot (g + g) d e} {v : Bool → SymmetricCoordinateSpace g}, (∀ j, (p.1, (v j, p.2.2)) ∈ S j) → ∀ j, v j ∈ HS g :=
    fun a j => (H j).2 _ (a j)
  refine ⟨_, fun j => (Pi.evalMonoidHom _ j).comp ((Subgroup.subtype _).comp E.symm.toMonoidHom),
    ⟨(H false).1.ne, fun p ⟨v, a, c⟩ => ⟨((H false).1.mem _ (c false)).1, fun γ _ => ((j2 _).2.2.2 γ _ (a ▸ ((b v).2 (hv c)).1)).1⟩,
      ?_, fun w0 h0 => ?_, fun p ⟨v, a, c⟩ => ?_⟩, fun γ => congrArg (·.1.1) (E.apply_symm_apply γ).symm,
    fun j γ => (E.symm γ).2 j trivial, fun δ a => ⟨E ⟨δ, fun j _ => a j⟩, fun j => congrArg (·.1 j) (E.symm_apply_apply _)⟩⟩
  · rintro _ ⟨δ, a, rfl⟩ p ⟨v, c, c'⟩
    exact ⟨_, (congrArg _ c).trans (((b v).2 (hv c')).2.2.1 _ δ rfl), fun j => (H j).1.stable _ (a j trivial) _ (c' j)⟩
  · choose r r0 B B1 B2 B3 using fun j => (H j).1.loc w0 h0
    have ct : ∀ j, ∀ σ ∈ B j, ContinuousAt (fun w => (σ w).2) w0 := fun j σ a =>
      ((B2 j σ a).1 w0 (mem_ball_self (r0 j))).continuousAt.snd
    have bl : ∀ᶠ w in 𝓝 w0, ∀ j, w ∈ ball w0 (r j) := eventually_all.2 fun j => ball_mem_nhds _ (r0 j)
    have fin := Set.Finite.pi' B1
    have ev : ∀ᶠ w in 𝓝 w0, ∀ σ ∈ {σ : Bool → _ | ∀ j, σ j ∈ B j}, ∀ j,
        ((σ j w).2 = (σ false w).2 ↔ (σ j w0).2 = (σ false w0).2) :=
      (eventually_all_finite fin).2 fun σ a => eventually_all.2 fun j => by
        by_cases c : (σ j w0).2 = (σ false w0).2
        · obtain ⟨W, w1, w2⟩ := U (w0, (σ false w0).2) h0
          filter_upwards [bl, (continuousAt_id.prodMk (ct _ _ (a false))).preimage_mem_nhds w1,
            (continuousAt_id.prodMk (ct _ _ (a j))).preimage_mem_nhds (c ▸ w1)] with w x y z
          exact iff_of_true (Prod.ext_iff.1 (w2 ⟨z, j, _, (B2 j _ (a j)).2 w (x j)⟩
            ⟨y, false, _, (B2 _ _ (a false)).2 w (x false)⟩ rfl)).2 c
        · exact (((ct _ _ (a j)).ne_iff_eventually_ne (ct _ _ (a false))).1 c).mono fun w x => iff_of_false x c
    obtain ⟨s, s0, hs⟩ := Metric.mem_nhds_iff.1 (bl.and ev)
    refine ⟨s, s0, _, (fin.inter_of_left {σ | ∀ j, (σ j w0).2 = (σ false w0).2}).image
      fun σ w => (ι fun j => (σ j w).1, (σ false w).2), ?_, fun p ⟨v, a, c⟩ x => ?_⟩
    · rintro _ ⟨σ, ⟨a, c⟩, rfl⟩
      have an := fun j w x => (B2 j _ (a j)).1 w ((hs x).1 j)
      refine ⟨fun w x => ((ι.analyticAt _).comp (AnalyticAt.pi fun j => analyticAt_fst.comp (an j w x))).prod
        (analyticAt_snd.comp (an false w x)), fun w x => ⟨_, hι _, fun j => ?_⟩⟩
      have := (B2 j _ (a j)).2 w ((hs x).1 j)
      rwa [← Prod.mk.eta (p := σ j w), ((hs x).2 σ a j).2 (c j)] at this
    · choose δ d1 σ d2 d3 using fun j => B3 j _ (c j) ((hs x).1 j)
      have u := fun j => congrArg Prod.snd (d3 j)
      refine ⟨genusDoublingSymplecticHom g δ, ⟨δ, fun j _ => d1 j, rfl⟩, _, ⟨σ, ⟨d2, fun j => ((hs x).2 σ d2 j).1 ((u j).symm.trans (u false))⟩, rfl⟩,
        Prod.ext (a.trans ?_) (u false)⟩
      refine Eq.trans (congrArg doublingVector (funext fun j => congrArg Prod.fst (d3 j))) (Eq.trans ?_ (congrArg (actV _) (hι _).symm))
      exact (((b _).2 fun j => (H j).2 _ ((B2 j _ (d2 j)).2 _ ((hs x).1 j))).2.2.1 _ δ rfl).symm
  · choose W w1 w2 using fun j => (H j).1.inj _ (c j)
    have pv : ∀ {p : Tot (g + g) d e} {v}, p.2.1 = doublingVector v → ∀ j, π j p.2.1 = v j := fun {p v} a j => by rw [hπ, a, (b v).1]
    refine ⟨{q | ∀ j, (q.1, (π j q.2.1, q.2.2)) ∈ W j}, eventually_all.2 fun j => ContinuousAt.preimage_mem_nhds
      (f := fun q : Tot (g + g) d e => (q.1, (π j q.2.1, q.2.2))) (by fun_prop) (by rw [pv a]; exact w1 j), ?_⟩
    rintro q ⟨⟨x, x1, x2⟩, x3⟩ q' ⟨⟨y, y1, y2⟩, y3⟩ e
    have u := fun j => w2 j ⟨x2 j, pv x1 j ▸ x3 j⟩ ⟨y2 j, pv y1 j ▸ y3 j⟩ e
    exact Prod.ext e (Prod.ext (x1.trans ((congrArg doublingVector (funext fun j => congrArg (·.2.1) (u j))).trans y1.symm))
      (congrArg (·.2.2) (u false)))

end SiegelZilberPink.SiegelGenusDoubling
