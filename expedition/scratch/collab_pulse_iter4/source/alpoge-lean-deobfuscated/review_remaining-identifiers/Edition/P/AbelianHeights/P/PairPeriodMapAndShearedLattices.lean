/- Reading edition
Rewrites the period map on pairs of rational vectors as an additive homomorphism, compares
the symplectic pairings, identifies integral lattice points with level-one periods, and
studies an integer shear on eight-fold products.
-/

import P.AbelianHeights.T.ThetaHeightReductionStatements

open Torsion5 Jacobian2 diagonalEqualizer.stepFiber Matrix Module
noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
namespace ShearedProductLattice

variable {m : ℕ}

theorem periodMap_pair_eq (τ : Matrix (Fin m) (Fin m) ℂ) (a : RatCharSpace (Fin m)) :
    Transcendence.K.remaining_condition τ (withTensor a) = τ *ᵥ (fun i => (a.1 i : ℂ)) + fun i => (a.2 i : ℂ) := by
  show τ *ᵥ (fun i => ((a.1 i : ℝ) : ℂ)) + (fun i => ((a.2 i : ℝ) : ℂ)) = _
  simp only [Complex.ofReal_ratCast]

def pairPeriodHom (τ : Matrix (Fin m) (Fin m) ℂ) : RatCharSpace (Fin m) →+ (Fin m → ℂ) :=
  AddMonoidHom.mk' (fun a => Transcendence.K.remaining_condition τ (withTensor a)) fun a b => by
    have h : ∀ u v : Fin m → ℚ, (fun i => ((u + v) i : ℂ)) = (fun i => (u i : ℂ)) + fun i => (v i : ℂ) :=
      fun u v => funext fun i => by simp
    rw [periodMap_pair_eq, periodMap_pair_eq, periodMap_pair_eq, Prod.fst_add, Prod.snd_add, h, h, mulVec_add]
    abel

theorem pairPeriodHom_apply (τ : Matrix (Fin m) (Fin m) ℂ) (a : RatCharSpace (Fin m)) :
    pairPeriodHom τ a = Transcendence.K.remaining_condition τ (withTensor a) := rfl

theorem periodMap_eq_pairPeriodHom (τ : Matrix (Fin m) (Fin m) ℂ) (q : Fin m ⊕ Fin m → ℚ) :
    Dual.remaining_condition τ q = pairPeriodHom τ (q ∘ Sum.inl, q ∘ Sum.inr) := by
  rw [pairPeriodHom_apply, periodMap_pair_eq]
  ext i
  simp [Dual.remaining_condition, fromCols_mulVec, Function.comp_def]

theorem periodMap_sumElim (τ : Matrix (Fin m) (Fin m) ℂ) (b : RatCharSpace (Fin m)) :
    Dual.remaining_condition τ (Sum.elim b.1 b.2) = pairPeriodHom τ b := by
  rw [periodMap_eq_pairPeriodHom, Sum.elim_comp_inl, Sum.elim_comp_inr]

theorem symp_eq_ratSymp (l q : Fin m ⊕ Fin m → ℚ) :
    symplecticPairing4 l q = hyPolar (l ∘ Sum.inl, l ∘ Sum.inr) (q ∘ Sum.inl, q ∘ Sum.inr) := by
  simp [symplecticPairing4, hyPolar, dotProduct, Finset.sum_sub_distrib]

theorem ratSymp_antisymm (a b : RatCharSpace (Fin m)) : hyPolar a b = -hyPolar b a := by
  unfold hyPolar
  rw [dotProduct_comm a.1, dotProduct_comm a.2]
  ring

theorem inLattice_of_mem_intLattice {τ : Matrix (Fin m) (Fin m) ℂ} {b : RatCharSpace (Fin m)} (h : b ∈ Torsion5.intLattice _) :
    IsComplexStructure τ 1 (pairPeriodHom τ b) := by
  obtain ⟨h₁, h₂⟩ := AddSubgroup.mem_prod.1 h
  choose k₁ e₁ using fun i => AddSubgroup.mem_zmultiples_iff.1 ((AddSubgroup.mem_pi _).1 h₁ i trivial)
  choose k₂ e₂ using fun i => AddSubgroup.mem_zmultiples_iff.1 ((AddSubgroup.mem_pi _).1 h₂ i trivial)
  refine ⟨Sum.elim k₁ k₂, ?_⟩
  rw [periodMap_eq_pairPeriodHom]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp [← e₁ i]
  · simp [← e₂ i]

theorem exists_intLattice_of_inLattice {τ : Matrix (Fin m) (Fin m) ℂ} {z : Fin m → ℂ} (h : IsComplexStructure τ 1 z) :
    ∃ b ∈ Torsion5.intLattice (Fin m), z = pairPeriodHom τ b := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨(fun i => (k (.inl i) : ℚ), fun i => (k (.inr i) : ℚ)),
    AddSubgroup.mem_prod.2 ⟨(AddSubgroup.mem_pi _).2 fun i _ => AddSubgroup.mem_zmultiples_iff.2
      ⟨k (.inl i), by simp⟩, (AddSubgroup.mem_pi _).2 fun i _ => AddSubgroup.mem_zmultiples_iff.2
      ⟨k (.inr i), by simp⟩⟩, ?_⟩
  rw [periodMap_eq_pairPeriodHom]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp

def shearSplit {E : Type} [AddCommGroup E] (a : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 8 → E) :
    Bool × Fin 4 → E := fun p =>
  cond p.1 (x (p.2.castAdd 4)) (x (p.2.natAdd 4) - ∑ j, a p.2 j • x (j.castAdd 4))

theorem map_shear_matrix {E F : Type} [AddCommGroup E] [AddCommGroup F] (f : E →+ F)
    (a : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 8 → E) (p : Bool × Fin 4) :
    f (shearSplit a x p) = shearSplit a (fun k => f (x k)) p := by
  obtain ⟨_ | _, i⟩ := p <;> simp [shearSplit, map_sub, map_sum, map_zsmul]

theorem shearMatrix_addCases_inv {E : Type} [AddCommGroup E] (a : Matrix (Fin 4) (Fin 4) ℤ)
    (y : Bool × Fin 4 → E) : shearSplit a (Fin.addCases (m := 4) (n := 4) (fun i => y (true, i))
      fun i => y (false, i) + ∑ j, a i j • y (true, j)) = y := by
  refine funext fun p => ?_
  obtain ⟨_ | _, i⟩ := p <;>
    simp only [shearSplit, cond_true, cond_false, Fin.addCases_left, Fin.addCases_right, add_sub_cancel_right]

end ShearedProductLattice

open ShearedProductLattice in
theorem additiveCorrection : ShearedProductLattice := by
  intro g l Ω W L φ Λ hLambda _ iso hPhiSurj ⟨a, sh⟩ hΛ hL
  choose N hN using fun k => iso.lin k
  let Ψ : (Fin (8 * g) → ℂ) →ₗ[ℂ] Bool × Fin 4 → Fin g → ℂ :=
    LinearMap.pi fun p => cond p.1 (N (p.2.castAdd 4)).mulVecLin
      ((N (p.2.natAdd 4)).mulVecLin - ∑ j, (a p.2 j : ℂ) • (N (j.castAdd 4)).mulVecLin)
  have hPsiShear : ∀ w, Ψ w = shearSplit a fun k => N k *ᵥ w := fun w => by
    refine funext fun p => ?_
    obtain ⟨_ | _, i⟩ := p <;> simp [Ψ, shearSplit, LinearMap.sum_apply, Int.cast_smul_eq_zsmul]
  have hΨ : ∀ b, Ψ (pairPeriodHom W b) = fun p => pairPeriodHom Ω (shearSplit a (fun k => φ k b) p) := fun b => by
    refine funext fun p => ?_
    rw [hPsiShear, map_shear_matrix]
    exact congrArg (fun x => shearSplit a x p) (funext fun k => (hN k b).symm)
  have hHitsAll : ∀ y : Bool × Fin 4 → RatCharSpace (Fin g), ∃ b, shearSplit a (fun k => φ k b) = y := fun y => by
    obtain ⟨b, hb⟩ := hPhiSurj (Fin.addCases (m := 4) (n := 4) (fun i => y (true, i))
      fun i => y (false, i) + ∑ j, a i j • y (true, j))
    exact ⟨b, (congrArg (shearSplit a) (funext hb)).trans (shearMatrix_addCases_inv a y)⟩
  obtain ⟨P, hP⟩ := Transcendence.K.CellAssignment.exists_differential_equiv_rat hLambda
  have dense : DenseRange fun y : Bool × Fin 4 → RatCharSpace (Fin g) => fun p => pairPeriodHom Ω (y p) := by
    have hd : DenseRange (pairPeriodHom Ω) := by
      have : ⇑(pairPeriodHom Ω) = P ∘ withTensor := funext fun b => (congrFun hP (withTensor b)).symm
      rw [this]
      exact P.surjective.denseRange.comp denseRange_withTensor P.continuous
    exact DenseRange.piMap (ι := Bool × Fin 4) fun _ => hd
  have hPsiSurj : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro z _
    refine closure_minimal ?_ (LinearMap.range Ψ).closed_of_finiteDimensional (dense z)
    rintro _ ⟨y, rfl⟩
    obtain ⟨b, rfl⟩ := hHitsAll y
    exact LinearMap.mem_range.2 ⟨_, hΨ b⟩
  have inj : Function.Injective Ψ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype]; try ring)).2 hPsiSurj
  let e := LinearEquiv.ofBijective Ψ ⟨inj, hPsiSurj⟩
  have he : ∀ w, e w = Ψ w := fun _ => rfl
  let T := e.symm
  have hT : ∀ z, Ψ (T z) = z := fun z => by
    rw [← he]
    exact e.apply_symm_apply z
  have hT' : ∀ w, T (Ψ w) = w := fun w => by
    rw [← he]
    exact e.symm_apply_apply w
  have hMapMem7 : ∀ b ∈ L, pairPeriodHom Ω b ∈ Λ := fun b h => by
    rw [← periodMap_sumElim]
    exact (hL b).2 h
  have hSurj6 : ∀ z ∈ Λ, ∃ r ∈ L, z = pairPeriodHom Ω r := fun z h => by
    obtain ⟨r, -, rfl⟩ := exists_intLattice_of_inLattice (hΛ z h)
    refine ⟨r, (hL r).1 ?_, rfl⟩
    rw [periodMap_sumElim]
    exact h
  have dual : ∀ c, PairsIntegrally L c → IsDualLatticeVector Ω Λ (pairPeriodHom Ω c) := fun c h => by
    refine ⟨Sum.elim c.1 c.2, (periodMap_sumElim Ω c).symm, fun l o => ?_⟩
    have mem : (l ∘ Sum.inl, l ∘ Sum.inr) ∈ L := (hL _).1 (by
      show Dual.remaining_condition Ω (Sum.elim (l ∘ Sum.inl) (l ∘ Sum.inr)) ∈ Λ
      rwa [Sum.elim_comp_inl_inr])
    obtain ⟨k, hk⟩ := h _ mem
    refine ⟨-k, ?_⟩
    rw [symp_eq_ratSymp, Sum.elim_comp_inl, Sum.elim_comp_inr, ratSymp_antisymm, Prod.mk.eta, hk, Int.cast_neg]
  have du : ∀ q, (∀ l, Dual.remaining_condition Ω l ∈ Λ → ∃ k : ℤ, symplecticPairing4 l q = k) →
      PairsIntegrally L (q ∘ Sum.inl, q ∘ Sum.inr) := fun q h => by
    intro b mem
    obtain ⟨k, hk⟩ := h (Sum.elim b.1 b.2) ((hL b).2 mem)
    rw [symp_eq_ratSymp, Sum.elim_comp_inl, Sum.elim_comp_inr, Prod.mk.eta] at hk
    exact ⟨-k, by rw [ratSymp_antisymm, hk, Int.cast_neg]⟩
  refine ⟨T, fun z => ⟨fun hz j => ?_, fun hz => ?_⟩⟩
  · obtain ⟨b, hb, e⟩ := exists_intLattice_of_inLattice hz
    have s := (sh b).1 hb j
    have hz' : z = Ψ (pairPeriodHom W b) := by rw [← e, hT]
    rw [hz', hΨ]
    exact ⟨hMapMem7 _ s.2, dual _ s.1⟩
  · choose r hr hrEq using fun j => hSurj6 _ (hz j).1
    have hd : ∀ j, ∃ q, z (true, j) = Dual.remaining_condition Ω q ∧
        ∀ l, Dual.remaining_condition Ω l ∈ Λ → ∃ k : ℤ, symplecticPairing4 l q = k := fun j => (hz j).2
    choose q eq' hq using hd
    obtain ⟨b, hb⟩ := hHitsAll fun p => cond p.1 (q p.2 ∘ Sum.inl, q p.2 ∘ Sum.inr) (r p.2)
    have e : T z = pairPeriodHom W b := by
      have : z = Ψ (pairPeriodHom W b) := by
        rw [hΨ, hb]
        refine funext fun p => ?_
        obtain ⟨_ | _, j⟩ := p
        · exact hrEq j
        · exact (eq' j).trans (periodMap_eq_pairPeriodHom Ω (q j))
      rw [this, hT']
    rw [e]
    refine inLattice_of_mem_intLattice ((sh b).2 fun j => ?_)
    have h₁ := congrFun hb (true, j)
    have h₂ := congrFun hb (false, j)
    simp only [shearSplit, cond_true, cond_false] at h₁ h₂
    rw [h₁, h₂]
    exact ⟨du _ (hq j), hr j⟩

end ArithmeticCore.AbelianHeights2.Dual
