import AbcConjecture.NumberFields.AllDegrees.Words.Characters.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Words.Chars
open AbcFoundations.WittJets.WittPolynomials AbcFoundations.WittJets.WittPolynomials.WittDistributions MvPolynomial

theorem levelAtPoints (h : GenCharacter) : LevelAtPoints := by
  intro p _ ι _ _ dep K _ _ _ c hc N hN
  obtain ⟨t, ht, htD, htr⟩ := exists_regular (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, hfT, hval⟩ := ht.exists_comm
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hzero : ∀ I l i, dep l ≤ i → p ^ i ≤ tw p I l → T.coeff I = 0 := fun I l i hi hI => by
    apply hf
    rw [hfT, map_zero]
    refine LinearMap.ext fun Q => Subtype.ext ?_
    rw [htD]
    exact D_eq_zero (hN.trans (le_deg_of_tw ((Nat.pow_le_pow_right hp1 hi).trans hI))) Q
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, hprod⟩ := hT.exists_gen hc K (Finset.univ.sup dep) fun I l => hzero I l _ (hM l)
  have hν0 : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    refine (Submodule.span_eq_bot.2 ?_).le (hν l i)
    rintro _ ⟨I, hI, rfl⟩
    exact hzero I l i hi (by rw [hI, Pi.single_eq_same])
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hgr : Graded p K ν T := hprod ▸ graded_prod hp hν0 _
  have hε : ∀ I, ((atZero p K N).comp f.toLinearMap) (T.coeff I) = cf p K N I := fun I => by
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hfT, coeffFunctional_apply, ← constantCoeff_D (p := p), ← htD]
    rfl
  refine ⟨_, map_restrictSupport hT hν hgr _ hε, fun y B M hB => ?_⟩
  have he : f (gen dep K ν (character dep c K y)) = val t y := by
    rw [h p dep c K A ν _ hc.zero hν0 hM y, ← hprod, ← hval]
  have hinv : ∀ y y' : Pt p ι K, y + y' = 0 → ∀ Q, val t y (val t y' Q) = Q := fun y y' hy Q => by
    apply Subtype.ext
    rw [htr, htr, ← tr_add, hy, tr_zero, AlgHom.id_apply]
  rw [← map_ann (htr y) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
  rw [mul_comm, map_mul, map_mul, he, atZero_mul]

end AbcNumberFields.DegreeFree.Words.Chars
