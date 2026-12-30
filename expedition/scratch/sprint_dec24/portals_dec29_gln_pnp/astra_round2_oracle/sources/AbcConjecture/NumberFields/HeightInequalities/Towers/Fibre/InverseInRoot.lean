module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.HeightStatements
public import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Fibre
open Polynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.V.FrameModel AbcNumberFields.V.EffectiveHeightInequalities.BoundedLaws

namespace InverseInRoot

variable {σ : Type}

theorem bounded_one (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  simpa using bounded_C (σ := σ) (g := g) (m := 1) (by simpa using Nat.one_le_two_pow)

theorem bounded_mul_zero_or_one {g : ℕ} {P z : MvPolynomial σ ℤ} (hP : Bounded g P) (hz : z = 0 ∨ z = 1) :
    Bounded g (P * z) := by
  rcases hz with rfl | rfl
  · simpa using bounded_zero (σ := σ) g
  · simpa using hP

theorem bounded_sylvester {g m n : ℕ} {f h : Polynomial (MvPolynomial σ ℤ)} (hf : ∀ k, Bounded g (f.coeff k))
    (hh : ∀ k, Bounded g (h.coeff k)) (i j : Fin (m + n)) : Bounded g (sylvester f h m n i j) := by
  unfold sylvester
  rw [Matrix.of_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.addCases_left]
    split_ifs
    · exact hh _
    · exact bounded_zero g
  · rw [Fin.addCases_right]
    split_ifs
    · exact hf _
    · exact bounded_zero g

theorem bounded_adjugate {g : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, Bounded g (M i j)) (i j : τ) :
    Bounded (Fintype.card τ * (g + Fintype.card τ)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine bounded_det _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact bounded_one g
    · exact bounded_zero g
  · exact hM k l


variable {γ ι K : Type} [Field K]

theorem natDegree_ne_zero {c : γ → K} {t : ι → K} {ϑ : K} {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)}
    (hW : W.Monic) (hWϑ : evalRoot c t ϑ W = 0) : W.natDegree ≠ 0 := by
  intro h
  rw [eq_one_of_monic_natDegree_zero hW h] at hWϑ
  simp [evalRoot] at hWϑ

theorem resultant_ne_zero {c : γ → K} {t : ι → K} {ϑ : K} {W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)}
    (hW : W.Monic) (hWϑ : evalRoot c t ϑ W = 0) (hmin : IsMinimal c t ϑ W) (hb : evalRoot c t ϑ b ≠ 0) :
    evalAt c t (resultant W b W.natDegree b.natDegree) ≠ 0 := by
  set N := W.natDegree
  set n := b.natDegree
  set φ := evalAt c t
  set φ' := φ.rangeRestrict
  set s := φ.range.subtype
  have hsφ : s.comp φ' = φ := RingHom.ext fun _ => rfl
  intro h0
  have hres : resultant (W.map φ') (b.map φ') N n = 0 := by
    rw [resultant_map_map]
    exact Subtype.ext h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hres
  have hf : (W.map φ').natDegree ≤ N := natDegree_map_le
  have hg : (b.map φ').natDegree ≤ n := natDegree_map_le
  set B₁ := ((degreeLT.basis φ.range N).prod (degreeLT.basis φ.range n)).reindex finSumFinEquiv
  set B₂ := degreeLT.basis φ.range (N + n)
  set L := sylvesterMap (W.map φ') (b.map φ') hf hg
  set Y := B₁.equivFun.symm v
  have hY : L Y = 0 := by
    apply B₂.repr.injective
    rw [map_zero]
    ext i
    have := congrFun (LinearMap.toMatrix_mulVec_repr B₁ B₂ L Y) i
    rw [toMatrix_sylvesterMap'] at this
    rw [← this]
    have hv' : (B₁.repr Y : Fin (N + n) → φ.range) = v := by
      rw [← Module.Basis.equivFun_apply]
      exact B₁.equivFun.apply_symm_apply v
    rw [hv', hv]
    rfl
  have hpoly : W.map φ' * (Y.2 : Polynomial φ.range) + b.map φ' * (Y.1 : Polynomial φ.range) = 0 := by
    simpa [L] using congrArg Subtype.val hY
  have hev := congrArg (fun p => (p.map s).eval ϑ) hpoly
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, hsφ, eval_add, eval_mul, eval_map,
    Polynomial.map_zero, eval_zero] at hev
  have hWϑ' : W.eval₂ φ ϑ = 0 := hWϑ
  have hb' : b.eval₂ φ ϑ ≠ 0 := hb
  rw [hWϑ', zero_mul, zero_add] at hev
  have hr : ((Y.1 : Polynomial φ.range).map s).eval ϑ = 0 := by
    rw [eval_map]
    exact (mul_eq_zero.1 hev).resolve_left hb'
  obtain ⟨a, ha, has⟩ := exists_support_eq_of_mem_lifts
    (lifts_iff_coeff_lifts _ |>.2 fun k => φ.rangeRestrict_surjective _ : (Y.1 : Polynomial φ.range) ∈ lifts φ')
  have hdeg : a.degree < W.degree := by
    have h1 : (Y.1 : Polynomial φ.range).degree < N := mem_degreeLT.1 Y.1.2
    rw [degree_eq_natDegree hW.ne_zero]
    unfold degree
    rw [has]
    exact h1
  have hea : evalRoot c t ϑ a = 0 := by
    change a.eval₂ φ ϑ = 0
    rw [← eval_map, ← hsφ, ← Polynomial.map_map, ha]
    exact hr
  have hY1 : (Y.1 : Polynomial φ.range) = 0 := by
    ext k
    rw [← ha, coeff_map, coeff_zero]
    exact (hmin a hdeg hea k).trans (ZeroMemClass.coe_zero _).symm
  have hY2 : (Y.2 : Polynomial φ.range) = 0 := by
    rw [hY1, mul_zero, add_zero] at hpoly
    exact ((hW.map φ').mul_right_eq_zero_iff).1 hpoly
  apply hv0
  have hY0 : Y = 0 := Prod.ext (Subtype.ext hY1) (Subtype.ext hY2)
  have : B₁.equivFun Y = v := B₁.equivFun.apply_symm_apply v
  rw [← this, hY0, map_zero]

theorem exists_mul_add_mul {g : ℕ} {W b : Polynomial (MvPolynomial σ ℤ)} (hN : W.natDegree ≠ 0)
    (hW : ∀ k, Bounded g (W.coeff k)) (hb : ∀ k, Bounded g (b.coeff k)) :
    ∃ p r : Polynomial (MvPolynomial σ ℤ), r.natDegree ≤ W.natDegree ∧
      (∀ k, Bounded ((W.natDegree + b.natDegree) * (g + (W.natDegree + b.natDegree)) +
        (W.natDegree + b.natDegree) + (W.natDegree + b.natDegree)) (r.coeff k)) ∧
      W * p + b * r = C (resultant W b W.natDegree b.natDegree) := by
  set N := W.natDegree
  set n := b.natDegree
  have H : N ≠ 0 ∨ n ≠ 0 := Or.inl hN
  set v : (MvPolynomial σ ℤ)[X]_(N + n) := ⟨1, by simpa [Polynomial.mem_degreeLT,
    ← Nat.cast_add, Nat.pos_iff_ne_zero, not_and_or, -not_and] using H⟩
  set Y := adjSylvester (m := N) (n := n) W b v
  have key : (sylvesterMap W b le_rfl le_rfl Y).1 = _ :=
    congr(($(sylveserMap_comp_adjSylvester W b (m := N) (n := n) le_rfl le_rfl) v).1)
  refine ⟨Y.2, Y.1, natDegree_le_of_degree_le (mem_degreeLT.1 Y.1.2).le, fun k => ?_,
    by simpa [Algebra.smul_def, v] using key⟩
  set A := (sylvester W b N n).adjugate
  set B₁ := ((degreeLT.basis (MvPolynomial σ ℤ) N).prod (degreeLT.basis (MvPolynomial σ ℤ) n)).reindex
    finSumFinEquiv
  set B₂ := degreeLT.basis (MvPolynomial σ ℤ) (N + n)
  have hA : ∀ i j, Bounded ((N + n) * (g + (N + n))) (A i j) := fun i j => by
    simpa using bounded_adjugate _ (bounded_sylvester (m := N) (n := n) hW hb) i j
  have h01 : ∀ i, B₂.repr v i = 0 ∨ B₂.repr v i = 1 := fun i => by
    rw [degreeLT.basis_repr, coeff_one]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hx : ∀ j, Bounded ((N + n) * (g + (N + n)) + (N + n)) (Matrix.mulVec A (B₂.repr v) j) := fun j => by
    simpa [Matrix.mulVec, dotProduct] using
      bounded_sum Finset.univ _ fun i _ => bounded_mul_zero_or_one (hA j i) (h01 i)
  have hz : ∀ j, ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k = 0 ∨
      ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k = 1 := fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [show B₁ (Fin.castAdd n i) = _ from degreeLT.basisProd_castAdd (R := MvPolynomial σ ℤ) N n i,
        degreeLT.basis_val, coeff_X_pow]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rw [show B₁ (Fin.natAdd N i) = _ from degreeLT.basisProd_natAdd (R := MvPolynomial σ ℤ) N n i]
      exact Or.inl (by simp)
  have hY : (Y.1 : Polynomial (MvPolynomial σ ℤ)).coeff k =
      ∑ j, Matrix.mulVec A (B₂.repr v) j * ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k := by
    simp only [Y, adjSylvester, Matrix.toLin_apply, Prod.fst_sum, Prod.smul_fst, Submodule.coe_sum,
      Submodule.coe_smul, finsetSum_coeff, coeff_smul, smul_eq_mul]
    rfl
  rw [hY]
  simpa using bounded_sum Finset.univ _ fun j _ => bounded_mul_zero_or_one (hx j) (hz j)

theorem cube_le {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') (g : ℕ) : (g + 2) ^ 3 ≤ G' g := by
  have hfair : (g + 2) ^ 3 ≤ fair a g := by
    unfold fair
    calc (g + 2) ^ 3 ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 :=
        Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  have hG : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (h.1.2 x)
    unfold fair
    calc x ≤ a + x + 2 := by omega
      _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have hit : ∀ k, g ≤ G^[k] g := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)
  have h9 : G g ≤ G^[9] g := by
    rw [show 9 = 8 + 1 from rfl, Function.iterate_succ_apply']
    exact h.1.1 (hit 8)
  exact hfair.trans ((h.1.2 g).trans (h9.trans (h.2 g)))

end InverseInRoot

open InverseInRoot in
theorem inversesInRoot : InversesInRoot := by
  intro a G G' hstep g K γ ι _ c t ϑ W b hW hWg hbg hWϑ hmin hb
  have hN := natDegree_ne_zero hW hWϑ
  obtain ⟨p, r, hr, hrc, hid⟩ := exists_mul_add_mul hN hWg.2 hbg.2
  have hs : W.natDegree + b.natDegree ≤ 2 * g := by
    have := hWg.1
    have := hbg.1
    omega
  have hcube := cube_le hstep g
  set s := W.natDegree + b.natDegree
  have hsize : s * (g + s) + s + s ≤ G' g := by
    refine le_trans ?_ hcube
    have h1 := Nat.mul_le_mul hs (Nat.add_le_add_left hs g)
    have h2 : 2 * g * (g + 2 * g) + 2 * g + 2 * g ≤ (g + 2) ^ 3 := by ring_nf; nlinarith
    omega
  refine ⟨resultant W b W.natDegree b.natDegree, r, ?_, ⟨?_, fun k => bounded_mono hsize (hrc k)⟩,
    resultant_ne_zero hW hWϑ hmin hb, ?_⟩
  · refine bounded_mono (le_trans (by omega : s * (g + s) ≤ s * (g + s) + s + s) hsize) ?_
    unfold resultant
    simpa [s] using bounded_det _ (bounded_sylvester (m := W.natDegree) (n := b.natDegree) hWg.2 hbg.2)
  · have := hWg.1
    have : g ≤ (g + 2) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    omega
  · have h := congrArg (eval₂ (evalAt c t) ϑ) hid
    simp only [eval₂_add, eval₂_mul, eval₂_C] at h
    unfold evalRoot at hWϑ ⊢
    rw [hWϑ, zero_mul, zero_add] at h
    rw [← h, mul_comm]

end AbcNumberFields.Extra.Towers.Fibre
