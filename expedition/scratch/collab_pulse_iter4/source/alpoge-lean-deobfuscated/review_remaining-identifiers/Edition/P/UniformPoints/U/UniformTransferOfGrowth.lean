/- Reading edition
Combines frame coordinates, power inputs and component bounds to transfer growth function
properties across field towers, and shows regular sections indexed by an equivalence are
residual elements.
-/

import P.AdditionalResults.C.CartierReductionChains
import P.AdditionalResults.T.TaylorExpansionBoxesAndVanishingOrders
import P.AdditionalResults.R.ReductionOfIntegralCombinations
import P.AdditionalResults.G.GenericLinearRelationsFromReductions

set_option autoImplicit false
set_option linter.all false
namespace UniformPoints2.UniformTransfer.V
open IntermediateField Set Filter UniformBounds2 UniformBounds2.TowerTransitivityReduction DerivationHeights.Frame2.J EmbeddingTransfer2.FieldEmbeddingTransfer2
open DerivationHeights.Frame2 (primesAtTop upperThreshold residueImage2 Corresponds)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis)
open DerivationHeights.ModPReduction.Preliminaries12
open Coordinates4 (Qbar)

theorem exists_linearIndependent_family_of_reduction_spans (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (pow : UniformBounds2.GenericCompositumExists) (componentBoundsAssembly_holds : UniformBounds2.UltralimitVanishing) {Ω R τ κ κ' : Type} [Field Ω] [Field R] [Algebra Qbar Ω] [Algebra Ω R]
    [Algebra Qbar R] [IsScalarTower Qbar Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    {t : τ → Ω} {y : κ → R} {D : κ → Derivation Ω R R} (hFG12 : FinitelyGeneratedExtension Qbar Ω) (tb : IsTranscendenceBasis Qbar t) (hD : TranscendenceBasisWithDualDerivations y D)
    (interp : FinitenessOverClosure Ω R) {W : ValuationFamily Qbar} (hW : IntegralChangeOfBasis W) {m m' c' l' : ℕ} {b' : Fin l' → Ω} {V : Submodule Ω R} (hVFG3 : V.FG) {x₀ : κ' → R}
    (m1 : 1 < m) {F : ℕ → Set R} (hF : ∀ p, ∀ g ∈ F p, g ∈ V ∧ g ∈ W R p)
    (hh : ∀ᶠ p in primesAtTop, p % m = 1 → ∃ h ∈ F p, residueImage2 (W R p) h ≠ 0 ∧ ∀ i, ∃ g ∈ F p, residueImage2 (W R p) g = residueImage2 _ h * residueImage2 _ (x₀ i))
    (hM : ∀ (I : Type) [Fintype I] [DecidableEq I], ForAllIndependentEmbeddings Qbar Ω R I fun L _ _ _ _ ι => ∃ M : Submodule Qbar L, M.FG ∧
      (∀ g ∈ M, Good Qbar t y ι m' c' b' g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in primesAtTop, p % m = 1 → ReductionSpanGenerated W ι p (F p) M) :
    ∃ (r : ℕ) (ψ : Fin r → R) (h : R), LinearIndependent Ω ψ ∧ (∀ i, ψ i ∈ V) ∧ h ≠ 0 ∧
      (∀ c ∈ insert 1 (range x₀), h * c ∈ UniformBounds2.toFamily2 Ω ψ) ∧ ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω),
        ForAllIndependentEmbeddings Qbar Ω R (Λ × Fin r) fun _ _ _ _ _ ι => Good Qbar t y ι m' c' b' (g • commutator3 ψ ι) := by
  have := charZero_of_algebra Qbar Ω
  have : boundedStrip Qbar Qbar := boundedStrip_of_finiteType2 (fg_top_iff.2 inferInstance)
  have := boundedStrip_of_finiteType2 hFG12
  have := boundedStrip_of_finiteType2 (hFG12.trans hD.fg)
  obtain ⟨ν, ψ, li, rfl⟩ := weightedColumnBlocks hVFG3
  obtain ⟨U, hU, hm⟩ := exists_ultrafilter m m1
  replace hU : (U : Filter ℕ) ≤ primesAtTop := hU
  obtain ⟨r, B, hB⟩ := exists_eventual_spanning_basis U (fun p => upperThreshold (W Ω p)) fun p => reduce2 (limitForm (W Ω p)) ψ (F p)
  have hF' : ∀ᶠ p in U, ∀ g ∈ F p, ∃ a : Fin ν → W Ω p, ∑ j, (a j : Ω) • ψ j = g := by
    filter_upwards [hU (eventually_nonempty_corresponds2 hW Ω R), hU (eventually_mem_ring hW ψ), hU (hW.ind Ω R _ _ li)] with p o m1 l1 g hg
    obtain ⟨o⟩ := o
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hF p g hg).1
    exact ⟨fun j => ⟨a j, (co m1 l1 (hF p _ hg).2).1 j⟩, rfl⟩
  have all : ∀ N : ℕ, ∃ (n : ℕ) (w : Fin n → (Fin N × Fin r → Fin ν) → Ω) (T : ℕ → Fin n → Qbar), LinearIndependent Qbar w ∧
      (∀ (c : Fin n → Qbar) (I : Type) [Fintype I] [DecidableEq I] (e : Fin N × Fin r ≃ I), ForAllIndependentEmbeddings Qbar Ω R I fun _ _ _ _ _ ι =>
        Good Qbar t y ι m' c' b' (ev Ω (fun i j => ι (e i) (ψ j)) (∑ i, c i • w i))) ∧ ∀ᶠ p in U, BoundContext.maxValuation2 (W Qbar p) (T p) = 1 ∧
        ∃ (a : (Fin N × Fin r → Fin ν) → W Ω p) (c : upperThreshold (W Ω p)), ∑ i, T p i • w i = (W Ω p).subtype ∘ a ∧
          limitForm (W Ω p) ∘ a = fun J => c * blockDetProduct (B p) J := by
    intro N
    obtain ⟨L, _, _, ι, scale2⟩ := pow.1 Ω R hD.fg (Fin N × Fin r)
    let _ : Algebra Qbar L := ((algebraMap Ω L).comp (algebraMap Qbar Ω)).toAlgebra
    have : IsScalarTower Qbar Ω L := .of_algebraMap_eq fun _ => rfl
    obtain ⟨fL, -, -, hPowPart, lL, -, mp⟩ := pow.2 Ω R hD.fg interp L _ ι scale2
    have := boundedStrip_of_finiteType2 (hFG12.trans fL)
    obtain ⟨M, hSmulFixed, hDepthCeil, sM⟩ := hM _ L ι scale2
    obtain ⟨n, w, T, lw, hw, hT⟩ := exists_antisymmetrized_blockDetProduct_reduction hW hU ψ ι (lL _ ψ li) hF' hB hSmulFixed (fun g hg => exists_coeffs_of_mem_prod_map_span ψ ι (hDepthCeil g hg).2)
      (by
        filter_upwards [hU sM, hm] with p h1 h2
        intro _ T e
        exact h1 h2 T e)
    refine ⟨n, w, T, lw, fun c I _ _ e L' _ _ _ _ ι' hIota => mem_growthSpace_iff.1 ?_, hT⟩
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [LinearMap.map_smul_of_tower]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨a, ha, e1⟩ := hw i
    rw [← e1, ev_antisymmetrize]
    refine sum_mem fun π _ => zsmul_mem ?_ _
    obtain ⟨α, hα⟩ := mp L' I ι' ((Equiv.prodCongrRight π).trans e).toEmbedding hIota
    have g1 := growthFunction_map hDualDerivations (t := t) (y := y) ((Equiv.prodCongrRight π).trans e) α hα (hFG12.trans fL) (isTranscendenceBasis_sum_elim tb (hPowPart κ y hD.tb)) (hDepthCeil _ ha).1
    rw [algHom_ev] at g1
    simp only [hα] at g1
    exact mem_growthSpace_iff.2 g1
  choose n w T lw multivariateWronskian hT using all
  obtain ⟨T', n0, H⟩ := componentBoundsAssembly_holds W hW U hU n (fun p v => T v.1 p v.2) fun N => (hT N).mono fun p h => h.1
  have s0 : ∀ N, ∑ i, T' ⟨N, i⟩ • w N i ≠ 0 := fun N z =>
    (n0 N).elim fun i h => h (Fintype.linearIndependent_iff.1 (lw N) (fun i => T' ⟨N, i⟩) z i)
  obtain ⟨J₁, hJNe⟩ := Function.ne_iff.1 (s0 1)
  obtain ⟨J₀, rfl⟩ : ∃ J₀ : Fin r → Fin ν, J₁ = J₀ ∘ Prod.snd :=
    ⟨fun x => J₁ (0, x), funext fun p => congrArg J₁ (Prod.ext (Subsingleton.elim _ _) rfl)⟩
  obtain ⟨r1, -⟩ := pass (κ := fun p => upperThreshold (W Ω p)) (O := fun p => W Ω p) (fun p => limitForm (W Ω p))
    (fun p a z => (reduce_eq_zero_iff_val_lt_one a.2).1 ((reduce_coe2 a).trans z)) B w (fun p v => T v.1 p v.2) T'
    (H Ω) (fun N => (hT N).mono fun p h => h.2) J₀
  obtain ⟨u, hUEq⟩ : ∃ u : (Fin r → Fin ν) → Ω, (fun J : Fin r → Fin ν => (∑ i, T' ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) = u := ⟨_, rfl⟩
  have u0 : u J₀ ≠ 0 := fun z => hJNe ((congrFun hUEq J₀).trans z)
  rw [hUEq] at r1
  have pr := fun N => exists_smul_blockDetProduct u0 (s0 N) (r1 N)
  have hLinAd := linear_independent_of_cover li (A := ad u J₀) (J := J₀) fun z => by
    obtain ⟨g, -, e⟩ := pr 1
    refine hJNe ((congrFun e _).trans ?_)
    rw [Pi.smul_apply, blockDetProduct, Fin.prod_univ_one]
    exact (congrArg (g • ·) z).trans (smul_zero g)
  obtain ⟨μ, φ, c, hPhiSpec, hc⟩ := rankStructure (Ω := Ω) ψ x₀
  obtain ⟨q, hq, eq⟩ := ratio_scalar_descends (Q := Qbar) (n := n) 1 (w 1)
  obtain ⟨a, a0, haRel, haReduce⟩ := exists_relation_of_reductions (κ := fun p => upperThreshold (W Ω p)) (O := fun p => W Ω p) (fun p => limitForm (W Ω p))
    (fun p a z => (reduce_eq_zero_iff_val_lt_one a.2).1 ((reduce_coe2 a).trans z)) (H Ω) (fun _ => exists_nonzero_minor_of_linearIndependent) (fun J : Fin r → Fin ν => q (J ∘ Prod.snd)) (fun _ => hq _) c J₀
    (fun J => (eq T' _).trans (congrFun hUEq J)) u0 (by
      filter_upwards [hT 1, hB, hF', hU hh, hm, hU (eventually_nonempty_corresponds2 hW Ω R), hU (eventually_mem_ring hW ψ), hU (eventually_mem_ring hW φ), hU (eventually_mem_ring hW x₀), hU (hW.ind Ω R _ _ hPhiSpec),
        hU (eventually_mem_ring hW (Function.uncurry c))] with p hT hB hF' hh hm o m1 hgMem10 hCoeff16 routing_lower_bound hCoeffMem51
      obtain ⟨o⟩ := o
      have hcMem : ∀ x y, c x y ∈ W Ω p := fun x y => hCoeffMem51 (x, y)
      obtain ⟨-, u, d, e1, e2⟩ := hT
      obtain ⟨h, h1, h0, hg⟩ := hh hm
      choose g g1 g2 using hg
      have ex : ∀ o : Option κ', ∃ a : Fin ν → W Ω p, ∑ j, (a j : Ω) • ψ j = o.elim h g ∧ o.elim h g ∈ F p := fun o => by
        cases o with
        | none => exact (hF' h h1).imp fun _ e => ⟨e, h1⟩
        | some i => exact (hF' _ (g1 i)).imp fun _ e => ⟨e, g1 i⟩
      choose a hFinsumEq2 fa using ex
      refine ⟨fun J => u (J ∘ Prod.snd), fun x y => ⟨c x y, hcMem x y⟩, fun x => limitForm _ (a x.1 x.2),
        fun J => (eq (fun v => T v.1 p v.2) _).trans (congrFun e1 _), fun _ _ => rfl, fun z => h0 ?_, fun y' => ?_, fun o j => ?_⟩
      · refine (congrArg (residueImage2 (W R p)) (hFinsumEq2 none).symm).trans ((reduce_sum_smul m1 (a none)).trans (Finset.sum_eq_zero fun j _ => ?_))
        exact (congrArg (· • residueImage2 (W R p) (ψ j)) (congrFun z (none, j))).trans (zero_smul _ _)
      · obtain ⟨i, l⟩ := y'
        have hMulLe63 : ∑ l, (∑ x : Option κ' × Fin ν, (a x.1 x.2 : Ω) * c x (i, l)) • φ l = g i - h * x₀ i :=
          (hc (fun x => a x.1 x.2) i).trans (congrArg₂ (fun s t => s - t * x₀ i) (hFinsumEq2 (some i)) (hFinsumEq2 none))
        have hFMem := (hF p _ (g1 i)).2
        have hMulMem := mul_mem (hF p _ h1).2 (hCoeff16 i)
        have hCoMem := (co hgMem10 routing_lower_bound (hMulLe63 ▸ sub_mem hFMem hMulMem)).2 (by rw [hMulLe63, reduce_sub3 hFMem hMulMem, reduce_mul4 (hF p _ h1).2 (hCoeff16 i), g2, sub_self]) l
        rw [reduce_sum3 _ fun x => mul_mem (a x.1 x.2).2 (hcMem x (i, l))] at hCoMem
        refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) hCoMem
        exact ((reduce_mul4 (a x.1 x.2).2 (hcMem x (i, l))).trans (congrArg₂ (· * ·) (reduce_coe2 (a x.1 x.2)) (reduce_of_mem2 (hcMem x (i, l))))).symm
      · have hMulLe63 : ∀ J : Fin r → Fin ν, limitForm (W Ω p) (u (J ∘ Prod.snd)) = d * columnMinorDet (B p) J := fun J =>
          (congrFun e2 _).trans (congrArg (d * ·) (Fin.prod_univ_one _))
        simp only [hMulLe63]
        exact spanDefect_eq_zero_of_mem_span d (B p) (e := limitForm (W Ω p) ∘ a o) (hB.2.1 ⟨a o, (hFinsumEq2 o).symm ▸ fa o, rfl⟩) J₀ j)
  have hRatioRel : ∀ i, ∑ j, a (some i, j) • ψ j = (∑ j, a (none, j) • ψ j) * x₀ i := fun i =>
    sub_eq_zero.1 ((hc a i).symm.trans (Finset.sum_eq_zero fun l _ => by rw [haRel, zero_smul]))
  have sp := fun o => mem_span_of_spanDefect_eq_zero ψ u0 (e := fun j => a (o, j)) (haReduce o)
  refine ⟨r, _, ∑ j, a (none, j) • ψ j, hLinAd, fun i => sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩),
    fun z => a0 (funext fun x => ?_), ?_, fun Λ _ _ => ?_⟩
  · rcases x with ⟨_ | i, j⟩
    · exact Fintype.linearIndependent_iff.1 li (fun j => a (none, j)) z j
    · exact Fintype.linearIndependent_iff.1 li (fun j => a (some i, j)) ((hRatioRel i).trans (by rw [z, zero_mul])) j
  · rintro _ (rfl | ⟨i, rfl⟩)
    · rw [mul_one]
      exact sp none
    · rw [← hRatioRel]
      exact sp (some i)
  obtain ⟨g, hG, e⟩ := pr (Fintype.card Λ)
  refine ⟨g, hG, fun L _ _ _ _ ι scale2 => ?_⟩
  have g1 := multivariateWronskian _ (fun i => T' ⟨_, i⟩) _ ((Fintype.equivFin Λ).symm.prodCongr (Equiv.refl _)) L ι scale2
  beta_reduce at g1
  rw [e, map_smul, ev_blockDetProduct] at g1
  have e2 : commutator3 (fun b => ∑ j, ad u J₀ b j • ψ j) ι = ∏ l : Λ, (Matrix.of fun a b => ∑ j, ad u J₀ b j • ι (l, a) (ψ j)).det := by
    simp only [commutator3, map_sum, map_smul]
  show Good Qbar t y ι m' c' b' (g • commutator3 (fun b => ∑ j, ad u J₀ b j • ψ j) ι)
  rw [e2, ← (Fintype.equivFin Λ).symm.prod_comp]
  exact g1

theorem reg2 {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {n m : ℕ} (e : Fin n ≃ σ)
    {D : σ → Derivation k K K} {g : K} (h : GT.Regular2 (D ∘ e) m g) : g ∈ inWidth D m := mem_weightedDerivationSpace_iff.2 fun O o => by
  obtain ⟨a, u, rfl⟩ := h O o.1 o.2
  refine ⟨fun i => u (e.symm i), fun i => (u _).2, ?_⟩
  have e1 : (Matrix.of fun i j => (D ∘ e) i (u j : K)).det = map_log_jacobian_det D fun i => (u (e.symm i) : K) := by
    refine Eq.trans (congrArg Matrix.det ?_) (Matrix.det_submatrix_equiv_self e _)
    ext a b
    exact congrArg (fun x => D (e a) (u x : K)) (e.symm_apply_apply b).symm
  rw [e1, map_mul, map_pow]
  exact mul_le_mul_left (O.valuation_le_one a) _

end UniformPoints2.UniformTransfer.V
