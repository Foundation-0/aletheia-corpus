/- Reading edition
Bounds iterated budget functions by fast-growing iterates and combines valuation estimates
on products of conjugates to obtain height-conductor bounds and reduction results.
-/

import P.AdditionalResults.B.BlockMonomialProductFactorization
import P.UniformPoints.I.IteratedAckermannBounds

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.LieEnvelopeDimension.V
open IntermediateField GT BoundContext Set UniformBounds2 UniformBounds2.ProductEmbeddingReduction
open UniformPoints2.W (ackIterate Control)
open Fintype (card)
theorem exists_maximal_step {τ : Type} [Fintype τ] (p : ℕ → Set τ → Prop) (h : ∀ i, p i ∅) : ∃ i ≤ card τ, ∃ A, p (i + 1) A ∧ ∀ a ∉ A, ¬ p i (insert a A) := by
  by_contra! q
  have : ∀ j ≤ card τ + 1, ∃ A : Set τ, A.ncard = j ∧ p (card τ + 1 - j) A := fun j l => by
    induction j with
    | zero => exact ⟨∅, ncard_empty _, h _⟩
    | succ j ih =>
      obtain ⟨A, e, a⟩ := ih (by omega)
      obtain ⟨b, n, c⟩ := q (card τ - j) (by omega) A (by rwa [show card τ - j + 1 = card τ + 1 - j by omega])
      exact ⟨_, by rw [ncard_insert_of_notMem n, e], by rwa [Nat.add_sub_add_right]⟩
  obtain ⟨A, e, -⟩ := this _ le_rfl
  have := ncard_le_card A
  rw [Nat.card_eq_fintype_card] at this
  omega
def growthStep (C : ℕ → ℕ) (m c N : ℕ) : ℕ := ((C N + 1) * m + m + (c * (C N + 1) + c)) * N
theorem le_growth2 (C : ℕ → ℕ) {m : ℕ} (h : 0 < m) (c N : ℕ) : N ≤ growthStep C m c N := Nat.le_mul_of_pos_left _ (by omega)
theorem le_iterate_growth (C : ℕ → ℕ) {m : ℕ} (h : 0 < m) (c N i : ℕ) : N ≤ (growthStep C m c)^[i] N := Function.id_le_iterate_of_id_le (le_growth2 C h c) i N
theorem pow_bound_le_counting_bound {P D V : ℕ → ℕ} (hP : ∀ s, P s ≤ ackIterate 6 (100 ^ 1) s) (hD : ∀ s, D s ≤ ackIterate 6 (100 ^ 1) s) (hV : ∀ s, V s ≤ ackIterate 6 (100 ^ 1) s) {s q d m r i : ℕ} (h : q + d ≤ s) (m0 : 0 < m) (hm : m ≤ 2 ^ 2 ^ (d + 14))
    (hr : r ≤ D (s + m)) (hi : i ≤ q) : (growthStep (fun N => V (P (N * N) + P (N * N) * D (P (N * N) + N))) m ((s + q + 1) * m))^[i + 1] (s + m + (s + q + 1) * m + r + 4) * r ≤ ackIterate 6 (100 ^ 3 * (s + 1)) s := by
  have a1 : Control 6 4 s m := hm.trans (Control.pow Control.discriminant_estimates_le_bound (Control.pow Control.discriminant_estimates_le_bound (Control.add Control.pairSub Control.discriminant_estimates_le_bound)))
  have a2 : Control 6 5 s (s + m) := Control.add Control.pairSub a1
  have a3 : Control 6 107 s (s + m + (s + q + 1) * m + r + 4) := Control.succ_of_scale_by_q (Control.add (Control.add a2 (Control.mul (Control.succ_of_scale_by_q (Control.add Control.pairSub Control.pairSub)) a1)).mono (hr.trans (Control.map_mem2 (hD _) a2)))
  generalize (s + q + 1) * m = c at a3 ⊢
  generalize e : growthStep _ m c = f
  have hIterBound17 := fun i => e ▸ le_iterate_growth _ m0 c (s + m + c + r + 4) i
  have hLinearApproach := Control.map_mem2 (Control.of_recurrence (k := 6) (j := 400) (fun i => f^[i] (s + m + c + r + 4)) (fun i => by
    have := hIterBound17 i
    rw [Function.iterate_succ_apply']
    generalize f^[i] _ = N at this ⊢
    have hLinearP : Control 6 101 N (P (N * N)) := Control.map_mem2 (hP _) (Control.mul (j := 0) Control.pairSub Control.pairSub)
    have hLinearD : Control 6 202 N (D (P (N * N) + N)) := Control.map_mem2 (hD _) (Control.add hLinearP Control.pairSub)
    have hLinearV : Control 6 305 N (V (P (N * N) + P (N * N) * D (P (N * N) + N)) + 1) := Control.succ_of_scale_by_q (Control.map_mem2 (hV _) (Control.add (j := 203) hLinearP.mono (Control.mul hLinearP.mono hLinearD)))
    exact e ▸ (Control.mul (Control.add (Control.add (Control.mul hLinearV Control.pairSub) Control.pairSub) (Control.add (Control.mul Control.pairSub hLinearV) Control.pairSub)) Control.pairSub).mono) (i + 1)) a3
  exact (Control.mul hLinearApproach (le_trans (by have := hIterBound17 (i + 1); omega) hLinearApproach)).mono (by omega)
section
variable {F B L σ ι : Type} [Field F] [Field B] [Field L] [Algebra F B]
theorem growthRate {U : Submodule F B} (f : U.FG) {r : ℕ} {ψ : Fin r → B} (li : LinearIndependent F ψ) (h : ∀ i, ψ i ∈ U) : r ≤ Module.finrank F U := by
  have := Module.Finite.iff_fg.2 f
  simpa using (LinearIndependent.of_comp U.subtype (v := fun i => (⟨ψ i, h i⟩ : U)) li).fintype_card_le_finrank
theorem aeval_mem_pow_of_totalDegree_le {U : Submodule F B} (h1 : 1 ∈ U) {u : σ → B} (h : ∀ i, u i ∈ U) {p : MvPolynomial σ F} {C : ℕ} (d : p.totalDegree ≤ C) : MvPolynomial.aeval u p ∈ U ^ C := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine sum_mem fun α a => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (pow_le_pow_right' (Submodule.one_le.2 h1) ((MvPolynomial.le_totalDegree a).trans d) ?_)
  rw [Finsupp.sum]
  induction α.support using Finset.cons_induction with
  | empty => simp
  | cons i s n ih => rw [Finset.prod_cons, Finset.sum_cons, pow_add]; exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (h i) _) ih
theorem valuation_map_le_of_comap (α : B →+* L) (O : ValuationSubring L) {a b : B} (h : (O.comap α).valuation a ≤ (O.comap α).valuation b) : O.valuation (α a) ≤ O.valuation (α b) :=
  let ⟨c, e⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 h; (O.valuation_le_iff _ _).2 ⟨⟨α c, c.2⟩, (map_mul α _ _).symm.trans (congrArg α e)⟩
theorem etaleChart_map_and_adjoin {K' : Type} [Field K'] [Algebra K' L] (β : F →+* K') (α : B →+* L) (h : ∀ a, algebraMap K' L (β a) = α (algebraMap F B a)) {θ : B} :
    (adjoin F {θ} = ⊤ → ∀ x, α x ∈ adjoin K' {α θ}) ∧ ∀ (O : ValuationSubring L) χ, IsEtaleGenerator (O.comap α) θ χ → IsEtaleGenerator O (α θ) (χ.map β) := by
  have ev : ∀ (p : Polynomial F) (x : B), α (Polynomial.aeval x p) = Polynomial.aeval (α x) (p.map β) := fun p x => Polynomial.map_aeval_eq_aeval_map (RingHom.ext h) p x
  refine ⟨fun e x => (adjoin_le_subfield F {θ} (K := (adjoin K' {α θ}).toSubfield.comap α) (range_subset_iff.2 fun c => ?_) (singleton_subset_iff.2 (mem_adjoin_simple_self _ _))) (e.ge trivial),
    fun O χ ⟨a, b, c, d⟩ => ⟨a.map β, by rw [← ev, b, map_zero], fun n => by rw [Polynomial.coeff_map, h]; exact c n, ?_⟩⟩
  · exact show α _ ∈ adjoin K' {α θ} from h c ▸ IntermediateField.algebraMap_mem _ _
  · rw [Polynomial.derivative_map, ← ev, ← O.valuation.map_one, ← α.map_one]
    exact le_antisymm (valuation_map_le_of_comap α O (d.trans (map_one _).symm).le) (valuation_map_le_of_comap α O (d.trans (map_one _).symm).ge)
variable (F) in
def HasPrimitiveChart [Fintype σ] [Fintype ι] (u : σ → B) (b : ι → B) (C : ℕ) : Prop := ∃ (p : MvPolynomial σ F) (θ φ : B) (χ : Polynomial (adjoin F (range u))), MvPolynomial.aeval u p ≠ 0 ∧ p.totalDegree ≤ C ∧
  adjoin (adjoin F (range u)) {θ} = ⊤ ∧ φ ≠ 0 ∧ ∀ O, Over F O → O.valuation φ * ht b O ≤ ht u O ^ C ∧ ((∀ i, u i ∈ O) → O.valuation (MvPolynomial.aeval u p) = 1 → IsEtaleGenerator O θ χ)
theorem height_conductor_bound_of_product {Λ P Q : Type} [Algebra F L] [Fintype σ] [DecidableEq σ] [Fintype Λ] [Fintype Q] {D : σ → Derivation F L L} {O : ValuationSubring L} (o : Over F O) {m c C : ℕ}
    (α : Λ ⊕ Fin (c * C + c) → B →ₐ[F] L) (ρ : P → B) (x : Q → L) {f v : Λ ⊕ Fin (c * C + c) → L} (v0 : ∀ l, v l ≠ 0) (h2 : ∀ l, ∃ f' ∈ Submodule.span F (range ρ) ^ C, α l f' = f l * v l)
    {G : L} {h : O.ValueGroup} (g1 : HasLogJacobianValuationBound D O m G (h ^ c)) (g2 : ∀ q, HasLogJacobianValuationBound D O m (G * x q) (h ^ c)) (hProdBound12 : ∀ π : _ → P, HasLogJacobianValuationBound D O m (G * ∏ l, α l (ρ (π l))) (h ^ c))
    (hb : ∀ l, h ≤ O.valuation (v (.inr l))) : HasLogJacobianValuationBound D O (C * m + m) (G ^ C * (∏ l, f l) * G) (ht x O * ∏ l, O.valuation (v (.inl l)))⁻¹ := by
  obtain ⟨u, hu, u0, huSpec⟩ := exists_mem_valuation_eq_height x O
  have h1 : HasLogJacobianValuationBound D O m (G * u) (h ^ c) := by
    rcases hu with e | ⟨π, e⟩
    · rw [e, mul_one]; exact g1
    · rw [← e]; exact g2 π
  choose f' hf' hFactorEq17 using h2
  have h3 : HasLogJacobianValuationBound D O (C * m) (G ^ C * ∏ l, α l (f' l)) ((h ^ c) ^ C) := pow_le_boundedSubmodule (o := o) le_rfl C (pow_mul_prod_mem_pow α ρ G (boundedSubmodule2 D m (h ^ c) F o) hProdBound12 C f' hf')
  have h4 := (h3.mul h1).smul (g' := (u * ∏ l, v l)⁻¹) (γ' := (ht x O * ∏ l, O.valuation (v (.inl l)))⁻¹) (by
    rw [map_inv₀, map_mul, map_prod, huSpec, Fintype.prod_sum_type, ← pow_mul, ← pow_add]
    refine inv_mul_le_inv_of_le ?_ (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero _).2 (v0 _))
    have := Finset.pow_card_le_prod Finset.univ (fun l => O.valuation (v (.inr l))) _ fun l _ => hb l
    rwa [Finset.card_univ, Fintype.card_fin] at this)
  rwa [Finset.prod_congr rfl fun l _ => hFactorEq17 l, inv_mul_prod_cancel _ _ _ u0 v0] at h4
theorem one2 [Algebra F L] [Fintype σ] [Fintype ι] {U : Submodule F B} (h1 : 1 ∈ U) {u : σ → B} (h : ∀ i, u i ∈ U) {b : ι → B} {C : ℕ} {f φ : B} (hfNe34 : f ≠ 0) (hf : f ∈ U ^ C) (hPhiNe11 : φ ≠ 0)
    (α : B →ₐ[F] L) {O : ValuationSubring L} {w : Option σ → L} (e : ∀ a, w a = α (a.elim f⁻¹ u)) {b' : ι → L} (e' : ∀ i, α (b i) = b' i)
    (d : (O.comap (α : B →+* L)).valuation φ * ht b _ ≤ ht u _ ^ C) : (∃ v ≠ 0, (∃ f' ∈ U ^ (C + 1), α f' = α f * v) ∧ O.valuation v = ht w O) ∧
      ∃ v ≠ 0, (∃ f' ∈ U ^ (C + 1), α f' = α φ * v) ∧ ht b' O ≤ O.valuation v := by
  have m : ∀ a ∈ U ^ C, ∀ b ∈ U, a * b ∈ U ^ (C + 1) := fun a p b q => pow_succ U C ▸ Submodule.mul_mem_mul p q
  constructor
  · obtain ⟨v, hWitness, v0, ev⟩ := exists_mem_valuation_eq_height w O
    refine ⟨v, v0, ?_, ev⟩
    rcases hWitness with rfl | ⟨_ | a, rfl⟩
    · exact ⟨_, m _ hf _ h1, by rw [map_mul, map_one]⟩
    · exact ⟨_, Submodule.pow_mem_pow _ h1 _, by rw [e, ← map_mul, one_pow]; exact congrArg α (mul_inv_cancel₀ hfNe34).symm⟩
    · exact ⟨_, m _ hf _ (h a), by rw [map_mul, e]; rfl⟩
  · obtain ⟨v, hWitness, v0, ev⟩ := exists_mem_valuation_eq_height u (O.comap (α : B →+* L))
    have q : ∀ a, (O.comap (α : B →+* L)).valuation a ≤ ht b _ → O.valuation (α a) ≤ O.valuation (α (v ^ C / φ)) := fun a q => valuation_map_le_of_comap (α : B →+* L) O (by
      rw [map_div₀, le_div_iff₀ ((Valuation.pos_iff _).2 hPhiNe11), map_pow, ev, mul_comm]
      exact (mul_le_mul' le_rfl q).trans d)
    refine ⟨α (v ^ C / φ), (map_ne_zero α).2 (div_ne_zero (pow_ne_zero _ v0) hPhiNe11), ⟨_, m _ (Submodule.pow_mem_pow _ (show v ∈ U from ?_) _) _ h1, by rw [← map_mul, mul_div_cancel₀ _ hPhiNe11, mul_one]⟩,
      ht_le_of_forall_valuation_le (by simpa using q 1 ((map_one _).trans_le (one_le_height7 _ _))) fun i => e' i ▸ q _ (valuation_le_inv_height _ _ i)⟩
    rcases hWitness with rfl | ⟨a, rfl⟩
    exacts [h1, h a]
end
set_option maxHeartbeats 400000 in
theorem reduction_main (hP : GenericCompositumExists) (hD : GeneralTypeOfHeightBounds) (hC : ProductEmbeddingStructure) {F Ω R B σ₀ : Type} [Field F] [CharZero F] [Field Ω] [Field R] [Field B] [Algebra F Ω] [Algebra Ω R] [Algebra F R]
    [IsScalarTower F Ω R] [Algebra Ω B] [Algebra F B] [IsScalarTower F Ω B] [Fintype σ₀] (hFinGen3 : FinitelyGeneratedExtension Ω R) (ge : FinitenessOverClosure Ω R) {r : ℕ} {ψ : Fin r → R} (bi : RatioGeneratingBasis Ω ψ)
    {m l s C : ℕ} (c : ℕ) (hm : 0 < m) (b : Fin l → Ω) (hs : 4 ≤ s) (j : Fin s × Fin r → R →ₐ[Ω] B) (pj : IsIndependentCompositum j) (al : Algebra.IsAlgebraic (Φ F ψ j) B) {u : σ₀ → B}
    (hu : ∀ i, ∃ π : Equiv.Perm _, commutator3 ψ (j ∘ π) / commutator3 ψ j = u i) (hSpanCert : HasPrimitiveChart F u (algebraMap Ω B ∘ b) C) :
    ForAllIndependentEmbeddings F Ω R (((Fin ((C + 1) * m + m) ⊕ Fin (c * (C + 1) + c)) × Fin s) × Fin r) fun L _ _ _ _ ι => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → L) (D : σ → Derivation F L L)
      (g : Ω), g ≠ 0 → TranscendenceBasisWithDualDerivations z D → (∀ π : Equiv.Perm _, TaggedIndex D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) (g • commutator3 ψ (ι ∘ π))) → GeneralType2 F (Φ F ψ ι) ∧ Algebra.IsAlgebraic (Φ F ψ ι) L := by
  intro L _ _ _ _ ι hFix8 σ _ _ z D g hGSpec22 hDSpec hg
  obtain ⟨hCBound19, -⟩ := hC F Ω R hFinGen3 ge r ψ bi _ B j pj
  obtain ⟨p, θ, φ, χ, hfNe34, dp, hPhiSpec2, hPhiNe11, hSpanCert⟩ := hSpanCert
  have h1 : (1 : B) ∈ Submodule.span F (range fun π : Equiv.Perm (Fin s × Fin r) => commutator3 ψ (j ∘ π) / commutator3 ψ j) := Submodule.subset_span ⟨1, by simp only [Equiv.Perm.coe_one, Function.comp_id, div_self hCBound19]⟩
  have h2 := fun i => Submodule.subset_span (R := F) (mem_range.2 (hu i))
  have le : adjoin F (range u) ≤ Φ F ψ j := adjoin.mono _ _ _ (range_subset_iff.2 hu)
  have pos : 0 < (C + 1) * m + m := Nat.add_pos_right _ hm
  obtain ⟨hFix, -⟩ := hC F Ω R hFinGen3 ge r ψ bi _ L ι hFix8
  choose α β hα cα hβ using exists_compatible_algHom_extension (F := F) hP hC hFinGen3 ge bi pj hFix8
  have im := fun l => etaleChart_map_and_adjoin ((β l).comp (IntermediateField.inclusion le).toRingHom) (α l : B →+* L) (fun a => hβ l (IntermediateField.inclusion le a)) (θ := θ)
  have top : ∀ l, adjoin (Φ F ψ ι) {(α l : B →+* L) θ} = ⊤ := fun l => gen hC hFinGen3 ge bi hs hFix8 l _ fun i a =>
    (congrArg (· ∈ adjoin (Φ F ψ ι) {(α l : B →+* L) θ}) (hα l i a)).mp ((im l).1 hPhiSpec2 (j i a))
  have hOverComap : ∀ l {O}, Over F O → Over F (O.comap (α l : B →+* L)) := fun l O o a => show α l _ ∈ O from (α l).commutes a ▸ o a
  have a0 : IsIntegral (Φ F ψ ι) ((α (.inl ⟨0, pos⟩) : B →+* L) θ) := (al.isAlgebraic θ).isIntegral.map_of_comp_eq (β _) _ (RingHom.ext (hβ _))
  have hIntegral := isAlgebraic_of_adjoin_root_eq_top (top _) (minpoly.monic a0) (minpoly.aeval _ _)
  obtain ⟨x, hx⟩ : ∃ x : Equiv.Perm (((Fin ((C + 1) * m + m) ⊕ Fin (c * (C + 1) + c)) × Fin s) × Fin r) → Φ F ψ ι, ∀ π, algebraMap _ L (x π) = commutator3 ψ (ι ∘ π) / commutator3 ψ ι :=
    ⟨fun π => ⟨commutator3 ψ (ι ∘ π) / commutator3 ψ ι, subset_adjoin _ _ ⟨π, rfl⟩⟩, fun _ => rfl⟩
  have hAdjoin : adjoin F (range x) = ⊤ := adjoin_range_lift_eq_top (E := Φ F ψ ι) rfl x (range_subset_iff.2 fun π => ⟨π, hx π⟩)
  obtain ⟨w, hw⟩ : ∃ w : Option σ₀ → Φ F ψ j, ∀ a, algebraMap _ B (w a) = a.elim (MvPolynomial.aeval u p)⁻¹ u := ⟨fun a => a.elim
    ⟨_, le (inv_mem (algebra_adjoin_le_adjoin F _ ((Algebra.adjoin_range_eq_range_aeval F u).ge ⟨p, rfl⟩)))⟩ fun i => ⟨_, le (subset_adjoin _ _ ⟨i, rfl⟩)⟩, fun a => by cases a <;> rfl⟩
  have hBetaEq : ∀ l a, algebraMap _ L (β l (w a)) = α l (a.elim (MvPolynomial.aeval u p)⁻¹ u) := fun l a => (hβ l _).trans (congrArg (α l) (hw a))
  have hNeZero : g • commutator3 ψ ι ≠ 0 := smul_ne_zero hGSpec22 hFix
  have hProdNeZero : (g • commutator3 ψ ι) ^ (C + 1) * (∏ l, α l (l.elim (fun _ => MvPolynomial.aeval u p) fun _ => φ)) * (g • commutator3 ψ ι) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hNeZero) (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero (α l)).2 (by cases l; exacts [hfNe34, hPhiNe11]))) hNeZero
  refine ⟨hD F (Φ F ψ ι) L σ _ _ z D x _ (fun l a => β (.inl l) (w a)) _ hDSpec (isAlgebraic_adjoin_of_eq_top hAdjoin) hIntegral pos hProdNeZero (fun l => ⟨_, _, top _, fun O o h => (im (.inl l)).2 O χ ?_⟩) fun O o => ?_, hIntegral⟩
  · have h : ∀ a : Option σ₀, a.elim (MvPolynomial.aeval u p)⁻¹ u ∈ O.comap (α (.inl l) : B →+* L) := fun a => show α _ _ ∈ O from hBetaEq _ a ▸ h a
    have o := hOverComap (.inl l) o
    generalize O.comap (α (.inl l) : B →+* L) = O at h o ⊢
    refine (hSpanCert O o).2 (fun i => h (some i)) (le_antisymm ((O.valuation_le_one_iff _).2 (MvPolynomial.eval₂_mem (fun _ _ => o _) fun i => h (some i))) ?_)
    have := (O.valuation_le_one_iff _).2 (h none)
    rwa [Option.elim, map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 hfNe34)] at this
  have h0 : ∀ π : Equiv.Perm _, HasLogJacobianValuationBound D O m (g • commutator3 ψ ι * (commutator3 ψ (ι ∘ π) / commutator3 ψ ι)) (ht (algebraMap Ω L ∘ b) O ^ c) := fun π => by
    rw [smul_mul_assoc, mul_div_cancel₀ _ hFix]
    exact hg π O o
  have h3 : HasLogJacobianValuationBound D O m (g • commutator3 ψ ι) (ht (algebraMap Ω L ∘ b) O ^ c) := by
    have := hg 1 O o
    rwa [Equiv.Perm.coe_one, Function.comp_id] at this
  have q := fun l => one2 h1 h2 hfNe34 (aeval_mem_pow_of_totalDegree_le h1 h2 dp) hPhiNe11 (α l) (w := algebraMap _ L ∘ fun a => β l (w a)) (hBetaEq l) (b' := algebraMap Ω L ∘ b) (fun i => cα l (b i)) (hSpanCert _ (hOverComap l o.2)).1
  choose v v0 v1 v2 using fun l => (q (.inl l)).1
  choose v' w0 hWidthBound two_mul_dist_le_of_geodesics using fun l => (q (.inr l)).2
  simp only [← v2]
  exact height_conductor_bound_of_product o.2 α _ (algebraMap _ L ∘ x) (v := Sum.elim v v') (Sum.forall.2 ⟨v0, w0⟩) (Sum.forall.2 ⟨v1, hWidthBound⟩) h3
    (fun π => by rw [Function.comp_apply, hx]; exact h0 π) (fun π => by rw [prod_map_monoElt_ratio α hα π]; exact h0 _) two_mul_dist_le_of_geodesics
theorem fin (hF : DualDerivationsAndJacobianChange) (hR : BoundedSeminormKernelGenerators) (hP : GenericCompositumExists) (hD : GeneralTypeOfHeightBounds) (hN : generalTypePureTranscendentalDescent) (hC : ProductEmbeddingStructure) {k Ω R τ κ : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R]
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] {t : τ → Ω} {y : κ → R} (hFinGenBase : FinitelyGeneratedExtension k Ω) (tb : IsTranscendenceBasis k t) (hFinGen3 : FinitelyGeneratedExtension Ω R) (ty : IsTranscendenceBasis Ω y) (ge : FinitenessOverClosure Ω R)
    {m c r l N₀ : ℕ} (hm : 0 < m) {b : Fin l → Ω} (hRangeSub8 : range b ⊆ range t) {ψ : Fin r → R} (bi : RatioGeneratingBasis Ω ψ)
    (hb : ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), ForAllIndependentEmbeddings k Ω R (Λ × Fin r) fun _ _ _ _ _ ι => Good k t y ι m c b (g • commutator3 ψ ι)) (h4 : 4 ≤ N₀) (C : ℕ → ℕ)
    (hB : ∀ N ≥ N₀, ∀ (A : Set τ) [Fintype ↥Aᶜ] (F : IntermediateField k Ω), F = adjoin k (t '' A) → ForAllIndependentEmbeddings F Ω R (Fin N × Fin r) fun B _ _ _ _ j => let z := Z (fun i : ↥Aᶜ => t i) y j
      Algebra.IsAlgebraic (adjoin Ω (Φ F ψ j : Set B)) B ∧ ∀ D, TranscendenceBasisWithDualDerivations (k := F) z D → ∀ u : ↥Aᶜ ⊕ (Fin N × Fin r) × κ → B, IsTranscendenceBasis F u →
        (∀ i, ∃ g g', TaggedIndex D m (fun O => ht z O ^ c) g ∧ TaggedIndex D m (fun O => ht z O ^ c) g' ∧ g / g' = u i) → HasPrimitiveChart F u z (C N)) :
    ∃ i ≤ card τ, ForAllIndependentEmbeddings k Ω R (Fin ((growthStep C m c)^[i + 1] N₀ * r)) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, GeneralType2 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L := by
  classical
  have := charZero_of_algebra k Ω
  obtain ⟨i, hi, A, hASpec, hMain41⟩ := exists_maximal_step (fun i A => ∀ (Λ : Type) [Fintype Λ], card Λ ≤ (growthStep C m c)^[i] N₀ → ForAllIndependentEmbeddings k Ω R (Λ × Fin r) fun L _ _ _ _ ι => AlgebraicIndepOn (Φ k ψ ι) (algebraMap Ω L ∘ t) A)
    fun _ Λ _ _ L _ _ _ _ ι _ => algebraicIndependent_empty_type
  refine ⟨i, hi, ?_⟩
  have h5 := le_iterate_growth C hm c N₀ i
  rw [Function.iterate_succ_apply'] at hASpec ⊢
  generalize (growthStep C m c)^[i] N₀ = N at hASpec hMain41 h5
  obtain ⟨F, n, s, e, hs, top, hTb, hTranscendenceBasis⟩ := cut2 tb A
  have hFAdjoin : F = adjoin k (t '' A) := by
    rw [← F.lift_top, ← top, lift_adjoin, ← range_comp, image_eq_range, ← e.surjective.range_comp]
    exact congrArg (adjoin k <| range ·) (funext hs)
  have := charZero_of_algebra k F
  have hAlgMem : ∀ (L : Type) [Field L] [Algebra Ω L], ∀ i ∈ A, algebraMap Ω L (t i) ∈ range (algebraMap F L) := fun L _ _ i hi =>
    ⟨s (e.symm ⟨i, hi⟩), congrArg (algebraMap Ω L) ((hs _).trans (by rw [e.apply_symm_apply]))⟩
  have hAlg : ∀ (L : Type) [Field L] [Algebra Ω L] (E : IntermediateField F L), ∀ i ∈ A, IsAlgebraic E (algebraMap Ω L (t i)) := fun L _ _ E i hi => by
    obtain ⟨a, ha⟩ := hAlgMem L i hi
    exact isAlgebraic_of_mem (ha ▸ E.algebraMap_mem a)
  have hUniformBound : ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ForAllIndependentEmbeddings k Ω R (Λ × Fin r) fun L _ _ _ _ ι => ∃ g ≠ (0 : Ω), ∃ D, TranscendenceBasisWithDualDerivations (k := F) (Z (fun i : ↥Aᶜ => t i) y ι) D ∧
      ∀ π : Equiv.Perm _, TaggedIndex D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) (g • commutator3 ψ (ι ∘ π)) := fun Λ _ _ L _ _ _ _ ι hFix8 => by
    obtain ⟨g, hGSpec22, hg⟩ := hb Λ
    obtain ⟨fL, -, -, hLAlg, -⟩ := hP.2 Ω R hFinGen3 ge L _ ι hFix8
    have hFinGenKL : FinitelyGeneratedExtension k L := FinitelyGeneratedExtension.trans hFinGenBase fL
    obtain ⟨D', hDPrime4, -⟩ := (hF F L (FinitelyGeneratedExtension.top F hFinGenKL) _ (Z (fun i : ↥Aᶜ => t i) y ι) (isTranscendenceBasis_sum_elim hTranscendenceBasis (hLAlg κ y ty))).1
    refine ⟨g, hGSpec22, D', hDPrime4, fun π O o => ?_⟩
    obtain ⟨-, -, -, hPermComp, -⟩ := hP.2 Ω R hFinGen3 ge L _ (ι ∘ π) (generic_family_comp_equiv hFix8 π)
    obtain ⟨D₁, f₁, -⟩ := (hF k L hFinGenKL _ (Z t y (ι ∘ π)) (isTranscendenceBasis_sum_elim tb (hPermComp κ y ty))).1
    let ε := (Function.Embedding.subtype (· ∈ Aᶜ)).sumMap (π.symm.toEmbedding.prodMap (Function.Embedding.refl κ))
    have e1 : Z t y (ι ∘ π) ∘ ε = Z (fun i : ↥Aᶜ => t i) y ι := funext (by
      rintro (i | ⟨q, a⟩)
      · rfl
      · exact congrArg (fun q => ι q (y a)) (π.apply_symm_apply q))
    have e2 : ∀ i ∉ range ε, Z t y (ι ∘ π) i ∈ range (algebraMap F L) := by
      rintro (i | ⟨q, a⟩) h
      · exact hAlgMem L i (by_contra fun hi => h ⟨.inl ⟨i, hi⟩, rfl⟩)
      · exact (h ⟨.inr (π q, a), congrArg (fun q => Sum.inr (q, a)) (π.symm_apply_apply q)⟩).elim
    exact ((hR k F L _ _ _ D₁ D' ε f₁ (by rw [e1]; exact hDPrime4) e2).2 O o _ _ _).1 (hg L _ (generic_family_comp_equiv hFix8 π) D₁ f₁ O o.dropUnit)
  obtain ⟨B, _, _, j, pj⟩ := hP.1 Ω R hFinGen3 (Fin N × Fin r)
  obtain ⟨hCBound19, le, -⟩ := hC F Ω R hFinGen3 ge r ψ bi (Fin N) B j pj
  have ev : ∀ i, IsAlgebraic (Φ F ψ j) (algebraMap Ω B (t i)) := fun i => by
    by_cases hi : i ∈ A
    · exact hAlg B _ i hi
    refine by_contra fun q => hMain41 i hi fun Λ _ hs L _ _ _ _ ι hFix8 => by_contra fun nd => q ?_
    obtain ⟨ε⟩ : Nonempty (Λ × Fin r ↪ Fin N × Fin r) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin N]; exact Nat.mul_le_mul_right _ hs)
    obtain ⟨-, -, -, -, -, -, hPLast⟩ := hP.2 Ω R hFinGen3 ge L _ ι hFix8
    obtain ⟨α, hα⟩ := hPLast B _ j ε pj
    have n1 : IsAlgebraic (adjoin (Φ k ψ ι) ((algebraMap Ω L ∘ t) '' A)) (algebraMap Ω L (t i)) :=
      isAlgebraic_adjoin_iff.2 (by_contra fun h => nd ((AlgebraicIndepOn.insert_iff hi).2 ⟨hASpec Λ (hs.trans (le_growth2 C hm c N)) L ι hFix8, h⟩))
    have a1 : ∀ a : Φ k ψ ι, IsAlgebraic (Φ F ψ j) ((α : L →+* B) (algebraMap _ L a)) := fun a =>
      isAlgebraic_of_mem (le Λ ε (map_mem_monoElt_adjoin ψ (α.restrictScalars F) (j' := j ∘ ε) hα a (mem_adjoin_of_scalar_tower ψ F ι a a.2)))
    have a2 : ∀ a ∈ (algebraMap Ω L ∘ t) '' A, IsAlgebraic (Φ F ψ j) ((α : L →+* B) a) := by
      rintro _ ⟨i', h, rfl⟩
      exact (congrArg (IsAlgebraic (Φ F ψ j)) (α.commutes (t i'))).mpr (hAlg B _ i' h)
    exact (congrArg (IsAlgebraic (Φ F ψ j)) (α.commutes (t i))).mp (isAlgebraic_image_of_algebraic_over_adjoin (α : L →+* B) a1 a2 n1)
  obtain ⟨hIterBound17, hB⟩ := hB N h5 A F hFAdjoin B j pj
  have al : Algebra.IsAlgebraic (Φ F ψ j) B := by
    have a1 : ∀ d : k, IsAlgebraic (Φ F ψ j) (algebraMap Ω B (algebraMap k Ω d)) := fun d => isAlgebraic_of_mem ((Φ F ψ j).algebraMap_mem (algebraMap k F d))
    have a3 : ∀ a : Ω, IsAlgebraic (Φ F ψ j) (RingHom.id B (algebraMap Ω B a)) := fun a => isAlgebraic_image_of_algebraic_over_adjoin (algebraMap Ω B) a1 (forall_mem_range.2 ev) (tb.isAlgebraic_field.isAlgebraic a)
    exact ⟨fun x => isAlgebraic_image_of_algebraic_over_adjoin (RingHom.id B) a3 (fun x hx => isAlgebraic_of_mem hx) (hIterBound17.isAlgebraic x)⟩
  obtain ⟨g, hGSpec22, D, hDSpec2, hg⟩ := by
    letI := ((algebraMap Ω B).comp (algebraMap k Ω)).toAlgebra
    exact @hUniformBound (Fin N) _ _ B _ _ _ (.of_algebraMap_eq fun _ => rfl) j pj
  have hz : ∀ O, Over F O → ht (algebraMap Ω B ∘ b) O ≤ ht (Z (fun i : ↥Aᶜ => t i) y j) O := fun O o => ht_le_of_forall_valuation_le (one_le_height7 _ _) fun a => by
    obtain ⟨i, e⟩ := hRangeSub8 ⟨a, rfl⟩
    rw [Function.comp_apply, ← e]
    by_cases hi : i ∈ A
    · obtain ⟨d, e⟩ := hAlgMem B i hi
      exact ((O.valuation_le_one_iff _).2 (e ▸ o d)).trans (one_le_height7 _ _)
    · exact valuation_le_inv_height (Z (fun i : ↥Aᶜ => t i) y j) O (.inl ⟨i, hi⟩)
  have := isAlgebraic_adjoin_iff_top.1 al
  obtain ⟨S, hS, hSBasis⟩ := exists_isTranscendenceBasis_subset (R := F) (range fun π : Equiv.Perm (Fin N × Fin r) => commutator3 ψ (j ∘ π) / commutator3 ψ j)
  obtain ⟨η⟩ := Cardinal.eq.1 (hDSpec2.tb.cardinalMk_eq hSBasis)
  have hu := fun i => hS (η i).2
  have hg' := fun π O (o : IsDiscreteValuationRingOver F O) => (hg π O o).mono (pow_le_pow_left' (hz O o.2) c)
  obtain ⟨p, θ, φ, χ, hLinearP, hLinearD, hLinearV, hBSpec, hBLast⟩ := hB D hDSpec2 _ (hSBasis.comp_equiv η) fun i => let ⟨π, e⟩ := hu i; ⟨_, _, hg' π, hg' 1, by
    rw [Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 hGSpec22)]; exact e⟩
  have hMain41 := reduction_main hP hD hC hFinGen3 ge bi c hm b (h4.trans h5) j pj al hu ⟨p, θ, φ, χ, hLinearP, hLinearD, hLinearV, hBSpec, fun O o => ⟨(mul_le_mul' le_rfl (hz O o)).trans (hBLast O o).1, (hBLast O o).2⟩⟩
  intro L _ _ _ _ ι₀ p₀
  have cd : card ((Fin ((C N + 1) * m + m) ⊕ Fin (c * (C N + 1) + c)) × Fin N) = growthStep C m c N := by simp [growthStep]
  obtain ⟨ι, hFix8⟩ : ∃ ι : ((Fin ((C N + 1) * m + m) ⊕ Fin (c * (C N + 1) + c)) × Fin N) × Fin r → R →ₐ[Ω] L, IsIndependentCompositum ι :=
    ⟨_, generic_family_comp_equiv p₀ (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, cd, Fintype.card_fin]))⟩
  obtain ⟨g, hGSpec22, D', hDPrime4, hg⟩ := hUniformBound _ L ι hFix8
  have hMain41 := hMain41 L ι hFix8
  obtain ⟨g1, g2⟩ := @hMain41 _ (_) (_) _ D' g hGSpec22 hDPrime4 hg
  have hAlgIndep : AlgebraicIndependent (Φ k ψ ι) (algebraMap F L ∘ s) := by
    have := AlgebraicIndependent.comp (hASpec _ cd.le L ι hFix8) e e.injective
    rwa [show algebraMap F L ∘ s = _ from funext fun i => congrArg (algebraMap Ω L) (hs i)]
  obtain ⟨φ, hPhiSpec, hPhiRest⟩ := exists_algHom_adjoin_top_trdeg_eq (W := Φ k ψ ι) (E := Φ F ψ ι) rfl rfl hTb hAlgIndep
  refine ⟨Φ k ψ ι, hN k F (Φ F ψ ι) (Φ k ψ ι) φ n s hTb.1 top (fg_top_of_eq_adjoin_finite_range (E := Φ k ψ ι) rfl) ⟨hPhiSpec, hPhiRest⟩ g1, ⟨fun x => ?_⟩⟩
  have a1 : ∀ a : F, IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) (RingHom.id L (algebraMap F L a)) := fun a => isAlgebraic_of_mem (IntermediateField.algebraMap_mem _ (a : Ω))
  have a2 : ∀ a ∈ range fun π : Equiv.Perm _ => commutator3 ψ (ι ∘ π) / commutator3 ψ ι, IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) (RingHom.id L a) :=
    fun a h => isAlgebraic_of_mem (subset_adjoin Ω _ (subset_adjoin k _ h))
  exact isAlgebraic_image_of_algebraic_over_adjoin (RingHom.id L) a1 a2 (g2.isAlgebraic x)
end UniformPoints2.LieEnvelopeDimension.V
