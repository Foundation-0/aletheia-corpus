import PCurvature.ZeroEstimate.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.Module

noncomputable section

namespace PCurvatureTheory.Zero.Filling

open Function Module MvPolynomial

variable {P B J T : Type*} [CommRing P] [Fintype B] [DecidableEq B] [Fintype T]

theorem det_mem_pow {I : Ideal P} {M : Matrix B B P} (U : B → T → P) (V : T → B → P) (h : ∀ i j, M i j - ∑ t, U i t * V t j ∈ I) :
    M.det ∈ I ^ (Fintype.card B - Fintype.card T) := by
  classical
  let r (i : B) (t : Option T) : B → P := t.elim (fun j => M i j - ∑ t, U i t * V t j) V
  have : M.det = Matrix.detRowAlternating.toMultilinearMap fun i => ∑ t : Option T, t.elim 1 (U i) • r i t :=
    congrArg Matrix.det (Matrix.ext fun i j => by simp [r])
  rw [this, MultilinearMap.map_sum]
  refine sum_mem fun f _ => ?_
  rw [MultilinearMap.map_smul_univ]
  refine Ideal.mul_mem_left _ _ (show (Matrix.of fun i => r i (f i)).det ∈ _ from ?_)
  by_cases hf : Injective fun i => r i (f i)
  swap
  · exact (Matrix.detRowAlternating.map_eq_zero_of_not_injective _ hf).symm.subst (motive := (· ∈ _)) (zero_mem _)
  have h1 : Finset.card {i | ¬f i = none} ≤ (Finset.univ.image (some : T → _)).card := by
    refine Finset.card_le_card_of_injOn f (fun i hi => ?_) fun i hi j _ e => hf ?_ <;>
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (Finset.mem_filter.1 hi).2
    · simp [ht]
    · simp [r, ← e, ht]
  have h2 := Finset.card_filter_add_card_filter_not (s := .univ) (f · = none)
  have h3 := h1.trans Finset.card_image_le
  rw [Finset.card_univ] at h2 h3
  refine Ideal.pow_le_pow_right (n := Finset.card {i | f i = none}) (by omega) ?_
  rw [← Matrix.det_transpose, Matrix.det_apply', ← Finset.prod_const, Finset.prod_filter]
  refine sum_mem fun σ _ => Ideal.mul_mem_left _ _ (Ideal.prod_mem_prod fun i _ => ?_)
  split_ifs with hi <;> simp [r, hi, h]

theorem exists_minor [IsDomain P] {v : B → J → P} (h : LinearIndependent P v) : ∃ j : B → J, (Matrix.of fun a b => v a (j b)).det ≠ 0 := by
  let F := FractionRing P
  have : LinearIndependent F fun a j => algebraMap P F (v a j) := (LinearIndependent.iff_fractionRing P F).1 <|
    h.map_injOn ((Algebra.linearMap P F).compLeft J) (IsFractionRing.injective P F).comp_left.injOn
  obtain ⟨T, j, -, hs, hi⟩ := exists_linearIndependent' F (flip fun a j => algebraMap P F (v a j))
  let e := (Pi.basisFun F B).indexEquiv (Basis.mk hi (hs.trans (span_flip_eq_top_iff_linearIndependent.2 this)).ge)
  have := (Matrix.linearIndependent_cols_iff_isUnit (A := (algebraMap P F).mapMatrix (.of fun a b => v a (j (e b))))).1 (hi.comp e e.injective)
  rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det] at this
  exact ⟨j ∘ e, ne_zero_of_map this.ne_zero⟩

variable {κ K σ W : Type*} [Field κ] [Field K] [Algebra κ K] [AddCommGroup W] [Module κ W]

theorem exists_down (l : Dual κ K) : ∃ F : MvPolynomial σ K →ₗ[κ] MvPolynomial σ κ, ∀ f d, (F f).coeff d = l (f.coeff d) := by
  classical
  have (f : MvPolynomial σ K) : ∃ g : MvPolynomial σ κ, ∀ d, g.coeff d = l (f.coeff d) :=
    ⟨∑ d ∈ f.support, monomial d (l (f.coeff d)), fun d => by simp +contextual [coeff_sum, coeff_monomial]⟩
  choose F hF using this
  exact ⟨⟨⟨F, fun f g => by ext; simp [hF]⟩, fun c f => by ext; simp [hF]⟩, hF⟩

theorem exists_relation {d v : ℕ} (A : B → J → MvPolynomial σ K) (g : B → T → MvPolynomial σ κ) (w : T → W) (L : J → W →ₗ[κ] MvPolynomial σ K)
    (hd : ∀ a j, (A a j).totalDegree ≤ d) (h : ∀ a j, A a j - ∑ t, (g a t).map (algebraMap κ K) * L j (w t) ∈ idealOfVars σ K ^ v)
    (hv : Fintype.card B * d < v * (Fintype.card B - (Set.range w).finrank κ)) :
    ∃ D : B → MvPolynomial σ κ, D ≠ 0 ∧ ∀ j, ∑ a, (D a).map (algebraMap κ K) * A a j = 0 := by
  classical
  choose F hF using exists_down (κ := κ) (K := K) (σ := σ)
  have hmul l (g : MvPolynomial σ κ) f : F l (g.map (algebraMap κ K) * f) = g * F l f := by
    ext
    simp [hF, coeff_mul, coeff_map, ← Algebra.smul_def]
  by_contra hn
  have : LinearIndependent (MvPolynomial σ κ) fun a (j : Dual κ K × J) => F j.1 (A a j.2) := by
    refine Fintype.linearIndependent_iff.2 fun D hD => congrFun <| by_contra fun h0 => hn ⟨D, h0, fun j => ?_⟩
    ext d
    refine (forall_dual_apply_eq_zero_iff κ _).1 fun l => ?_
    have : F l (∑ a, (D a).map (algebraMap κ K) * A a j) = 0 := by simpa [hmul] using congrFun hD (l, j)
    rw [← hF, this]
    rfl
  obtain ⟨j, hj⟩ := exists_minor this
  set M := Matrix.of fun a b => F (j b).1 (A a (j b).2)
  have := Module.Finite.span_of_finite κ (Set.finite_range w)
  let b := finBasis κ (Submodule.span κ (Set.range w))
  have (t : T) : ∃ c : _ → κ, ∑ i, c i • (b i : W) = w t :=
    ⟨b.repr ⟨w t, Submodule.subset_span ⟨t, rfl⟩⟩, by simp only [← Submodule.coe_smul, ← Submodule.coe_sum, b.sum_repr]⟩
  choose c hc using this
  have h1 := det_mem_pow (I := idealOfVars σ κ ^ v) (M := M) (fun a i => ∑ t, c t i • g a t) (fun i a => F (j a).1 (L (j a).2 (b i))) fun a a' => by
    have : F (j a').1 (A a (j a').2 - ∑ t, (g a t).map (algebraMap κ K) * L (j a').2 (w t)) ∈ idealOfVars σ κ ^ v :=
      (mem_pow_idealOfVars_iff' _ _).2 fun x hx => by rw [hF, (mem_pow_idealOfVars_iff' _ _).1 (h _ _) x hx, map_zero]
    simp only [map_sub, map_sum, hmul] at this
    simp only [← hc, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc] at this ⊢
    rwa [Finset.sum_comm]
  have h2 : M.det.totalDegree ≤ Fintype.card B * d := by
    rw [Matrix.det_apply]
    refine totalDegree_finsetSum_le fun s _ => (totalDegree_smul_le (Equiv.Perm.sign s : ℤ) _).trans <| (totalDegree_finsetProd _ _).trans <|
      Finset.sum_le_card_nsmul _ _ _ fun a _ => Finset.sup_le fun x hx => (le_totalDegree ?_).trans (hd (s a) (j a).2)
    exact mem_support_iff.2 (ne_zero_of_map (hF _ _ _ ▸ mem_support_iff.1 hx))
  obtain ⟨x, hx⟩ := support_nonempty.2 hj
  rw [← pow_mul, mem_pow_idealOfVars_iff, Fintype.card_fin] at h1
  exact hv.not_ge ((h1 x hx).trans ((le_totalDegree hx).trans h2))

end PCurvatureTheory.Zero.Filling
