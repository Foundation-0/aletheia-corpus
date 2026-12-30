import PCurvature.Hull.Use.Tensor
import PCurvature.Hull.Use.Calculus

noncomputable section
namespace PCurvatureTheory.Hull
open Filter Real NNReal MvPolynomial Matrix

variable {T m σ : Type} {𝓢 : Scale T} [Fintype σ] [DecidableEq σ]

namespace Use
variable {W : ℕ}

def poly {J : Type} (v : J × Fin W → ℂ) (j : J) : MvPolynomial Unit ℂ := ∑ k : Fin W, v (j, k) • X () ^ (k : ℕ)

theorem coeff_poly {J : Type} (v : J × Fin W → ℂ) (j k) : (poly v j).coeff k = if h : k () < W then v (j, ⟨_, h⟩) else 0 := by
  simp only [poly, coeff_sum, coeff_smul, coeff_X_pow, Finsupp.unique_ext_iff, PUnit.default_eq_unit, Finsupp.single_eq_same]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨_, h⟩] <;> simp +contextual [Fin.ext_iff]
  · exact Finset.sum_eq_zero fun l _ => by rw [ite_eq_right fun e : l.1 = k () => h (e ▸ l.2), smul_zero]

def products : MultilinearMap ℂ (fun _ : σ => m → MvPolynomial Unit ℂ) ((σ → m) → MvPolynomial σ ℂ) :=
  .pi fun μ => (MultilinearMap.mkPiAlgebra ℂ σ _).compLinearMap fun s => (rename fun _ => s).toLinearMap ∘ₗ .proj (μ s)

omit [DecidableEq σ] in
theorem products_apply (f : σ → m → MvPolynomial Unit ℂ) (μ) : products f μ = ∏ s, rename (fun _ => s) (f s (μ s)) := rfl

theorem sum_pairs {M : Type} [AddCommMonoid M] {J : σ → Type} [∀ s, Fintype (J s)] (g : (∀ s, J s × Fin W) → M) :
    ∑ x, g x = ∑ j : ∀ s, J s, ∑ k : σ → Fin W, g fun s => (j s, k s) :=
  ((Equiv.arrowProdEquivProdArrow σ J fun _ => Fin W).symm.sum_comp g).symm.trans (Fintype.sum_prod_type _)

def box {I J : Type} [Fintype J] (d : J → σ → ℝ≥0) (A : I → J → ℂ) (c : I → σ → ℂ) (r : I → σ → ℝ) (b : I → ℝ≥0) (N : ℕ) : Set (J → MvPolynomial σ ℂ) :=
  degs d N ∩ {f | ∀ i z, (∀ s, dist (z s) (c i s) ≤ r i s) → ‖∑ j, A i j * (f j).eval z‖ ≤ (b i : ℝ) ^ N}

variable {I J : σ → Type} [∀ s, Fintype (J s)] (d : ∀ s, J s → Unit → ℝ≥0) (A : ∀ s, I s → J s → ℂ) (c : ∀ s, I s → Unit → ℂ)
  (r : ∀ s, I s → Unit → ℝ) (b : ∀ s, I s → ℝ≥0) (N : ℕ)

def great : Set ((∀ s, J s) → MvPolynomial σ ℂ) :=
  box (I := ∀ s, I s) (fun j s => d s (j s) ()) (fun i j => ∏ s, A s (i s) (j s)) (fun i s => c s (i s) ()) (fun i s => r s (i s) ()) (fun i => ∏ s, b s (i s)) N

def simple : Set ((∀ s, J s) → MvPolynomial σ ℂ) :=
  (fun f j => ∏ s, rename (fun _ => s) (f s (j s))) '' Set.univ.pi fun s => box (d s) (A s) (c s) (r s) (b s) N

theorem simple_subset : simple d A c r b N ⊆ great d A c r b N := by
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨fun j s => le_trans (Nat.cast_le.2 ((degreeOf_prod_le ..).trans_eq ?_)) ((hf s trivial).1 (j s) ()), fun i z hz => ?_⟩
  · refine (Fintype.sum_eq_single s fun k ne => ?_).trans (degreeOf_rename_of_injective (f := fun _ : Unit => s) (fun _ _ _ => rfl) ())
    by_contra h
    obtain ⟨_, -, e⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.2 h)
    exact ne e
  simp only [map_prod, eval_rename, ← Finset.prod_mul_distrib, NNReal.coe_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum fun s j => A s (i s) j * eval (z ∘ fun _ => s) (f s j), norm_prod]
  gcongr with s
  exact (hf s trivial).2 (i s) _ fun _ => hz s

variable {d A c r b N} in
theorem great_combo (hW : ∀ s j, (d s j () : ℝ) * N < W) {M : σ → ℝ} (h0 : ∀ s, 0 ≤ M s)
    (hM : ∀ s, ∀ f ∈ box (d s) (A s) (c s) (r s) (b s) N, ∀ j k, ‖(f j).coeff k‖ ≤ M s) {f} (hf : f ∈ great d A c r b N) :
    Combo (simple d A c r b N) (Fintype.card (∀ s, J s × Fin W)) f ∧ ∀ j k, ‖(f j).coeff k‖ ≤ ∏ s, M s := by
  classical
  let α (s) := {x : I s × ℂ // dist x.2 (c s x.1 ()) ≤ r s x.1 ()} ⊕ {x : J s × Fin W // (d s x.1 () : ℝ) * N < x.2}
  let ℓ (s) : α s → J s × Fin W → ℂ := Sum.elim (fun a x => A s a.1.1 x.1 * a.1.2 ^ (x.2 : ℕ)) fun a => Pi.single a.1 1
  let β (s) : α s → ℝ := Sum.elim (fun a => b s a.1.1 ^ N) 0
  let t (x : ∀ s, J s × Fin W) := (f fun s => (x s).1).coeff (index fun s => (x s).2)
  have e (j) := eq_sum (f := f j) (W := W) fun s => mod_cast (hf.1 j s).trans_lt (hW s (j s))
  have hβ (s a) : 0 ≤ β s a := by cases a <;> simp [β]
  have mem (s v) (hv : v ∈ polar (ℓ s) (β s)) : poly v ∈ box (d s) (A s) (c s) (r s) (b s) N := by
    refine ⟨mem_degs.2 fun j _ k lt => ?_, fun i z hz => le_of_eq_of_le ?_ (hv (.inl ⟨(i, z ()), hz ()⟩))⟩
    · rw [coeff_poly, dite_eq_right_iff]
      exact fun h => by simpa [ℓ, β] using hv (.inr ⟨(j, ⟨_, h⟩), lt⟩)
    · simp [ℓ, poly, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc, mul_comm (v _)]
  have le (s v) (hv : v ∈ polar (ℓ s) (β s)) (x) : ‖v x‖ ≤ M s := by simpa [coeff_poly] using hM s _ (mem s v hv) x.1 (.single () x.2)
  have ht (a : ∀ s, α s) : ‖tensor (fun s => ℓ s (a s)) ⬝ᵥ t‖ ≤ ∏ s, β s (a s) := by
    by_cases! H : ∀ s, ∃ x, a s = .inl x
    · choose x hx using H
      convert hf.2 (fun s => (x s).1.1) (fun s => (x s).1.2) fun s => (x s).2 using 1
      · rw [dotProduct, sum_pairs]
        refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
        conv_rhs => rw [e j]
        simp [hx, ℓ, t, tensor, Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc, mul_comm ((f j).coeff _)]
      · simp [hx, β, Finset.prod_pow]
    obtain ⟨s, H⟩ := H
    obtain ⟨y, hy⟩ : ∃ y, a s = .inr y := by cases h : a s; exacts [(H _ h).elim, ⟨_, rfl⟩]
    rw [dotProduct, Finset.sum_eq_zero fun x _ => ?_, norm_zero]
    · exact Finset.prod_nonneg fun s _ => hβ ..
    by_cases h : x s = y.1
    · exact mul_eq_zero_of_right _ (mem_degs.1 hf.1 _ s _ (by simpa [index, h] using y.2))
    · exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hy, ℓ, h])) _
  refine ⟨?_, fun j k => ?_⟩
  · let P : ((∀ s, J s × Fin W) → ℂ) →ₗ[ℂ] (∀ s, J s) → MvPolynomial σ ℂ :=
      .pi fun j => ∑ k : σ → Fin W, (LinearMap.proj (φ := fun _ => ℂ) fun s => (j s, k s)).smulRight (∏ s, X s ^ (k s : ℕ))
    have : P t = f := funext fun j => by simpa [P, t] using (e j).symm
    refine this ▸ ((tensor_combo hβ ht fun s v hv => (pi_norm_le_iff_of_nonneg (h0 s)).2 (le s v hv)).map P).subset ?_
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨fun s => poly (v s), fun s _ => mem s _ (hv s trivial), funext fun j => by simp [P, poly, Fintype.prod_sum, tensor, Finset.prod_smul]⟩
  by_cases! H : ∀ s, k s < W
  · have := tensor_le hβ ht (ψ := fun s => Pi.single (j s, ⟨k s, H s⟩) 1) (β := M) fun s v hv => by simpa using le s v hv _
    simpa [tensor, dotProduct, Pi.single_apply, Finset.prod_ite_zero, ← funext_iff, t, index] using this
  obtain ⟨s, H⟩ := H
  rw [mem_degs.1 hf.1 j s k ((hW s _).trans_le (mod_cast H)), norm_zero]
  exact Finset.prod_nonneg fun s _ => h0 s

end Use

open Use

theorem IsBox.products {S : σ → T → Set (m → MvPolynomial Unit ℂ)} (h : ∀ s, IsBox 𝓢 (S s)) : Boxed 𝓢 fun t => products '' Set.univ.pi (S · t) := by
  choose J _ out d K hK hM hS using h
  choose C hM using hM
  choose I _ A c r b hr hK using hK
  obtain ⟨w, hw⟩ := (eventually_all.2 fun s => eventually_all.2 fun j => tendsto_natCast_atTop_atTop.eventually_gt_atTop (d s j () : ℝ)).exists
  have e : ∀ᶠ t in 𝓢.filter, ∀ s, degs (d s) (𝓢.N t) ∩ K s t = box (d s) (fun i j => (A s i j).1 t) (c s) (r s) (b s) (𝓢.N t) :=
    (eventually_all.2 hK).mono fun t h s => congrArg _ (Set.ext (h s))
  let G t := great d (fun s i j => (A s i j).1 t) c r b (𝓢.N t)
  let P t := simple d (fun s i j => (A s i j).1 t) c r b (𝓢.N t)
  have key : ∀ᶠ t in 𝓢.filter, ∀ f ∈ G t,
      Combo (P t) (Fintype.card (∀ s, J s × Fin (w * 𝓢.N t))) f ∧ ∀ j k, ‖(f j).coeff k‖ ≤ ∏ s, exp (C s * 𝓢.N t) := by
    filter_upwards [e, eventually_all.2 hM, 𝓢.tendsto.eventually_gt_atTop 0] with t e hM pos f hf
    exact great_combo (fun s j => by push_cast; gcongr; exact hw s j) (fun _ => exp_nonneg _) (by simpa only [e] using hM) hf
  have hG : IsBox 𝓢 G := by
    refine ⟨∀ s, J s, inferInstance, id, _, _, ?_, ⟨∑ s, C s, key.mono fun t h f hf => by simpa only [Finset.sum_mul, exp_sum] using (h f hf).2⟩,
      .of_forall fun t => (Set.image_id (G t)).symm⟩
    exact ⟨∀ s, I s, inferInstance, fun i j => ∏ s, A s (i s) (j s), fun i s => c s (i s) (), fun i s => r s (i s) (), fun i => ∏ s, b s (i s),
      fun _ _ => hr .., by simp⟩
  have hP : Boxed 𝓢 P := hG.boxed.congr
    (.of_poly (∏ s, Fintype.card (J s) * w) (Fintype.card σ) (key.mono fun t h f hf => (h f hf).1.mono (by simp [Finset.prod_mul_distrib, mul_assoc, mul_pow])))
    (.of_subset fun _ => simple_subset _ _ _ _ _ _)
  have : ∀ᶠ t in 𝓢.filter, (· ∘ fun (μ : σ → m) s => out s (μ s)) '' P t = Use.products '' Set.univ.pi (S · t) := by
    filter_upwards [e, eventually_all.2 hS] with t e hS
    simp only [hS, e, ← Set.piMap_image_univ_pi, P, simple, Set.image_image]; rfl
  exact (hP.comp _).congr (.of_eventually (this.mono fun _ => Eq.le)) (.of_eventually (this.mono fun _ => Eq.ge))

theorem Boxed.products {S : σ → T → Set (m → MvPolynomial Unit ℂ)} (h : ∀ s, Boxed 𝓢 (S s)) : Boxed 𝓢 fun t => products '' Set.univ.pi (S · t) := by
  choose B h a b using h
  exact (IsBox.products h).congr (.multilinear _ b) (.multilinear _ a)

theorem Boxed₁.prod {S : σ → T → Set (m → Polynomial ℂ)} (h : ∀ s, Boxed₁ 𝓢 (S s)) :
    Boxed 𝓢 fun t => (fun f (μ : σ → m) => ∏ s, Polynomial.toMvPolynomial s (f s (μ s))) '' Set.univ.pi fun s => S s t := by
  convert Boxed.products h using 2
  simp only [← Set.piMap_image_univ_pi, Set.image_image]
  exact Set.image_congr fun f _ => funext fun μ => by simp [products_apply]

end PCurvatureTheory.Hull
