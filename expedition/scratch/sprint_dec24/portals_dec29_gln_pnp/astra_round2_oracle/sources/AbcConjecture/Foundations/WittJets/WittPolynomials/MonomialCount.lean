module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations
public import AbcConjecture.Foundations.WittJets.WittPolynomials.DistributionDefs
import AbcConjecture.Foundations.WittJets.WittPolynomials.MonomialCount.Simplex

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials
open MvPolynomial

section count
variable {σ : Type} [Fintype σ] {w : σ → ℝ}

theorem finite_weight_le (hw : ∀ v, 0 < w v) (T : ℝ) : {a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite :=
  MonomialCount.finite_le hw T

theorem count_ge (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 < T) :
    T ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) ≤
      {a : σ →₀ ℕ | Finsupp.weight w a < T}.ncard := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := MonomialCount.pow_le_count hw Finset.univ T hT
  rw [MonomialCount.pts_univ, Finset.card_univ] at h
  rwa [div_le_iff₀' (by positivity)]

theorem count_le (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 ≤ T) :
    ({a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.ncard : ℝ) ≤
      (T + ∑ v, w v) ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := MonomialCount.count_le_pow hw Finset.univ T hT
  rw [MonomialCount.pts_univ, Finset.card_univ] at h
  rwa [le_div_iff₀' (by positivity)]
end count

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

def rev (v : Var dep) : Var dep := ⟨(v.1.1, dep v.1.1 - 1 - v.1.2), by have := v.2; dsimp only; omega⟩

omit [Fintype ι] [DecidableEq ι] in
theorem rev_rev (v : Var dep) : rev (rev v) = v := by
  refine Subtype.ext (Prod.ext rfl ?_)
  have := v.2
  show dep v.1.1 - 1 - (dep v.1.1 - 1 - v.1.2) = v.1.2
  omega

private theorem weight_mapDomain {σ τ : Type} (w : τ → ℝ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (a.mapDomain f) = a.sum fun v c => c • w (f v) :=
  Finsupp.sum_mapDomain_index (h := fun v (c : ℕ) => c • w v) (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem blockDeg_mapDomain_rev (ω : ι → ℝ) (a : Mon dep) : generatorDegree₂ p ω (a.mapDomain rev) = deg p ω a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine (weight_mapDomain _ rev a).trans (Finset.sum_congr rfl fun v _ => congrArg (a v • ·) ?_)
  have hv : dep v.1.1 = v.1.2 + 1 + (dep v.1.1 - 1 - v.1.2) := by have := v.2; omega
  show ω v.1.1 / (p : ℝ) ^ (dep v.1.1 - 1 - v.1.2) = ω v.1.1 * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1)
  conv_rhs => rw [hv, pow_add _ (v.1.2 + 1)]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
private theorem ncard_rev (ω ω' : ι → ℝ) (P : ℝ → ℝ → Prop) :
    {a : Mon dep | P (deg p ω a) (deg p ω' a)}.ncard = {a : Mon dep | P (generatorDegree₂ p ω a) (generatorDegree₂ p ω' a)}.ncard := by
  have hinv : ∀ a : Mon dep, (a.mapDomain rev).mapDomain rev = a := fun a => by
    rw [← Finsupp.mapDomain_comp, show (rev ∘ rev : Var dep → Var dep) = id from funext rev_rev, Finsupp.mapDomain_id]
  refine Set.ncard_congr (fun a _ => a.mapDomain rev) (fun a ha => ?_) (fun a b _ _ h => ?_) fun b hb => ?_
  · simpa only [Set.mem_ofPred_eq, blockDeg_mapDomain_rev] using ha
  · rw [← hinv a, h, hinv]
  · refine ⟨b.mapDomain rev, ?_, hinv b⟩
    simpa only [Set.mem_ofPred_eq, ← blockDeg_mapDomain_rev, hinv] using hb

private theorem finrank_restrict {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)

private theorem restrict_inf {σ : Type} (s t : Set (σ →₀ ℕ)) :
    restrictSupport K s ⊓ restrictSupport K t = restrictSupport K (s ∩ t) :=
  Submodule.ext fun _ => Set.subset_inter_iff.symm

omit [DecidableEq ι] in
private theorem finite_deg_lt (N : ℝ) : {a : Mon dep | deg p 1 a < N}.Finite :=
  (finite_deg_le (p := p) N).subset fun a (ha : deg p 1 a < N) => ha.le

omit [DecidableEq ι] in
private theorem finrank_ann (N : ℝ) (M : Submodule K (O K dep)) :
    Module.finrank K ↥(PolynomialsDegreeLT p dep K N ⊓ M) + Module.finrank K (ann p dep K N M) = Module.finrank K (PolynomialsDegreeLT p dep K N) := by
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

omit [DecidableEq ι] in
private theorem finrank_ann_eq {N : ℝ} {M : Submodule K (O K dep)} {s : Set (Mon dep)}
    (h : Module.finrank K ↥(PolynomialsDegreeLT p dep K N ⊓ M) = Module.finrank K ↥(PolynomialsDegreeLT p dep K N ⊓ restrictSupport K s)) :
    Module.finrank K (ann p dep K N M) = ({a : Mon dep | deg p 1 a < N} \ s).ncard := by
  have h₁ := finrank_ann (p := p) N M
  have h₂ := Set.ncard_inter_add_ncard_sdiff_eq_ncard _ s (finite_deg_lt (p := p) (dep := dep) N)
  have h₃ : PolynomialsDegreeLT p dep K N ⊓ restrictSupport K s = restrictSupport K ({a : Mon dep | deg p 1 a < N} ∩ s) :=
    restrict_inf _ _
  have h₄ : Module.finrank K (PolynomialsDegreeLT p dep K N) = {a : Mon dep | deg p 1 a < N}.ncard := finrank_restrict _
  rw [h, h₃, h₄, finrank_restrict] at h₁
  omega

private theorem finrank_inf_comap {V : Type} [AddCommGroup V] [Module K V] {f g : V →ₗ[K] V}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) {U : Submodule K V} (hf : ∀ x ∈ U, f x ∈ U)
    (hg : ∀ x ∈ U, g x ∈ U) (M : Submodule K V) :
    Module.finrank K ↥(U ⊓ M.comap f) = Module.finrank K ↥(U ⊓ M) := by
  have h : (U ⊓ M.comap f).map f = U ⊓ M := by
    apply le_antisymm
    · rintro _ ⟨x, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨hf x h₁, h₂⟩
    · rintro x ⟨h₁, h₂⟩
      exact ⟨g x, ⟨hg x h₁, show f (g x) ∈ M from (hfg x).symm ▸ h₂⟩, hfg x⟩
  rw [← h]
  exact (Submodule.equivMapOfInjective f (Function.LeftInverse.injective hgf) _).finrank_eq

private theorem finrank_comap_tr (N : ℝ) (y : Pt p ι K) (M : Submodule K (O K dep)) :
    Module.finrank K ↥(PolynomialsDegreeLT p dep K N ⊓ M.comap (tr dep K y).toLinearMap) = Module.finrank K ↥(PolynomialsDegreeLT p dep K N ⊓ M) := by
  have hinv : ∀ (z z' : Pt p ι K), z + z' = 0 → ∀ Q, tr dep K z (tr dep K z' Q) = Q := fun z z' h Q => by
    rw [← tr_add, h, tr_zero, AlgHom.id_apply]
  exact finrank_inf_comap (g := (tr dep K (-y)).toLinearMap) (hinv _ _ (add_neg_cancel y))
    (hinv _ _ (neg_add_cancel y)) (fun _ => tr_dLt (fun _ => zero_le_one) y)
    (fun _ => tr_dLt (fun _ => zero_le_one) (-y)) M

theorem finrank_dLt (N : ℝ) :
    Module.finrank K (weightedDegreeLT p dep K 1 N) = {a : Mon dep | deg p 1 a < N}.ncard :=
  finrank_restrict _

theorem finrank_truncatedDistribution (N : ℝ) :
    Module.finrank K (TruncatedDistribution p dep K N) = {a : Mon dep | generatorDegree₂ p 1 a < N}.ncard := by
  rw [Subspace.dual_finrank_eq, finrank_dLt]
  exact ncard_rev 1 1 fun x _ => x < N

theorem finrank_fatPoint_eq_ncard (N : ℝ) (y : Pt p ι K) {ω : ι → ℝ} (θ : ℝ) :
    Module.finrank K (ann p dep K N (indGt dep K y ω θ)) =
      {a : Mon dep | generatorDegree₂ p 1 a < N ∧ generatorDegree₂ p ω a ≤ θ}.ncard := by
  refine (finrank_ann_eq (s := {a | θ < deg p ω a}) (finrank_comap_tr N y _)).trans ?_
  rw [← ncard_rev 1 ω fun x x' => x < N ∧ x' ≤ θ]
  congr 1
  ext a
  simp

theorem finrank_far (N : ℝ) (τ : ι → ℝ) (γ : ℝ) :
    Module.finrank K (ann p dep K N (weightedDegreeLT p dep K τ γ)) =
      {a : Mon dep | generatorDegree₂ p 1 a < N ∧ γ ≤ generatorDegree₂ p τ a}.ncard := by
  refine (finrank_ann_eq (s := {a | deg p τ a < γ}) rfl).trans ?_
  rw [← ncard_rev 1 τ fun x x' => x < N ∧ γ ≤ x']
  congr 1
  ext a
  simp

theorem finrank_ratio {θ N : ℝ} (hθ : 0 < θ) (hN : 0 < N) (hb : (Fintype.card (Var dep) : ℝ) ≤ N) :
    (θ / 2) ^ Fintype.card (Var dep) * Module.finrank K (TruncatedDistribution p dep K N) ≤
      Module.finrank K (weightedDegreeLT p dep K 1 (θ * N)) := by
  let w : Var dep → ℝ := fun v => (1 : ι → ℝ) v.1.1 * dv p v
  have hw : ∀ v, 0 < w v := fun v => mul_pos one_pos (varDegree_pos v)
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have hS : ∑ v, w v ≤ N := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_) (by simpa using hb)
    exact (one_mul _).trans_le (varDegree_le_one v)
  have hS0 : 0 ≤ ∑ v, w v := Finset.sum_nonneg fun v _ => (hw v).le
  have up : ({a : Mon dep | deg p 1 a < N}.ncard : ℝ) ≤
      (2 * N) ^ Fintype.card (Var dep) / ((Fintype.card (Var dep)).factorial * ∏ v, w v) := by
    have h₁ : {a : Mon dep | deg p 1 a < N}.ncard ≤ {a : Mon dep | Finsupp.weight w a ≤ N}.ncard :=
      Set.ncard_le_ncard (fun a (ha : deg p 1 a < N) => ha.le) (finite_weight_le hw N)
    refine (Nat.cast_le.mpr h₁).trans ((count_le hw hN.le).trans ?_)
    gcongr
    linarith
  rw [Subspace.dual_finrank_eq, finrank_dLt, finrank_dLt]
  refine le_trans ?_ (count_ge hw (mul_pos hθ hN))
  refine (mul_le_mul_of_nonneg_left up (by positivity)).trans_eq ?_
  rw [← mul_div_assoc, ← mul_pow]
  congr 2
  ring

end AbcFoundations.WittJets.WittPolynomials
