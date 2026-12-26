/- Reading edition
Establishes Noetherianity for form-defined closed sets and compares two bounds on defining
forms to transfer finiteness estimates between finite-index subgroups.
-/

import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.Shimura.L.LocalExpansionAssembly
import P.Shimura.F.FrameActionAndModularFormSpaces
import P.Shimura.P.PolynomialFramesAndPeriodDecomposition
import P.SpecialPoints.O.OptimalityUnderFiniteIndexDescent
import P.SpecialPoints.F.FormsClosureAndOrbitTransfer

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.FormDescent
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.HasLocalProductExpansion Set
open MixedShimura3.productCoeff (KernelTestBounds CharactersAgreeOn isForm_linear_comb)
open PureShimuraBounds2.B.LayeredIndex (MonotoneClosedSetBounds DescentData HasOptimalBound)
open Siegel4.FiniteIndexZilberPink (closed_iff2 DescendingChainClosed)
open Siegel2.F (hom_isSaturated)
variable {n : ℕ} {D : ActionCompatibilityData n} {μ₀ μ : Vec2 n ℂ} {Γ Γ' N : Subgroup (IntGL n)} {γ : IntGL n} {k k' a a' b b' δ δ' i R : ℕ} {χ χ' : Vec2 n ℚ}
  {f f' : Frame2 D μ₀ → ℂ} {B B' : Frame2 D μ₀} {V : Set (Vec2 n ℂ)}

theorem transfer_finiteness_bound {A : Type} {C S : Set A → Prop} {K K' : ℕ → Set A → Prop} {F F' : ℕ → ℕ} (φ ψ : ℕ → ℕ)
    (a : ∀ δ δ' V, φ δ ≤ δ' → K δ V → K' δ' V) (b : ∀ δ V, K' δ V → K (ψ δ) V) (l : ∀ x, x ≤ φ x) (h : HasOptimalBound C S K F)
    (m : ∀ δ, φ (F (ψ δ)) ≤ F' δ) : HasOptimalBound C S K' F' := fun V v => ⟨(h V v).1.elim fun δ k => ⟨_, a δ _ V le_rfl k⟩, fun δ k =>
  have := (h V v).2 _ (b δ V k)
  ⟨this.1, this.2.1.trans ((l _).trans (m δ)), fun W o => (this.2.2 W o).imp fun Z z => ⟨a _ _ Z (m δ) z.1, z.2⟩⟩⟩
theorem coordinate_forms_noetherian {A κ : Type} [Fintype κ] (X : Set A) (θ : A → κ → ℂ) : DescendingChainClosed X (Siegel2.F.coordForm θ) := fun 𝒞 ne cl => by
  obtain ⟨_, ⟨W, w, rfl⟩, m⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian (MvPolynomial κ ℂ) (MvPolynomial κ ℂ))
    ((fun W => ⨅ x ∈ W, RingHom.ker (MvPolynomial.eval (θ x))) '' 𝒞) (ne.image _)
  refine ⟨W, w, fun Y y l x u => by_contra fun z => ?_⟩
  obtain ⟨_, ⟨_, P, -, -, rfl⟩, p, q⟩ := (closed_iff2.1 (cl Y y)).2 x ((closed_iff2.1 (cl W w)).1 u) z
  refine m _ ⟨Y, y, rfl⟩ (lt_of_le_not_ge (biInf_mono l) fun e => p ?_)
  exact (e.trans (biInf_le _ u)) (by simpa only [Submodule.mem_iInf, RingHom.mem_ker] using q)
def FormsNoetherian : Prop := forAllPeriodPoints fun _ D μ₀ => ∀ Γ, IsArithmeticSubgroup D μ₀ Γ → DescendingChainClosed (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ)
theorem forms_noetherian_of_embedding (mu : MixedShimura2.ThetaModelExistence) (thetaBase : ThetaBaseExistence) (emb : coordinateEmbeddingExists) (grp : compatibleLevelsExist) (hPrimeCase : FormClosedImpliesCoordinateClosed) (aut : domainAutomorphismProperties) (hOrderAux : formClosureAndSeparation) : FormsNoetherian := fun n D μ₀ p Γ a => by
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := level2 (level2 (grp n D μ₀ p g r B 𝔲 e) (hPrimeCase g)) (mu g)
  obtain ⟨⟨⟨Γ₀, gp⟩, hPrimeCase⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨𝒟⟩ := mu r 𝔲 e.hyPolar.1
  obtain ⟨_, θ, _, bs⟩ := thetaBase B.D _ (mul_pos three_pos M0) (dvd_mul_right 3 M)
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a gp.1
  exact fun 𝒞 ne cl => (period_representation_of_normal_subgroup aut hOrderAux p gp.1 b (l.trans inf_le_right) nm).descendingChain_of_finite_index (fun 𝒞 ne cl => coordinate_forms_noetherian _ _ 𝒞 ne fun Y y =>
    hPrimeCase r 𝔲 𝒟 (dvd_mul_right 3 M) B _ _ _ bs n D μ₀ e Γ₀ p gp Y (cl Y y)) 𝒞 ne fun Y y =>
      (((period_representation_of_normal_subgroup aut hOrderAux p a b (l.trans inf_le_left) nm).cl Y).1 (cl Y y)).1

def HasBoundedCharacter (a b : ℕ) (χ : Vec2 n ℚ) : Prop := ∀ i, (χ i).den ∣ a ∧ |χ i| ≤ b
def Condition (Γ : Subgroup (IntGL n)) (a b : ℕ) (f : Frame2 D μ₀ → ℂ) : Prop :=
  ∃ k ≤ b, ∃ χ, f ∈ Submodule.span ℂ {F | ∃ χ', IsForm2 D μ₀ Γ k χ' F ∧ CharactersAgreeOn D χ' χ ∧ HasBoundedCharacter a b χ'}
variable (D μ₀ Γ δ) in
def factorialBoundedForms : Set (Vec2 n ℂ → ℂ) := {F | ∃ f : Frame2 D μ₀ → ℂ, Condition Γ δ.factorial δ f ∧ ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → (F μ = 0 ↔ f B = 0)}
variable (D μ₀ Γ δ) in
def K : Set (Vec2 n ℂ) → Prop := Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (factorialBoundedForms D μ₀ Γ δ)
theorem auxNode (q : ℚ) : (q.num.natAbs : ℚ) = |q| * q.den := by
  rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
theorem factorial_bound_of_height (h : ShimuraComponentBounds.HeightAtMost2 δ χ) : HasBoundedCharacter δ.factorial δ χ := fun i => ⟨Nat.dvd_factorial (χ i).den_pos (h i).2,
  ((le_mul_of_one_le_right (abs_nonneg _) (Nat.one_le_cast.2 (χ i).den_pos)).trans_eq (auxNode _).symm).trans (Nat.cast_le.2 (h i).1)⟩
theorem HasBoundedCharacter.ht (h : HasBoundedCharacter δ.factorial δ χ) (l : (δ + 1).factorial ≤ δ') : ShimuraComponentBounds.HeightAtMost2 δ' χ := fun i =>
  have d := Nat.le_of_dvd δ.factorial_pos (h i).1
  ⟨(Nat.cast_le (α := ℚ).1 ((auxNode _).trans_le ((mul_le_mul (h i).2 (Nat.cast_le.2 d) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq
    (Nat.cast_mul _ _).symm))).trans ((Nat.mul_le_mul_right _ δ.le_succ).trans l), d.trans ((Nat.factorial_le δ.le_succ).trans l)⟩
theorem Condition.mono (h : Condition Γ a b f) (d : a ∣ a') (l : b ≤ b') : Condition Γ a' b' f :=
  let ⟨k, u, χ, s⟩ := h
  ⟨k, u.trans l, χ, Submodule.span_mono (by exact fun _ ⟨χ', x, y, z⟩ => ⟨χ', x, y, fun i => ⟨(z i).1.trans d, (z i).2.trans (Nat.cast_le.2 l)⟩⟩) s⟩
theorem Condition.map (s : Condition Γ a b f) (L : (Frame2 D μ₀ → ℂ) →ₗ[ℂ] (Frame2 D μ₀ → ℂ)) (h : ∀ k χ F, IsForm2 D μ₀ Γ k χ F → IsForm2 D μ₀ Γ' k χ (L F)) :
    Condition Γ' a b (L f) :=
  let ⟨k, u, χ, s⟩ := s
  ⟨k, u, χ, Submodule.mem_comap.1 (Submodule.span_le.2 (by exact fun _ ⟨χ', x, y⟩ => Submodule.subset_span ⟨χ', h _ _ _ x, y⟩) s)⟩
theorem isForm_mul (g : IsForm2 D μ₀ Γ k χ f) (g' : IsForm2 D μ₀ Γ k' χ' f') : IsForm2 D μ₀ Γ (k + k') (χ + χ') (f * f') :=
  have s := (productCoeff.coeffSpace_of_strong (productCoeff.strong_of_isForm g)).mul (productCoeff.coeffSpace_of_strong (productCoeff.strong_of_isForm g'))
  ⟨s.holo, fun μ B v => s.wt B ⟨μ, v⟩, fun γ c μ B v => congrArg₂ (· * ·) (g.inv γ c μ B v) (g'.inv γ c μ B v),
    fun t u μ B v => s.index t u B ⟨μ, v⟩, fun μ B v =>
      let ⟨_, c⟩ := g.bdd μ B v; let ⟨_, c'⟩ := g'.bdd μ B v; ⟨_, fun q t => norm_mul_le_of_le (c q t) (c' q t)⟩⟩
theorem Condition.mul (h : Condition Γ a b f) (h' : Condition Γ a b' f') : Condition Γ a (b + b') (f * f') := by
  obtain ⟨k, u, χ, s⟩ := h
  obtain ⟨k', u', χ', s'⟩ := h'
  refine ⟨k + k', add_le_add u u', χ + χ', Submodule.span_mono ?_ ((Submodule.span_mul_span _ _ _).le (Submodule.mul_mem_mul s s'))⟩
  rintro _ ⟨F, ⟨ψ, x, y, z⟩, F', ⟨ψ', x', y', z'⟩, rfl⟩
  exact ⟨_, isForm_mul x x', fun t v => by rw [add_dotProduct, add_dotProduct, y t v, y' t v], fun i =>
    ⟨(Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (z i).1 (z' i).1), (abs_add_le _ _).trans ((add_le_add (z i).2 (z' i).2).trans_eq
      (Nat.cast_add _ _).symm)⟩⟩
theorem block_one : Condition Γ a 0 (1 : Frame2 D μ₀ → ℂ) :=
  have s := productCoeff.coefficientSpace.c (D := D) (μ₀ := μ₀) 1
  ⟨0, le_rfl, 0, Submodule.subset_span ⟨0, ⟨s.holo, fun μ B v => s.wt B ⟨μ, v⟩, fun _ _ _ _ _ => rfl, fun t u μ B v => s.index t u B ⟨μ, v⟩,
    fun _ _ _ => ⟨_, fun _ _ => (le_rfl : ‖(1 : ℂ)‖ ≤ _)⟩⟩, fun _ _ => rfl, fun _ => ⟨one_dvd _, by simp⟩⟩⟩
theorem block_finset_prod {ι : Type} (s : Finset ι) {f : ι → Frame2 D μ₀ → ℂ} (h : ∀ i, Condition Γ a b (f i)) : Condition Γ a (s.card * b) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using block_one
  | cons i s n e => rw [Finset.card_cons, Finset.prod_cons, add_one_mul, add_comm]; exact (h i).mul e
theorem Condition.exists_scaled_trace_projection (h : Condition Γ a b f) : ∃ k ≤ b, ∃ (s : Finset (Vec2 n ℚ)) (g : Vec2 n ℚ → Frame2 D μ₀ → ℂ),
    (∀ χ ∈ s, HasBoundedCharacter a b χ ∧ IsForm2 D μ₀ Γ k χ (g χ) ∧ ∀ χ' ∈ s, CharactersAgreeOn D χ χ') ∧ ∀ B, f B = ∑ χ ∈ s, g χ B := by
  classical
  obtain ⟨k, u, χ, h⟩ := h
  obtain ⟨m, c, F, rfl⟩ := Submodule.mem_span_set'.1 h
  choose ψ x y z using fun j => (F j).2
  refine ⟨k, u, Finset.univ.image ψ, fun χ B => ∑ j with ψ j = χ, (c j • (F j).1) B, fun χ v => ⟨?_, is_form_finset_sum _ fun j w => ?_, fun χ' v' t w => ?_⟩,
    fun B => (Finset.sum_apply _ _ _).trans (Finset.sum_fiberwise_of_maps_to (fun j w => Finset.mem_image_of_mem _ w) _).symm⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 v
    exact z j
  · obtain ⟨-, rfl⟩ := Finset.mem_filter.1 w
    simpa using isForm_linear_comb (x j) (x j) (c j) 0
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 v
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 v'
    exact (y j t w).trans (y j' t w).symm
theorem forms_le_subset_factorial_forms : ShimuraComponentBounds.formsLe2 D μ₀ Γ δ ⊆ factorialBoundedForms D μ₀ Γ δ := fun _ ⟨k, u, s, g, x, y⟩ =>
  ⟨∑ χ ∈ s, g χ, ⟨k, u, s.eq_empty_or_nonempty.elim (fun e => ⟨0, by rw [e]; exact zero_mem _⟩) fun ⟨χ, v⟩ =>
    ⟨χ, sum_mem fun χ' w => Submodule.subset_span ⟨χ', (x χ' w).2.1, (x χ' w).2.2 χ v, factorial_bound_of_height (x χ' w).1⟩⟩⟩,
      fun μ B v => (y μ B v).trans (by rw [Finset.sum_apply])⟩
theorem factorial_forms_subset_forms_le (l : (δ + 1).factorial ≤ δ') : factorialBoundedForms D μ₀ Γ δ ⊆ ShimuraComponentBounds.formsLe2 D μ₀ Γ δ' := fun _ ⟨_, h, y⟩ =>
  let ⟨k, u, s, g, x, e⟩ := h.exists_scaled_trace_projection
  ⟨k, u.trans (δ.le_succ.trans ((Nat.self_le_factorial _).trans l)), s, g, fun χ v => ⟨(x χ v).1.ht l, (x χ v).2⟩,
    fun μ B v => (y μ B v).trans (by rw [e])⟩
theorem factorial_forms_mono (l : δ ≤ δ') : factorialBoundedForms D μ₀ Γ δ ⊆ factorialBoundedForms D μ₀ Γ δ' := fun _ ⟨f, h, y⟩ => ⟨f, h.mono (Nat.factorial_dvd_factorial l) l, y⟩
theorem factorial_forms_subset_forms : factorialBoundedForms D μ₀ Γ δ ⊆ forms2 D μ₀ Γ := fun _ h =>
  let ⟨k, _, s, g, x, y⟩ := factorial_forms_subset_forms_le le_rfl h; ⟨k, s, g, fun χ v => (x χ v).2, y⟩
theorem exists_factorial_bound_of_mem_forms {F} (h : F ∈ forms2 D μ₀ Γ) : ∃ δ, F ∈ factorialBoundedForms D μ₀ Γ δ := by
  obtain ⟨k, s, g, x, y⟩ := h
  obtain ⟨m, z⟩ := (((s ×ˢ Finset.univ).image fun p : _ × Fin n => max (p.1 p.2).num.natAbs (p.1 p.2).den).finite_toSet).bddAbove
  exact ⟨max k m, forms_le_subset_factorial_forms ⟨k, le_max_left _ _, s, g, fun χ v => ⟨fun i => max_le_iff.1 ((z (Finset.mem_image_of_mem _
    (Finset.mk_mem_product v (Finset.mem_univ i)))).trans (le_max_right _ _)), x χ v⟩, y⟩⟩
theorem height_bound_of_offdiag (h : DescendingChainClosed (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ)) : MonotoneClosedSetBounds (Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ)) (K D μ₀ Γ) := by
  refine ⟨fun ⟨T, t, e⟩ => ⟨T, t.trans factorial_forms_subset_forms, e⟩, ?_, fun l ⟨T, t, e⟩ => ⟨T, t.trans (factorial_forms_mono l), e⟩⟩
  rintro _ ⟨T, t, rfl⟩
  obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h (range fun δ : ℕ => {μ ∈ hermitianDomain2 D μ₀ | ∀ F ∈ T ∩ factorialBoundedForms D μ₀ Γ δ, F μ = 0}) (range_nonempty _) (by
    rintro _ ⟨δ, rfl⟩
    exact ⟨_, inter_subset_left.trans t, rfl⟩)
  refine ⟨δ, _, inter_subset_right, Subset.antisymm (fun J a => ⟨a.1, fun f b => a.2 f b.1⟩) fun J a => ⟨a.1, fun f b => ?_⟩⟩
  obtain ⟨k, z⟩ := exists_factorial_bound_of_mem_forms (t b)
  exact (m ⟨max δ k, rfl⟩ (fun J a => ⟨a.1, fun f b => a.2 f ⟨b.1, factorial_forms_mono (le_max_left _ _) b.2⟩⟩) a).2 f ⟨b, factorial_forms_mono (le_max_right _ _) z⟩

def modularAction (γ : IntGL n) : Frame2 D μ₀ → Frame2 D μ₀ := productCoeff.modularAction (hgZero2 ℂ γ⁻¹)
theorem actOn_mul (γ β : IntGL n) (B : Frame2 D μ₀) : modularAction (γ * β) B = modularAction γ (modularAction β B) := by
  rw [modularAction, _root_.mul_inv_rev, cast_integral_matrix_mul]; exact (productCoeff.actOn_mul _ _).symm
theorem isForm_invariant_under_action (h : IsForm2 D μ₀ Γ k χ f) (u : γ ∈ Γ) (v : IsAdaptedFrame2 D μ₀ μ B) : f (modularAction γ B) = f B := h.inv _ (inv_mem u) μ B v
variable (c : KernelTestBounds D μ₀)
def H : Subgroup (IntGL n) where
  carrier := {γ | IsIntegralAutomorph D μ₀ γ}
  mul_mem' := fun {γ β} u v => show IsAut2 D μ₀ _ by rw [cast_integral_matrix_mul]; exact (c.grp _ _ u v).1
  one_mem' := show IsAut2 D μ₀ _ by rw [cast_integral_matrix_one]; exact ⟨by simp, by simp, by simp, by simp⟩
  inv_mem' := fun {γ} u => show IsAut2 D μ₀ _ by rw [← inv_eq_right_inv (cast_integral_matrix_inv_products γ).1]; exact (c.grp _ _ u u).2
variable {c}
theorem survives (h : γ ∈ H c) (v : IsAdaptedFrame2 D μ₀ μ B) : IsAdaptedFrame2 D μ₀ (ac γ μ) (modularAction γ B) := IsIntegralAutomorph.survives (inv_mem h :) v
theorem isForm_comp_of_conjugation (h : γ ∈ H c) (m : ∀ β ∈ Γ', γ * β * γ⁻¹ ∈ Γ) (a : IsForm2 D μ₀ Γ k χ f) : IsForm2 D μ₀ Γ' k χ (f ∘ modularAction γ) :=
  ⟨a.holo.comp (fun B _ => (productCoeff.analyticAt_modularAction _ B).analyticWithinAt) fun _ ⟨_, v⟩ => ⟨_, survives h v⟩,
    fun _ _ v g d => (congrArg (f · * _) (productCoeff.modularAction_rightMul_comm _)).trans (a.wt _ _ (survives h v) g d),
    fun β u _ B v => (congrArg f (show modularAction γ (modularAction β⁻¹ B) = modularAction (γ * β⁻¹ * γ⁻¹) (modularAction γ B) by
      rw [← actOn_mul, ← actOn_mul, inv_mul_cancel_right])).trans (isForm_invariant_under_action a (m _ (inv_mem u)) (survives h v)),
    fun s u _ B v => (congrArg f ((productCoeff.actOn_mul _ _).trans ((congrArg (productCoeff.modularAction · B) (IsIntegralAutomorph.nu2 (inv_mem h :) u).symm).trans
      (productCoeff.actOn_mul _ _).symm))).trans (a.index s u _ _ (survives h v)),
    fun μ B v => (a.bdd μ B v).imp fun _ e b t => (congrArg (‖f ·‖) ((productCoeff.actOn_mul _ _).trans (congrArg (productCoeff.modularAction · B) (by
      rw [← complexify_intMatrix]; exact (Matrix.map_mul (f := ofRealHom)).symm)))).trans_le (e _ (c.grp _ _ t (inv_mem h :)).1)⟩
variable (c)
include c
theorem closed_iff_block_separation : K D μ₀ Γ δ V ↔ V ⊆ hermitianDomain2 D μ₀ ∧ ∀ y B, IsAdaptedFrame2 D μ₀ y B → y ∉ V → ∃ f : Frame2 D μ₀ → ℂ, Condition Γ δ.factorial δ f ∧ f B ≠ 0 ∧
    ∀ x ∈ V, ∀ B', IsAdaptedFrame2 D μ₀ x B' → f B' = 0 := by
  classical
  refine closed_iff2.trans (and_congr_right fun _ => ⟨fun h y B v z => ?_, fun h y u z => ?_⟩)
  · obtain ⟨F, ⟨f, s, e⟩, p, q⟩ := h y v.1 z
    exact ⟨f, s, mt (e y B v).2 p, fun x u B' w => (e x B' w).1 (q x u)⟩
  obtain ⟨B, v⟩ := c.ex y u
  obtain ⟨f, s, p, q⟩ := h y B v z
  obtain ⟨k, -, t, g, x, e⟩ := s.exists_scaled_trace_projection
  refine ⟨fun μ => if ∀ B, IsAdaptedFrame2 D μ₀ μ B → f B = 0 then 0 else 1, ⟨f, s, fun μ B u => ⟨fun e => by_contra fun z =>
    one_ne_zero ((if_neg fun y => z (y B u)).symm.trans e), fun z => if_pos fun B' u' => ?_⟩⟩,
    (if_neg fun y => p (y B v)).trans_ne one_ne_zero, fun x u => if_pos (q x u)⟩
  obtain ⟨w, d, rfl⟩ := c.two μ B' B u' u
  rw [e, ← Finset.sum_congr rfl fun χ v => (x χ v).2.1.wt μ B' u' w d, ← Finset.sum_mul]
  exact mul_eq_zero_of_left ((e _).symm.trans z) _
theorem inv2 (a : IsArithmeticSubgroup D μ₀ Γ) (h : Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ) V) : hom_isSaturated ac Γ V ⊆ V :=
  fun _ ⟨_, u, x, v, e⟩ => (c.hull2 a h).le ⟨x, v, e ▸ eqv_action u x⟩
omit c in
theorem admissible_of_index (h : ShimuraComponentBounds.Index2 D μ₀ Γ i) : IsArithmeticSubgroup D μ₀ Γ := ⟨h.1, h.2.elim fun T k => ⟨T, T.finite_toSet, k.2⟩⟩
variable (nm : ∀ γ ∈ H c, ∀ β ∈ N, γ * β * γ⁻¹ ∈ N)
include nm
theorem closed_image_of_automorphism (h : γ ∈ H c) (v : K D μ₀ N δ V) : K D μ₀ N δ (ac γ '' V) := by
  rw [closed_iff_block_separation c] at v ⊢
  refine ⟨forall_mem_image.2 fun x u => IsIntegralAutomorph.mem_hom_iff_intertwines h (v.1 u), fun y B w z => ?_⟩
  obtain ⟨f, s, p, q⟩ := v.2 _ _ (survives (inv_mem h) w) fun u => z ⟨_, u, act_inv_act γ⁻¹ y⟩
  exact ⟨_, s.map (LinearMap.funLeft ℂ ℂ (modularAction γ⁻¹)) fun _ _ _ => isForm_comp_of_conjugation (inv_mem h) (nm _ (inv_mem h)), p,
    forall_mem_image.2 fun x u B' w => q x u _ (act_inv_act γ x ▸ survives (inv_mem h) w)⟩
theorem closed_saturation_index_sq (h : ShimuraComponentBounds.Index2 D μ₀ N i) (l : Γ ≤ H c) (v : K D μ₀ N δ V) : K D μ₀ Γ (i ^ 2 * δ) (hom_isSaturated ac Γ V) := by
  have hTransfer := inv2 c (admissible_of_index h) (v.imp fun T t => ⟨t.1.trans factorial_forms_subset_forms, t.2⟩)
  obtain ⟨-, S, s1, s2⟩ := h
  obtain ⟨Q, _, o, hOrbitSpec, hOrbitBound, hOrbitCover⟩ := PureShimuraBounds2.B.FormAlgebra.exists_finite_coset_reps (Λ := Γ) fun γ u => s2 γ (l u)
  replace hOrbitSpec := hOrbitSpec.trans s1
  refine (closed_iff_block_separation c).2 ⟨fun _ ⟨γ, u, x, w, e⟩ => e ▸ IsIntegralAutomorph.mem_hom_iff_intertwines (l u) (((closed_iff_block_separation c).1 v).1 w), fun y B w z => ?_⟩
  choose f f1 f2 hCombined3 using fun q => ((closed_iff_block_separation c).1 (closed_image_of_automorphism c nm (l (inv_mem (hOrbitBound q))) v)).2 y B w fun ⟨x, u, e⟩ =>
    z ⟨_, inv_mem (hOrbitBound q), x, u, e.symm⟩
  have h1 := block_finset_prod Finset.univ f1
  have h2 : (∏ q, f q) B ≠ 0 := (Finset.prod_apply _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun q _ => f2 q)
  have h3 : ∀ γ ∈ Γ, ∀ x ∈ V, ∀ B', IsAdaptedFrame2 D μ₀ (ac γ x) B' → (∏ q, f q) B' = 0 := fun γ u x t B' w =>
    (hOrbitCover γ u).1.elim fun q d => (Finset.prod_apply _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ q)
      (hCombined3 q _ ⟨_, hTransfer ⟨_, d, x, t, rfl⟩, by rw [act_mul2, act_inv_act]⟩ B' w))
  generalize ∏ q, f q = g at h1 h2 h3
  obtain ⟨q₀, d⟩ := (hOrbitCover 1 (one_mem _)).1
  rw [mul_one] at d
  obtain ⟨j, hjLtCard, hPowerSumNeZero⟩ : ∃ j < Fintype.card Q, ∑ q, g (modularAction (o q) B) ^ (j + 1) ≠ 0 := by_contra fun e => h2 (by
    obtain ⟨_, -, t, g', x, y⟩ := h1.exists_scaled_trace_projection
    rw [y, ← Finset.sum_congr rfl fun χ u => isForm_invariant_under_action (x χ u).2.1 d w, ← y]
    exact PureShimuraBounds2.B.FormAlgebra.eq_zero_of_power_sums_eq_zero (fun q => g (modularAction (o q) B)) (fun j u => by_contra fun t => e ⟨j, u, t⟩) q₀)
  have e : ∀ F : Frame2 D μ₀ → ℂ, (∑ q, LinearMap.funLeft ℂ ℂ (modularAction (o q))) F = fun B => ∑ q, F (modularAction (o q) B) := fun F =>
    (LinearMap.sum_apply _ _ _).trans (funext fun B => Finset.sum_apply _ _ _)
  have a := (block_finset_prod (Finset.range (j + 1)) fun _ => h1).map (Γ' := Γ) (∑ q, LinearMap.funLeft ℂ ℂ (modularAction (o q))) fun k χ F a => by
    have b := is_form_finset_sum Finset.univ fun q _ => isForm_comp_of_conjugation (l (hOrbitBound q)) (nm _ (l (hOrbitBound q))) a
    rw [e]
    refine ⟨b.holo, b.wt, fun β u x B' t => ?_, b.index, b.bdd⟩
    obtain ⟨π, p⟩ := (hOrbitCover _ (inv_mem u)).2
    exact (π.sum_comp fun q => F (modularAction (o q) (modularAction β⁻¹ B'))).symm.trans (Finset.sum_congr rfl fun q _ => (congrArg F (by
      rw [← actOn_mul, ← actOn_mul, inv_mul_cancel_right])).trans (isForm_invariant_under_action a (p q) (survives (l (hOrbitBound q)) t)))
  rw [e, Finset.prod_const, Finset.card_range] at a
  have i0 := hjLtCard.trans_le hOrbitSpec
  refine ⟨_, a.mono (Nat.factorial_dvd_factorial (Nat.le_mul_of_pos_left _ (pow_pos (Nat.zero_lt_of_lt i0) 2)))
    ((Nat.mul_le_mul i0 (Nat.mul_le_mul_right δ hOrbitSpec)).trans_eq (by ring)), hPowerSumNeZero, ?_⟩
  rintro _ ⟨γ, u, x, t, rfl⟩ B' w
  exact Finset.sum_eq_zero fun q _ => (congrArg (· ^ (j + 1)) (h3 _ (mul_mem (hOrbitBound q) u) x t _ (act_mul2 _ γ x ▸ survives (l (hOrbitBound q)) w))).trans
    (zero_pow j.succ_ne_zero)
omit c nm in
@[reducible] def hMeasA2 (n : ℕ) : MulAction (IntGL n) (Vec2 n ℂ) where
  smul := ac
  one_smul := act_one2
  mul_smul := act_mul2
attribute [local instance] hMeasA2
theorem exists_subgroup_transfer_data (aut : domainAutomorphismProperties) (sp : distinguishedSetsAreSubvarieties) (noetherian3 : FormsNoetherian) (p : μ₀ ∈ periodPoints2 D) (h : ShimuraComponentBounds.Index2 D μ₀ N i) (h' : ShimuraComponentBounds.Index2 D μ₀ Γ R) (l : N ≤ Γ) :
    ∃ T : Finset (IntGL n), T.card ≤ i ∧ DescentData Γ T (i ^ 2) (Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (forms2 D μ₀ N)) (Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ))
      (IsSpecialSet D μ₀ N) (IsSpecialSet D μ₀ Γ) (K D μ₀ N) (K D μ₀ Γ) := by
  classical
  obtain ⟨T, t1, t2⟩ := h.2
  have d := noetherian3 _ D μ₀ p N (admissible_of_index h)
  refine ⟨T.filter (· ∈ Γ), (Finset.card_filter_le _ _).trans t1, height_bound_of_offdiag d, height_bound_of_offdiag (noetherian3 _ D μ₀ p Γ (admissible_of_index h')),
    (height_bound_of_offdiag d).hcAux7 ((closed_iff_block_separation c (δ := 0)).2 ⟨empty_subset _, fun _ _ _ _ => ⟨1, block_one, one_ne_zero, nofun⟩⟩), fun Y Z y z =>
      closed_iff2.2 ⟨union_subset (closed_iff2.1 y).1 (closed_iff2.1 z).1, fun x u n =>
        let ⟨_, b1, b2, first_index_card_le_two_pow_T⟩ := (closed_iff2.1 y).2 x u fun v => n (.inl v)
        let ⟨_, c1, c2, finiteness_branch_of_auxiliary_results⟩ := (closed_iff2.1 z).2 x u fun v => n (.inr v)
        ⟨_, forms_mul_mem b1 c1, mul_ne_zero b2 c2, fun σ v => mul_eq_zero.2 (v.imp (first_index_card_le_two_pow_T σ) (finiteness_branch_of_auxiliary_results σ))⟩⟩, d, fun t m => (Finset.mem_filter.1 m).2,
    fun γ g => ?_, fun ⟨S, z, e⟩ => ⟨S, fun F m => (z m).imp fun f y => ⟨y.1.map .id fun _ _ _ a =>
      ⟨a.holo, a.wt, fun γ g => a.inv γ (l g), a.index, a.bdd⟩, y.2⟩, e⟩,
    fun {δ 𝒱} ⟨V, v⟩ k => closed_iff2.2 ⟨(sInter_subset_of_mem v).trans (closed_iff2.1 (k V v)).1, fun x u z => ?_⟩,
    fun k => ⟨fun γ g => closed_image_of_automorphism c nm (h'.1 γ g) k, closed_saturation_index_sq c nm h h'.1 k⟩, inv2 c (admissible_of_index h'), fun Y => ?_, fun z => ⟨(sp _ D μ₀ p N _ (admissible_of_index h) z).1, ?_⟩⟩
  · obtain ⟨t, m, u⟩ := t2 γ (h'.1 γ g)
    exact ⟨t, Finset.mem_filter.2 ⟨m, by simpa using mul_mem g (inv_mem (l u))⟩, fun Y y => PureShimuraBounds2.B.LayeredIndex.smul_eq_of_inv_mul_mem (inv2 c (admissible_of_index h) y) u⟩
  · obtain ⟨W, w, y⟩ : ∃ W ∈ 𝒱, x ∉ W := by simpa using z
    exact ((closed_iff2.1 (k W w)).2 x u y).imp fun F a => ⟨a.1, a.2.1, fun σ s => a.2.2 σ (s W w)⟩
  · simp only [isSpecial_iff_orbit_subdomain aut p]
    exact ⟨fun ⟨U, u, t, e⟩ => ⟨_, ⟨U, u, t, rfl⟩, e.trans (orbit_orbit_of_le l).symm⟩, fun ⟨_, ⟨U, u, t, e⟩, e'⟩ => ⟨U, u, t,
      e'.trans ((congrArg _ e).trans (orbit_orbit_of_le l))⟩⟩
  · intro γ g
    replace g : γ ∈ H c := h'.1 γ g
    obtain ⟨U, u, t, rfl⟩ := (isSpecial_iff_orbit_subdomain aut p).1 z
    obtain ⟨U', u', e⟩ := act_image_subdomain g u
    refine (isSpecial_iff_orbit_subdomain aut p).2 ⟨U', u', e ▸ t.image _, e ▸ Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨β, v, x, m, rfl⟩, rfl⟩
      exact ⟨_, nm _ g β v, _, ⟨x, m, rfl⟩, show ac γ _ = _ by rw [act_mul2, act_inv_act, act_mul2]⟩
    · rintro _ ⟨β, v, _, ⟨x, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, nm _ (inv_mem g) β v, x, m, rfl⟩, show ac γ _ = _ by simp only [← act_mul2]; simp [mul_assoc]⟩
end MixedShimura3.FormDescent
namespace ShimuraComponentBounds
open PureShimura2 MixedShimura3 MixedShimura3.FormDescent GrowthBounds

theorem subgroup_descent_of_noetherian (aut : domainAutomorphismProperties) (sp : distinguishedSetsAreSubvarieties) (noetherian3 : FormsNoetherian) : ComponentBoundsTransfer := fun n D μ₀ p Λ Γ R C coeffRing _ a b hAB h => by
  have c : productCoeff.KernelTestBounds D μ₀ := ⟨(aut _ D μ₀ p).1, fun μ u => ((aut _ D μ₀ p).2.1 μ u).1, fun _ => PeriodFrames.exists_frame_of_mem_domain aut p, fun _ _ _ => PeriodFrames.exists_invertible_frame_change aut p⟩
  obtain ⟨T, t1, t2⟩ := b.2
  obtain ⟨T', hTLower, hTUpper⟩ := a.2
  obtain ⟨N, U, n1, hNBound, hUSpec, hNPeriod, hUPeriod⟩ := PureShimuraBounds2.B.LayeredIndex.exists_subgroup_normalized_le_inf_coset_reps (H := H c) t2 hTUpper
  have i : Index2 D μ₀ N (R * R).factorial := ⟨fun γ g => b.1 γ (n1 g), U, hNPeriod.trans (Nat.factorial_le (Nat.mul_le_mul t1 hTLower)), hUPeriod⟩
  obtain ⟨P, -, u⟩ := exists_subgroup_transfer_data c hUSpec aut sp noetherian3 p i b n1
  obtain ⟨Q, hQSpec, q⟩ := exists_subgroup_transfer_data c hUSpec aut sp noetherian3 p i a hNBound
  let := hMeasA2 n
  refine transfer_finiteness_bound (fun x => (x + 1).factorial) id (fun _ _ _ l ⟨T, t, e⟩ => ⟨T, t.trans (factorial_forms_subset_forms_le l), e⟩) (fun _ _ ⟨T, t, e⟩ => ⟨T, t.trans forms_le_subset_factorial_forms, e⟩)
    (fun x => x.le_succ.trans (Nat.self_le_factorial _)) (u.up (pow_pos (Nat.factorial_pos _) 2) (q.dropUnit (transfer_finiteness_bound (K := CutOutInWeight2 D μ₀ Λ) id
      (fun x => (x + 1).factorial) (fun _ _ _ l ⟨T, t, e⟩ => ⟨T, t.trans (forms_le_subset_factorial_forms.trans (factorial_forms_mono l)), e⟩)
      (fun _ _ ⟨T, t, e⟩ => ⟨T, t.trans (factorial_forms_subset_forms_le le_rfl), e⟩) (fun _ => le_rfl) h fun _ => le_rfl))) fun δ => ?_
  have f : ∀ {j x}, Le (j + 3) (x + R) (R * R).factorial := ((Le.pairSub (Nat.le_add_left _ _)).mul (Le.pairSub (Nat.le_add_left _ _))).factorial3
  have s : ∀ {x a}, Le 99 (x + R) a → a ≤ PureShimuraBounds2.A 1 (x + R) := fun l =>
    have : 65536 ≤ R := coeffRing
    (le_E_one_of_Le (ScaleAtLeast65536.mono coeffRing (Nat.le_add_left _ _)) l).trans (explicit_le_ack_six (by omega) (by omega))
  exact s (((f.pow Le.discriminant_estimates_le_bound).mul ((Le.pow Le.discriminant_estimates_le_bound (Le.of_le2 hQSpec f)).mul ((Le.of_le2 hQSpec f).mul (Le.pairSub ((hAB
    (s (((f.pow Le.discriminant_estimates_le_bound).mul (Le.pairSub (Nat.le_add_right _ _))).add Le.discriminant_estimates_le_bound).factorial3)).trans (Nat.le_add_right _ _)))))).add Le.discriminant_estimates_le_bound).factorial3
theorem stepIndex (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (emb : coordinateEmbeddingExists) (grp : compatibleLevelsExist) (hPrimeCase : FormClosedImpliesCoordinateClosed) (aut : domainAutomorphismProperties) (hOrderAux : formClosureAndSeparation) (sp : distinguishedSetsAreSubvarieties) : ComponentBoundsTransfer :=
  subgroup_descent_of_noetherian aut sp (forms_noetherian_of_embedding a.b.stabilizer2 x.base emb grp hPrimeCase aut hOrderAux)
end ShimuraComponentBounds
