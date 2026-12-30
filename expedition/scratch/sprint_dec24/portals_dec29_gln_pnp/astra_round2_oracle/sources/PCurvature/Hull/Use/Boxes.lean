import PCurvature.Hull.Use.Combo
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

noncomputable section
namespace PCurvatureTheory.Hull
open Filter Real NNReal MvPolynomial Pointwise

variable {T I J m m' σ : Type} {𝓢 : Scale T} [Fintype I] [Fintype J] [Fintype m] [Fintype m'] [Fintype σ]

theorem Use.norm_coeff_le {f : MvPolynomial σ ℂ} {M : ℝ} (h : ∀ z, (∀ s, dist (z s) (0 : ℂ) ≤ 1) → ‖f.eval z‖ ≤ M) (k) : ‖f.coeff k‖ ≤ M := by
  classical
  obtain ⟨D, h0, hD⟩ := ((eventually_ne_atTop 0).and
    ((insert k f.support).eventually_all.2 fun l _ => eventually_all.2 fun s => eventually_gt_atTop (l s))).exists
  have : NeZero D := ⟨h0⟩
  let ψ := ZMod.stdAddChar (N := D)
  have one (x) : ‖ψ x‖ = 1 := Circle.norm_coe _
  have e : ∑ x : σ → ZMod D, f.eval (ψ ∘ x) * ∏ s, ψ (-(x s * k s)) = f.coeff k * D ^ Fintype.card σ := by
    have (l : σ →₀ ℕ) (s x) : ψ x ^ l s * ψ (-(x * k s)) = ψ (x * (l s - k s)) := by
      rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]; ring_nf
    simp only [eval_eq', Finset.sum_mul, mul_assoc, ← Finset.prod_mul_distrib, Function.comp, this]
    rw [Finset.sum_comm]
    have (l : σ →₀ ℕ) := Fintype.prod_sum fun s x => ψ (x * (l s - k s))
    simp only [← Finset.mul_sum, ← this]
    simp only [ψ, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar D)]
    rw [Finset.sum_eq_single k (fun l hl ne => ?_) (by simp +contextual)]
    · simp
    obtain ⟨s, hs⟩ := DFunLike.ne_iff.1 ne
    rw [Finset.prod_eq_zero (Finset.mem_univ s), mul_zero]
    simp [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hD l (Finset.mem_insert_of_mem hl) s), Nat.mod_eq_of_lt (hD k (by simp) s), hs]
  have := norm_sum_le_of_le Finset.univ (f := fun x : σ → ZMod D => f.eval (ψ ∘ x) * ∏ s, ψ (-(x s * k s))) (n := fun _ => M)
    fun x _ => by simpa [one] using h (ψ ∘ x) (by simp [one])
  rw [e] at this
  exact le_of_mul_le_mul_right (a := (D : ℝ) ^ Fintype.card σ) (by simpa [mul_comm] using this) (by positivity)

omit [Fintype J] [Fintype σ] in
theorem mem_degs {d : J → σ → ℝ≥0} {N : ℕ} {f} : f ∈ degs d N ↔ ∀ j s (k : σ →₀ ℕ), (d j s : ℝ) * N < k s → (f j).coeff k = 0 := by
  refine forall₂_congr fun j s => ?_
  have h0 : 0 ≤ (d j s : ℝ) * N := by positivity
  rw [← Nat.le_floor_iff h0, degreeOf_le_iff]
  simp only [Nat.le_floor_iff h0, mem_support_iff, ← not_le, ne_eq, not_imp_comm]

def Use.Form (𝓢 : Scale T) (ℓ : T → (J → MvPolynomial σ ℂ) → MvPolynomial σ ℂ) : Prop := ∃ A : J → 𝓢.coeffs, ∀ t f, ℓ t f = ∑ j, (A j).1 t • f j

open Use

omit [Fintype σ] in
theorem Use.form (A : m → 𝓢.coeffs) (e : m → J) : Form (σ := σ) 𝓢 fun t f => ∑ i, (A i).1 t • f (e i) := by
  classical
  refine ⟨fun j => ∑ i with e i = j, A i, fun t f => ?_⟩
  refine (Finset.sum_fiberwise _ e fun i => (A i).1 t • f (e i)).symm.trans ?_
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl (by simp +contextual)

namespace Cut
variable {K K' : T → Set (J → MvPolynomial σ ℂ)} {ℓ ℓ' : T → (J → MvPolynomial σ ℂ) → MvPolynomial σ ℂ}

section
omit [Fintype σ]

theorem congr (h : Cut 𝓢 K) (e : ∀ᶠ t in 𝓢.filter, ∀ f, f ∈ K' t ↔ f ∈ K t) : Cut 𝓢 K' := by
  obtain ⟨I, _, A, c, r, b, hr, h⟩ := h
  exact ⟨I, ‹_›, A, c, r, b, hr, by filter_upwards [h, e] with t h e f using (e f).trans (h f)⟩

theorem le (h : Form 𝓢 ℓ) (c : σ → ℂ) {r : σ → ℝ} (hr : ∀ s, 0 < r s) (b : ℝ≥0) :
    Cut 𝓢 fun t => {f | ∀ z, (∀ s, dist (z s) (c s) ≤ r s) → ‖(ℓ t f).eval z‖ ≤ (b : ℝ) ^ 𝓢.N t} := by
  obtain ⟨A, h⟩ := h
  exact ⟨Unit, inferInstance, fun _ => A, fun _ => c, fun _ => r, fun _ => b, fun _ => hr, by simp [h]⟩

theorem all {K : I → T → Set (J → MvPolynomial σ ℂ)} (h : ∀ i, Cut 𝓢 (K i)) : Cut 𝓢 fun t => {f | ∀ i, f ∈ K i t} := by
  choose I' _ A c r b hr h using h
  exact ⟨Σ i, I' i, inferInstance, fun i => A _ i.2, fun i => c _ i.2, fun i => r _ i.2, fun i => b _ i.2, fun i => hr _ i.2,
    (eventually_all.2 h).mono fun t h f => by simp [h, Sigma.forall]⟩

theorem inter (h : Cut 𝓢 K) (h' : Cut 𝓢 K') : Cut 𝓢 fun t => K t ∩ K' t :=
  (all (K := fun b : Bool => cond b K' K) (by simp [h, h'])).congr (by simp)

theorem comp {K : T → Set (m → MvPolynomial σ ℂ)} (h : Cut 𝓢 K) (e : m → J) : Cut 𝓢 fun t => {f | f ∘ e ∈ K t} := by
  obtain ⟨I, _, A, c, r, b, hr, h⟩ := h
  exact (all fun i => le (form (A i) e) (c i) (hr i) (b i)).congr (h.mono fun t h f => by simp [h])

theorem smul (h : Cut 𝓢 K) (a : ℝ) : Cut 𝓢 fun t => (exp (a * 𝓢.N t) : ℂ) • K t := by
  obtain ⟨I, _, A, c, r, b, hr, h⟩ := h
  refine ⟨I, ‹_›, A, c, r, fun i => (exp a).toNNReal * b i, hr, h.mono fun t h f => ?_⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by simp), h]
  simp only [Pi.smul_apply, smul_eval, mul_left_comm _ (_⁻¹), ← Finset.mul_sum, norm_mul, norm_inv, Complex.norm_of_nonneg (exp_nonneg _),
    inv_mul_le_iff₀ (exp_pos _), NNReal.coe_mul, coe_toNNReal _ (exp_nonneg a), mul_pow, ← exp_nat_mul, mul_comm a]

theorem convex (h : Cut 𝓢 K) : ∀ᶠ t in 𝓢.filter, conv (K t) ⊆ K t := by
  obtain ⟨I, _, A, c, r, b, -, h⟩ := h
  refine h.mono fun t h f hf => (h f).2 fun i z hz => ?_
  simpa using Combo.norm_le hf (∑ j, (A i j).1 t • (aeval z).toLinearMap ∘ₗ .proj j) (b := b i ^ 𝓢.N t) (by positivity)
    fun g hg => by simpa using (h g).1 hg i z hz

end

theorem eq (h : Form 𝓢 ℓ) (j : J) : Cut 𝓢 fun t => {f | ℓ t f = f j} := by
  classical
  obtain ⟨A, h⟩ := h
  obtain ⟨B, h'⟩ := form (σ := σ) (𝓢 := 𝓢) (m := Unit) 1 fun _ => j
  have : Form 𝓢 fun t f => ℓ t f - f j := ⟨A - B, fun t f => by simp [sub_smul, ← h, ← h']⟩
  refine (le this (fun _ => 0) (fun _ => one_pos) 0).congr ((𝓢.tendsto.eventually_ne_atTop 0).mono fun t ht f => ?_)
  refine ⟨fun (e : _ = _) z _ => by simp [e], fun H => sub_eq_zero.1 (MvPolynomial.ext _ _ fun k => ?_)⟩
  simpa [ht] using norm_coeff_le H k

end Cut

namespace IsBox
variable {S S' : T → Set (m → MvPolynomial σ ℂ)}

section
omit [Fintype σ] [Fintype m]

theorem congr (h : IsBox 𝓢 S) (e : ∀ᶠ t in 𝓢.filter, S' t = S t) : IsBox 𝓢 S' := by
  obtain ⟨J, _, out, d, K, hK, hM, h⟩ := h
  exact ⟨J, ‹_›, out, d, K, hK, hM, EventuallyEq.trans e h⟩

theorem convex (h : IsBox 𝓢 S) : ∀ᶠ t in 𝓢.filter, conv (S t) = S t := by
  obtain ⟨J, _, out, d, K, hK, -, h⟩ := h
  filter_upwards [h, hK.convex] with t h hK
  rw [h]
  refine (conv_image (LinearMap.funLeft ℂ (MvPolynomial σ ℂ) out) _).trans (congrArg _ (subset_antisymm (fun f hf => ?_) fun _ => .mem))
  refine ⟨mem_degs.2 fun j s k lt => ?_, hK (Combo.subset hf Set.inter_subset_right)⟩
  simpa using Combo.norm_le hf (lcoeff ℂ k ∘ₗ .proj j) le_rfl fun g hg => by simpa using mem_degs.1 hg.1 j s k lt

theorem cut [Fintype m] (h : IsBox 𝓢 S) (h' : Cut 𝓢 S') : IsBox 𝓢 fun t => S t ∩ S' t := by
  obtain ⟨J, _, out, d, K, hK, ⟨C, hM⟩, h⟩ := h
  refine ⟨J, inferInstance, out, d, _, hK.inter (h'.comp out), ⟨C, hM.mono fun t h f hf => ?_⟩, h.mono fun t h => ?_⟩
  · exact h f ⟨hf.1, hf.2.1⟩
  · simp only [h, ← Set.inter_assoc]; exact (Set.image_inter_preimage (· ∘ out) _ (S' t)).symm

omit [Fintype m'] in
theorem comp (h : IsBox 𝓢 S) (e : m' → m) : IsBox 𝓢 fun t => (· ∘ e) '' S t := by
  obtain ⟨J, _, out, d, K, hK, hM, h⟩ := h
  exact ⟨J, ‹_›, out ∘ e, d, K, hK, hM, h.mono fun t h => by simp only [h, Set.image_image]; rfl⟩

theorem smul (h : IsBox 𝓢 S) (a : ℝ) : IsBox 𝓢 fun t => (exp (a * 𝓢.N t) : ℂ) • S t := by
  obtain ⟨J, _, out, d, K, hK, ⟨C, hM⟩, h⟩ := h
  have e (t) : degs d (𝓢.N t) ∩ (exp (a * 𝓢.N t) : ℂ) • K t = (exp (a * 𝓢.N t) : ℂ) • (degs d (𝓢.N t) ∩ K t) := by
    ext f; simp [Set.mem_smul_set_iff_inv_smul_mem₀, mem_degs]
  refine ⟨J, ‹_›, out, d, _, hK.smul a, ⟨a + C, hM.mono fun t h => ?_⟩, h.mono fun t h => ?_⟩ <;> simp only [e]
  · rintro _ ⟨f, hf, rfl⟩ j k
    simp only [Pi.smul_apply, coeff_smul, norm_smul, Complex.norm_of_nonneg (exp_nonneg _), add_mul, exp_add]
    gcongr; exact h f hf j k
  · simp only [h, ← Set.image_smul, Set.image_image]; rfl

theorem pi {S : I → T → Set (m → MvPolynomial σ ℂ)} (h : ∀ l, IsBox 𝓢 (S l)) :
    IsBox 𝓢 fun t => {f : I × m → MvPolynomial σ ℂ | ∀ l, (fun μ => f (l, μ)) ∈ S l t} := by
  choose J _ out d K hK hM h using h
  choose C hM using hM
  obtain ⟨D, hD⟩ := Finite.exists_le C
  refine ⟨Σ l, J l, inferInstance, fun x => ⟨_, out x.1 x.2⟩, fun j => d _ j.2, _, Cut.all fun l => (hK l).comp (Sigma.mk l),
    ⟨D, (eventually_all.2 hM).mono fun t h f hf j k => ?_⟩, (eventually_all.2 h).mono fun t h => Set.ext fun f => ?_⟩
  · exact (h j.1 (f ∘ Sigma.mk j.1) ⟨fun _ => hf.1 ⟨_, _⟩, hf.2 _⟩ j.2 k).trans (by gcongr; exact hD _)
  simp only [h]
  refine ⟨fun H => ?_, fun ⟨g, hg, e⟩ l => e ▸ ⟨g ∘ Sigma.mk l, ⟨fun _ => hg.1 ⟨_, _⟩, hg.2 _⟩, rfl⟩⟩
  choose g hg e using H
  exact ⟨fun j => g _ j.2, ⟨fun j => (hg _).1 _, fun l => (hg l).2⟩, funext fun x => congrFun (e x.1) x.2⟩

end

theorem image (h : IsBox 𝓢 S) (A : T → m' → m → ℂ) (hA : ∀ i j, (A · i j) ∈ 𝓢.coeffs) :
    IsBox 𝓢 fun t => (fun f i => ∑ j, A t i j • f j) '' S t := by
  obtain ⟨J, _, out, d, K, hK, ⟨C, hM⟩, h⟩ := h
  have e (i : m') := Cut.eq (form (σ := σ) (𝓢 := 𝓢) (J := J ⊕ m') (fun j : m => ⟨(A · i j), hA i j⟩) fun j => Sum.inl (out j)) (Sum.inr i)
  have := (hK.comp (J := J ⊕ m') Sum.inl).inter (Cut.all e)
  refine ⟨J ⊕ m', inferInstance, .inr, Sum.elim d fun _ s => ∑ j, d j s, _, this, ⟨1 + (1 + C), ?_⟩, h.mono fun t h => ?_⟩
  · filter_upwards [hM, eventually_all.2 fun i => eventually_all.2 fun j => 𝓢.slow _ (hA i j) 1 one_pos,
      𝓢.tendsto.eventually (poly_le_exp (Fintype.card m) 0 one_pos)] with t h hA le f hf
    have h := h (f ∘ .inl) ⟨fun j => hf.1 (.inl j), hf.2.1⟩
    rintro (j | i) k
    · exact (h j k).trans (by gcongr; linarith)
    rw [← show _ = f (.inr i) from hf.2.2 i, coeff_sum]
    refine (norm_sum_le_of_le _ (n := fun _ => exp (1 * 𝓢.N t) * exp (C * 𝓢.N t)) fun j _ => ?_).trans ?_
    · rw [coeff_smul, norm_smul]; exact mul_le_mul (hA i j) (h (out j) k) (norm_nonneg _) (exp_nonneg _)
    · simp only [add_mul, exp_add, Finset.sum_const, nsmul_eq_mul]; gcongr; simpa using le
  simp only [h, Set.image_image]
  refine Set.ext fun g => Iff.symm ⟨?_, ?_⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f ∘ Sum.inl, ⟨fun j => hf.1 (.inl j), hf.2.1⟩, funext fun i => hf.2.2 i⟩
  rintro ⟨f, hf, rfl⟩
  refine ⟨Sum.elim f fun i => ∑ j, A t i j • f (out j), ⟨mem_degs.2 ?_, hf.2, fun _ => rfl⟩, rfl⟩
  rintro (j | i) s k lt
  · exact mem_degs.1 hf.1 j s k lt
  have (j : J) : (f j).coeff k = 0 := mem_degs.1 hf.1 j s k <| lt.trans_le' <|
    mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (Finset.single_le_sum (f := (d · s)) (by simp) (Finset.mem_univ j))) (Nat.cast_nonneg _)
  simp [coeff_sum, this]

theorem inter (h : IsBox 𝓢 S) (h' : IsBox 𝓢 S') : IsBox 𝓢 fun t => S t ∩ S' t := by
  refine (((pi (S := fun b : Bool => cond b S' S) (by simp [h, h'])).cut
    (Cut.all fun μ => Cut.eq (form (m := Unit) 1 fun _ => (false, μ)) (true, μ))).comp (true, ·)).congr (.of_forall fun t => Set.ext fun f => ?_)
  refine ⟨fun h => ⟨f ∘ Prod.snd, by simpa using h, rfl⟩, fun ⟨g, ⟨h, e⟩, e'⟩ => e' ▸ ⟨?_, h true⟩⟩
  have e : ∀ μ, g (false, μ) = g (true, μ) := by simpa using e
  simpa [e] using! h false

end IsBox

end PCurvatureTheory.Hull
