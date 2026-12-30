import PCurvature.Hull.Use.Calculus
import PCurvature.Hull.Use.Orthogonal

noncomputable section
namespace PCurvatureTheory.Hull
open Filter NumberField Module Real Submodule
open Fintype (card)

variable {F : Type} [Field F] [NumberField F] {T m σ κ Λ : Type} {𝓢 : Scale T} {ι : F →+* ℂ} [Fintype m] [Fintype σ] [DecidableEq σ] [Fintype κ] [Fintype Λ]
  {a a' ε L : ℝ} {N : ℕ}

theorem hull_le_hull {S S' : Set (κ → ℂ)} (le : a ≤ a') (h : ∀ x ∈ S, Combo S' (exp ((a' - a) * N)) x) : hull ι (conv S) L a N ≤ hull ι (conv S') L a' N := by
  refine span_mono fun v ⟨low, b, hb, near⟩ => ⟨fun k => (low k).imp_right (·.trans (by gcongr)), _,
    Combo.shrink (by simpa using Combo.trans hb h (exp_nonneg _)), le_of_eq_of_le ?_ (near.trans (by gcongr))⟩
  rw [Complex.coe_smul, smul_smul, ← exp_add]; ring_nf

theorem hull_conv_mono (S : Set (κ → ℂ)) (le : a ≤ a') : hull ι (conv S) L a N ≤ hull ι (conv S) L a' N :=
  hull_le_hull le fun _ h => (Combo.mem h).mono (one_le_exp (by bound))

section
variable {S S' : T → Set (m → MvPolynomial σ ℂ)}

theorem Within.hull_le (h : Within 𝓢 S S') (ι : F →+* ℂ) (w L) (lt : a < a') :
    ∀ᶠ t in 𝓢.filter, hullOf ι (S t) w L a (𝓢.N t) ≤ hullOf ι (S' t) w L a' (𝓢.N t) :=
  (h _ (sub_pos.2 lt)).mono fun _ h => hull_le_hull lt.le (Set.forall_mem_image.2 fun x hx => (h x hx).map _)

omit [Fintype m] [DecidableEq σ] in
theorem IsBox.exists_box (h : IsBox 𝓢 S) : ∃ (B : Box m σ) (A : B.I → B.J → 𝓢.coeffs), ∀ᶠ t in 𝓢.filter, ∀ W,
    B.body (fun i j => (A i j).1 t) W (𝓢.N t) = jet W '' S t ∧ conv (jet W '' S t) = jet W '' S t := by
  have convex := h.convex
  obtain ⟨J, _, out, d, K, ⟨I, _, A, c, r, b, hr, hK⟩, ⟨C, hM⟩, h⟩ := h
  refine ⟨⟨I, J, out, d, (exp C).toNNReal, c, r, hr, b⟩, A, ?_⟩
  filter_upwards [hK, hM, h, convex] with t hK hM h convex W
  refine ⟨?_, by rw [conv_image, convex]⟩
  rw [h]
  refine Set.ext fun x => ⟨fun ⟨f, deg, _, le, e⟩ => ⟨_, ⟨f, ⟨deg, (hK f).2 le⟩, rfl⟩, funext fun k => (e k.1 k.2).symm⟩, ?_⟩
  rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  exact ⟨f, hf.1, by simpa [exp_nonneg, ← exp_nat_mul, mul_comm C] using hM f hf, (hK f).1 hf.2, fun _ _ => rfl⟩

omit [Fintype m] [Fintype σ] [DecidableEq σ] in
theorem Boxed.modest (h : Boxed 𝓢 S) : Modest 𝓢 S := by
  obtain ⟨B, ⟨J, _, out, d, K, -, ⟨C, hM⟩, e⟩, le, -⟩ := h
  refine ⟨1 + C, ?_⟩
  filter_upwards [hM, e, le 1 one_pos] with t hM e le f hf μ k
  rw [add_mul, exp_add]
  refine (le f hf).norm_le (MvPolynomial.lcoeff ℂ k ∘ₗ .proj μ) (exp_nonneg _) ?_
  rw [e]; rintro _ ⟨g, hg, rfl⟩; exact hM g hg _ k

end

omit [NumberField F] in
theorem Near.lose {S S' : Set (κ → ℂ)} {Z} {R R' d : ℝ} (h : Near ι S Z (exp (-R * N)) d) (h' : ∀ x ∈ S', Combo S (exp ((R - R') * N)) x) :
    Near ι S' Z (exp (-R' * N)) d := by
  convert h.combo (exp_nonneg _) h' using 1
  rw [← exp_add]; ring_nf

def Use.term (W : ℕ) (l : Λ) : (Λ × m → MvPolynomial σ ℂ) →ₗ[ℂ] Jet m σ W ℂ := jet W ∘ₗ .funLeft ℂ _ (l, ·)

omit [Fintype m] [DecidableEq σ] [Fintype Λ] in
theorem Use.term_apply (W : ℕ) (l : Λ) (f : Λ × m → MvPolynomial σ ℂ) : term W l f = jet W fun μ => f (l, μ) := rfl

open Use

theorem Small.combo {𝒰 : Filter ℕ} (top : 𝒰 ≤ atTop) {c : Λ → ℕ → F} (h : ∀ l, Small 𝒰 (c l)) (ι : F →+* ℂ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in 𝒰, ∀ {κ : Type} {X : Set (κ → ℂ)} {C : ℝ} {v : Λ → κ → ℂ}, (∀ l, c l ≠ 0 → Combo X (exp (C * N)) (v l)) →
      Combo X (exp ((C + ε) * N)) (∑ l, ι (c l N) • v l) := by
  filter_upwards [eventually_all.2 fun l => (h l).norm_le top ι (half_pos hε), top (poly_le_exp (card Λ) 0 (half_pos hε))] with N h le κ X C v hv
  refine (Combo.sum _ (r := fun _ => exp (ε / 2 * N) * exp (C * N)) fun l _ => ?_).mono ?_
  · by_cases e : c l = 0
    · simpa [e] using Combo.zero.mono (by positivity)
    · exact ((hv l e).smul _).mono (by grw [h])
  · have le : card Λ ≤ exp (ε / 2 * N) := by simpa using le
    grw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, le, ← exp_add, ← exp_add]; ring_nf; rfl

variable [IsGalois ℚ F] (K : TheoremK) (hι : ¬ComplexEmbedding.IsReal ι) [Nonempty σ] {𝒰 : Ultrafilter ℕ}
include K hι

theorem Boxed.part_one {top : (𝒰 : Filter ℕ) ≤ atTop} {S : ℕ → Set (m → MvPolynomial σ ℂ)} {S' : ℕ → Set (Λ × m → MvPolynomial σ ℂ)}
    (hS : Boxed (.small ι top) S) (hS' : Boxed (.small ι top) S') {c : Λ → ℕ → ℂ} (hc : Orthogonal 𝒰 ι c) {w : ℕ} {L R R' : ℝ} (ha : a < a') (hR : R' < R)
    (h : ∀ δ > 0, ∀ᶠ N : ℕ in 𝒰, Near ι ((fun f => ∑ l, c l N • jet (w * N) fun μ => f (l, μ)) '' S' N) (hullOf ι (S N) w L a N)
      (exp (-R * N)) (δ * N ^ card σ)) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in 𝒰, Near ι (⋃ l, (fun f => c l N • jet (w * N) fun μ => f (l, μ)) '' S' N) (hullOf ι (S N) w L a' N) (exp (-R' * N)) (ε * N ^ card σ) := by
  obtain ⟨P, hP, le, ge⟩ := hS
  obtain ⟨P', hP', le', ge'⟩ := hS'
  obtain ⟨B, A, e⟩ := hP.exists_box
  obtain ⟨B', A', e'⟩ := hP'.exists_box
  have (x : (Scale.small ι top).coeffs) : ∃ y, Small 𝒰 y ∧ ∀ N, ι (y N) = x.1 N := x.2.imp fun _ => .imp_right congrFun
  choose y small hy using this
  obtain ⟨a₁, h₁, ha⟩ := exists_between ha
  obtain ⟨a₂, h₂, ha⟩ := exists_between ha
  obtain ⟨R₂, l₂, hR⟩ := exists_between hR
  obtain ⟨R₁, l₁, hR⟩ := exists_between hR
  obtain ⟨δ, hδ, H⟩ := (K F ι hι m σ).1 𝒰 top Λ c hc ε hε
  have H := H B (fun N i j => y (A i j) N) (fun _ _ => small _) B' (fun N i j => y (A' i j) N) (fun _ _ => small _) w L a₁ a₂ R₁ R₂ h₂ l₁
  simp only [Box.hull, hy] at H
  specialize H <| by
    filter_upwards [h δ hδ, e, e', le.hull_le ι w L h₁, ge' _ (sub_pos.2 hR)] with N h e e' le ge'
    rw [(e _).1, (e' _).1, ← (e _).2]
    refine (h.mono le_rfl le le_rfl le_rfl).lose ?_
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    simpa only [LinearMap.sum_apply] using! (ge' f hf).map (∑ l, c l N • term (w * N) l)
  filter_upwards [H, e, e', ge.hull_le ι w L ha, le' _ (sub_pos.2 l₂)] with N h e e' ge le'
  rw [(e _).1, (e' _).1, ← (e _).2] at h
  refine (h.mono le_rfl ge le_rfl le_rfl).lose ?_
  rintro _ ⟨_, ⟨l, rfl⟩, f, hf, rfl⟩
  exact ((le' f hf).map (c l N • term (w * N) l)).subset (Set.image_subset_iff.2 fun g hg => ⟨_, ⟨g, hg, rfl⟩, l, rfl⟩)

variable (m σ) in
theorem exists_loss [top : Fact ((𝒰 : Filter ℕ) ≤ atTop)] (U : Submodule (FN ι 𝒰) (CN 𝒰)) [FiniteDimensional (FN ι 𝒰) U] :
    ∃ e : ℝ, ∀ (Λ : Type) [Fintype Λ] (c : Λ → moderate 𝒰), LinearIndependent (FN ι 𝒰) (fun l => CN.mk (c l)) →
    ∀ (S : ℕ → Set (m → MvPolynomial σ ℂ)) (S' : ℕ → Set (Λ × m → MvPolynomial σ ℂ)), Boxed (.small ι top.1) S → Boxed (.small ι top.1) S' →
    ∀ (w : ℕ) (L a a' R : ℝ), a < a' →
    (∀ l, CN.mk (c l) ∉ U → ∀ᶠ N : ℕ in 𝒰, ∀ f ∈ S' N, ‖jet (w * N) fun μ => f (l, μ)‖ ≤ exp (-(R + 1) * N)) →
    (∀ δ > 0, ∀ᶠ N : ℕ in 𝒰, Near ι ((fun f => ∑ l, (c l).1 N • jet (w * N) fun μ => f (l, μ)) '' S' N) (hullOf ι (S N) w L a N)
      (exp (-(R + e) * N)) (δ * N ^ card σ)) →
    ∀ ε > 0, ∀ᶠ N : ℕ in 𝒰, Near ι (⋃ l, (fun f => jet (w * N) fun μ => f (l, μ)) '' S' N) (hullOf ι (S N) w L a' N) (exp (-R * N)) (ε * N ^ card σ) := by
  classical
  obtain ⟨s, -, hs, eU⟩ := CN.Orth.empty.extend (Module.Finite.iff_fg.1 ‹FiniteDimensional _ U›)
  rw [Finset.coe_empty, span_empty, sup_bot_eq] at eU
  obtain ⟨C, hC⟩ := hs.orthogonal.moderate
  refine ⟨C + 3, fun Λ _ c li S S' hS hS' w L a a' R ha far h ε hε => ?_⟩
  obtain ⟨t, sub, ht, eV⟩ := hs.extend (fg_span (Set.finite_range fun l => CN.mk (c l)))
  have expand {u} (sub : u ⊆ t) {y} (h : y ∈ span (FN ι 𝒰) (u : Set (CN 𝒰))) :
      ∃ M : t → smallRing F top.1, ∑ x, FN.mk ι (M x) • x.1 = y ∧ ∀ x : t, x.1 ∉ u → M x = 0 := by
    obtain ⟨f, -, rfl⟩ := mem_span_finset.1 h
    choose g hg using fun x => FN.mk_surjective (f x)
    refine ⟨fun x => if x.1 ∈ u then g x else 0, ?_, by simp +contextual⟩
    rw [Finset.sum_coe_sort t fun x => FN.mk ι (if x ∈ u then g x else 0) • x]
    exact (Finset.sum_subset_zero_on_sdiff sub (by simp +contextual) (by simp +contextual [hg])).symm
  have (l : Λ) : ∃ M : t → smallRing F top.1, ∑ x, FN.mk ι (M x) • x.1 = CN.mk (c l) ∧ (CN.mk (c l) ∈ U → ∀ x : t, x.1 ∉ s → M x = 0) := by
    by_cases h : CN.mk (c l) ∈ U
    · exact (expand sub (eU ▸ h)).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact (expand subset_rfl (eV ▸ mem_sup_left (subset_span ⟨l, rfl⟩))).imp fun _ e => ⟨e.1, (absurd · h)⟩
  choose M hM zero using this
  obtain ⟨ρ, hρ⟩ := (Finsupp.linearCombination (FN ι 𝒰) fun l => CN.mk (c l)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 li)
  choose P hP using fun (x : t) l => FN.mk_surjective (ρ x l)
  have inv (k l) : ∀ᶠ N in 𝒰, ∑ x, (P x k).1 N * (M l x).1 N = if l = k then 1 else 0 := by
    have : FN.mk ι (∑ x, P x k * M l x) = FN.mk ι (𝒰 := 𝒰) (if l = k then 1 else 0) := by
      simpa [← hM, hP, Finsupp.single_apply, mul_comm] using congr($hρ (.single l 1) k)
    exact ((mk_toModerate_eq ι).1 congr($this.1)).mono fun N h => by split_ifs at * <;> simpa using h
  let g N (f : Λ × m → MvPolynomial σ ℂ) (k : t × m) := ∑ l, ι ((M l k.1).1 N) • f (l, k.2)
  have eg (N W f x) : (jet W fun μ => g N f (x, μ)) = ∑ l, ι ((M l x).1 N) • term W l f := by
    simp only [term_apply, ← map_smul, ← map_sum]
    exact congrArg _ (funext fun μ => by simp [g])
  have hg : Boxed (.small ι top.1) fun N => g N '' S' N := by
    convert hS'.image (fun N (k : t × m) j => if j.2 = k.2 then ι ((M j.1 k.1).1 N) else 0) fun k j => ?_ using 4
    · simp [g, Fintype.sum_prod_type]
    · split_ifs; exacts [Scale.mem_small ι top.1 (M ..).2, zero_mem _]
  have H := hS.part_one K hι hg ht.orthogonal (w := w) (L := L) ha (show R + C + 1 < R + C + 2 by linarith) (fun δ hδ => ?_) hε
  · filter_upwards [H, hC, eventually_all.2 fun k => eventually_all.2 (inv k), eventually_all.2 fun l => eventually_imp_distrib_left.2 (far l),
      eventually_all.2 fun x => Small.combo top.1 (fun l => (M l x).2) ι one_half_pos,
      eventually_all.2 fun l => Small.combo top.1 (fun x => (P x l).2) ι one_half_pos] with N H hC inv far cM cP
    set X := ⋃ x : t, (fun f => x.1.out.1 N • jet (w * N) fun μ => f (x, μ)) '' (g N '' S' N)
    replace H : Near ι (X ∪ {v | ‖v‖ ≤ exp (-(R + C + 1) * N)}) _ _ _ :=
      H.imp fun _ h => ⟨h.1, fun v hv => hv.elim (h.2 v) fun hv => ⟨0, zero_mem _, by rwa [sub_zero]⟩⟩
    have div {Y : Set (Jet m σ (w * N) ℂ)} {v} {z : ℂ} (le : exp (-C * N) ≤ ‖z‖) (h : z • v ∈ Y) : Combo Y (exp (C * N)) v :=
      inv_smul_smul₀ (norm_pos_iff.1 ((exp_pos _).trans_le le)) v ▸ ((Combo.mem h).smul z⁻¹).mono (by simpa [exp_neg] using inv_anti₀ (exp_pos _) le)
    refine H.lose ?_
    rintro _ ⟨_, ⟨k, rfl⟩, f, hf, rfl⟩
    convert cP k (C := C + 1 / 2) (v := fun x => jet (w * N) fun μ => g N f (x, μ)) fun x _ => ?_ using 1
    · ring_nf
    · simp only [eg, Finset.smul_sum, smul_smul, ← map_mul]
      rw [Finset.sum_comm]; simp only [← Finset.sum_smul, ← map_sum, inv]; simp [term_apply]
    by_cases hx : x.1 ∈ s
    · exact (div (hC ⟨x, hx⟩).1 (.inl ⟨_, ⟨x, rfl⟩, _, ⟨f, hf, rfl⟩, rfl⟩)).mono (by gcongr; linarith)
    rw [eg]
    refine cM x fun l ne => div (Complex.norm_of_nonneg (exp_nonneg _)).ge (.inr ?_)
    grw [Set.mem_ofPred, norm_smul, term_apply, far l (fun h => ne (by rw [zero l h x hx]; rfl)) f hf, Complex.norm_of_nonneg (exp_nonneg _), ← exp_add]
    ring_nf; rfl
  obtain ⟨D, hD⟩ := hS'.modest
  have near (l : Λ) : Below 𝒰 ((∑ x : t, x.1.out * toModerate ι (M l x)).1 - (c l).1) (-(R + (C + 3)) - D) :=
    CN.mk_eq.1 (by rw [← hM, map_sum]; simp only [map_mul CN.mk, CN.mk_out]; exact Finset.sum_congr rfl fun _ _ => mul_comm ..) _
  filter_upwards [h δ hδ, hD, eventually_all.2 near, const_le_exp 𝒰 (card Λ + 1) one_pos] with N h hD near le
  refine (h.perturb (s := ∑ _ : Λ, exp (-(R + (C + 3)) * N)) ?_).mono le_rfl le_rfl ?_ le_rfl
  · rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨_, ⟨f, hf, rfl⟩, ?_⟩
    simp only [eg, Finset.smul_sum, smul_smul, term_apply]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine norm_sum_le_of_le _ fun l _ => ?_
    have a : ‖∑ x : t, x.1.out.1 N * ι ((M l x).1 N) - (c l).1 N‖ ≤ exp ((-(R + (C + 3)) - D) * N) := by
      simpa only [Pi.sub_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] using! near l
    have b : ‖jet (w * N) fun μ => f (l, μ)‖ ≤ exp (D * N) := (pi_norm_le_iff_of_nonneg (exp_nonneg _)).2 fun k => hD f hf _ _
    grw [← Finset.sum_smul, ← sub_smul, norm_smul, a, b, ← exp_add]; ring_nf; rfl
  · grw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← add_one_mul, le, ← exp_add]; ring_nf; rfl

end PCurvatureTheory.Hull
