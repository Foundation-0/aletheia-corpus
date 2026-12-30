import GaussianModel.Foundations.CurveSquare.Jets

noncomputable section
namespace GaussianFoundations.Rules
open Filter Topology MeasureTheory GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} [C.Wide] {B : L.Sub Unit} {ψ : Z → ℝ} {a a' c w w' : ℝ}
  {β : Type*} {l : Filter β} {f : β → Z → ℝ}

theorem tendsto_mass (p : IsProfile ψ) (q : ∀ᶠ n in l, IsProfile (f n)) (t : Tendsto (fun n => Z.dist₁ (f n) ψ) l (𝓝 0)) :
    Tendsto (fun n => mass (f n)) l (𝓝 (mass ψ)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (by simp) (q.mono fun _ q => abs_integral_sub_le q.2 p.2) t)

theorem tendsto_comass {K : Set Z} (k : IsCompact K) (p : IsProfile ψ) (q : ∀ᶠ n in l, IsProfile (f n) ∧ Function.support (f n) ⊆ K)
    (t : Tendsto (fun n => Z.dist₁ (f n) ψ) l (𝓝 0)) : Tendsto (fun n => comass (f n)) l (𝓝 (comass ψ)) := by
  obtain ⟨c, hc⟩ := (k.union p.3).bddAbove_image Z.continuous_exp.continuousOn
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (by simp) (q.mono fun n q => ?_) (by simpa using t.const_mul c))
  rw [dist_eq_norm, comass, comass, ← integral_sub (q.1.integrable_mul Z.continuous_exp) (p.integrable_mul Z.continuous_exp), dist₁, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((q.1.2.sub p.2).abs.const_mul c) (.of_forall fun σ => ?_)
  by_cases z : f n σ = 0 ∧ ψ σ = 0
  · simp [z]
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (Z.exp_pos σ)]; gcongr
  exact hc ⟨σ, (not_and_or.1 z).imp (q.2 ·) (subset_tsupport _ ·), rfl⟩

namespace Square

theorem defect_le_of_tendsto [l.NeBot] (o : IsOpenProfile ψ) (h : ∀ᶠ n in l, IsOpenProfile (f n) ∧ C.defect (f n) a a' ≤ c)
    (t : Tendsto (fun n => Z.dist₁ (f n) ψ) l (𝓝 0)) (t' : Tendsto (fun n => comass (f n)) l (𝓝 (comass ψ))) : C.defect ψ a a' ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, p, k⟩ := C.exists_V_le o (mass ψ + a) (comass ψ + a') hε
  obtain ⟨n, ⟨q, h⟩, d, d'⟩ := (h.and ((t.eventually_le_const p).and (t'.eventually_le_const (lt_add_of_pos_right _ p)))).exists
  have i := o.profile; have j := q.profile
  have : Z.dist₁ (f n) ψ = mass (f n ⊔ ψ) - mass (f n ⊓ ψ) := dist₁_eq j.2 i.2
  have := k (f n) (mass (f n) + a) (comass (f n) + a') q (by linarith [mass_mono (j.inf i) j inf_le_left])
    (by linarith [mass_mono (j.inf i) i inf_le_right, mass_mono j (j.sup i) le_sup_left]) (by linarith)
  unfold defect at *; linarith

theorem fin_of_tendsto [l.NeBot] {K : Set Z} (k : IsCompact K) (o : IsOpenProfile ψ) (h : ∀ᶠ n in l, C.Fin (f n) ∧ C.E (f n) ≤ c ∧ Function.support (f n) ⊆ K)
    (t : Tendsto (fun n => Z.dist₁ (f n) ψ) l (𝓝 0)) : C.Fin ψ ∧ C.E ψ ≤ c :=
  fin_of_defect o fun _ p _ p' => defect_le_of_tendsto o (h.mono fun _ h => ⟨h.1.1, (h.1.defect_le p p').trans h.2.1⟩) t
    (tendsto_comass k o.profile (h.mono fun _ h => ⟨h.1.profile, h.2.2⟩) t)

end Square

namespace Factor
variable (F : Factor C)

theorem ht_Γ_K (h : C.Fin ψ) (k : Bdl B) (l : w ≤ F.width) (o : F.Off B := by member) :
    ht (F.Γ B ⊓ F.K ψ ⊓ F.T w) = ∫ x, ht (F.K ψ ⊓ F.T (x + w)) ∂slopes ⊥ B := by
  have b := F.bundle_kernel_of_finite h; have s := isSubbundlePair_bot k; have p := F.width_pos.ne'
  have neg : ∀ᵐ x ∂slopes ⊥ B, x + w ≤ F.width := ((slopesLe_iff_ae s).1 (slopesLe_bot B)).mono fun _ _ => by linarith
  have int {g : L.Sub Unit → ℝ} (m : Monotone g) : Integrable (fun x => g (F.K ψ ⊓ F.T (x + w))) (slopes ⊥ B) :=
    .of_mem_Icc (g ⊥) (g ⊤) (Monotone.measurable fun _ _ l => m (inf_le_inf_left _ (F.T_mono (by simpa)))).aemeasurable (.of_forall fun _ => ⟨m bot_le, m le_top⟩)
  have i₁ (v : ℝ) := (int rk_strictMono.monotone).const_mul v
  have i₂ v := int (g := fun X => h0 ⊥ X v) fun _ _ l => h0_bot_mono l le_rfl
  refine tendsto_nhds_unique ((tendsto_sub_h0 (by member)).congr fun v => ?_) (tendsto_integral_filter_of_dominated_convergence (fun _ => ht (F.K ψ))
    (.of_forall fun v => ((i₁ v).sub (i₂ v)).1) ((eventually_ge_atTop 0).mono fun v q => .of_forall fun x => ?_) (integrable_const _)
    (.of_forall fun x => tendsto_sub_h0 (A := F.K ψ ⊓ F.T (x + w)) (by member)))
  · have e := F.h0_Γ_K 0 h.1 k (·.bundle_kernel_of_finite h.adj) l v
    rw [van_zero, inf_top_eq, map_zero, sub_zero] at e
    rw [integral_sub' (i₁ v) (i₂ v), integral_const_mul]
    refine congrArg₂ (v * · - ·) (mul_left_cancel₀ p ?_) (mul_left_cancel₀ p ?_) <;> rw [← integral_const_mul]
    · rw [F.rk_Γ_K B h.profile l, h0_eq_integral s]; exact integral_congr_ae (neg.mono fun x l => by simp only [F.rk_K_T h.profile l, add_sub_assoc])
    · rw [e]; exact integral_congr_ae (neg.mono fun x l => (F.h0_K_T h.1 l v).symm)
  · dsimp only [Pi.sub_apply]; rw [Real.norm_of_nonneg (sub_nonneg.2 (h0_bot_le' _ q))]
    linarith [le_h0_bot (X := F.K ψ ⊓ F.T (x + w)) (by member) le_rfl v, ht_inf_neutral b (F.neutral_T (x + w))]

theorem ht_K_T [C.Flat] (h : C.Fin ψ) (m : mass ψ < w) (l : w ≤ F.width) : F.width * ht (F.K ψ ⊓ F.T w) = (w - mass ψ) * comass ψ + C.E ψ := by
  have := tendsto_nhds_unique (Square.Flat.out h (sub_pos.2 m)) (F.tendsto_defect h.1 (sub_pos.2 m).le (by simpa) (F.bundle_kernel_inf_truncation h (by simpa)).1)
  rw [add_sub_cancel] at this; linarith

theorem finite_of_bundle₂ [C.OneWidth] (o : IsOpenProfile ψ) (m : mass ψ < w) (l : w ≤ F.width) (b : Bdl (F.K ψ ⊓ F.T w)) : C.Fin ψ :=
  Square.OneWidth.out o (sub_pos.2 m) fun a' _ => F.defect_le_ht o (sub_pos.2 m).le (by simpa) (by simpa) a'

end Factor

omit [C.Wide] in
theorem rk_inf_K {ι : Type} (s : Finset ι) (F : ι → Factor C) (d : Pairwise fun i j => Disjoint (F i).sites (F j).sites) {φ : ι → Z → ℝ} {w : ι → ℝ}
    (p : ∀ i, IsProfile (φ i)) (l : ∀ i, w i ≤ (F i).width) {N : L.Sub Unit} (c : C.Const N) (h : ∀ i ∈ s, ∃ A, (F i).Off A ∧ (F i).Γ A = N) :
    rk (N ⊓ s.inf fun i => (F i).K (φ i) ⊓ (F i).T (w i)) = rk (N ⊓ s.inf fun i => (F i).T (w i - mass (φ i))) := by
  classical
  have k {X : L.Sub Unit} (c : C.Const X) := (C.eventually_dom (C.const_alg c)).and (C.val_const c)
  obtain ⟨y, n, k⟩ := ((k c).and (s.eventually_all.2 fun i _ => ((F i).val_K.mono fun _ h => h _ (p i)).and (k ((F i).const_T (w i))))).exists
  have m i h := Class.inf _ (k i h).1.1 (k i h).2.1
  rw [← (C.val y).rk_eq (Class.inf _ n.1 (Class.finsetInf _ m)), (C.val y).map_inf n.1 (Class.finsetInf _ m), n.2, (C.val y).map_finsetInf m,
    s.inf_congr rfl fun i h => by rw [(C.val y).map_inf (k i h).1.1 (k i h).2.1, (k i h).1.2, (k i h).2.2]]
  clear m k n c
  induction s using Finset.induction generalizing N with
  | empty => rfl
  | insert i s new ih =>
    have d' j (m : j ∈ s) : (F j).sites ⊆ (F i).sitesᶜ := (d (ne_of_mem_of_not_mem m new)).subset_compl_right
    rw [s.inf_insert, s.inf_insert, ← inf_assoc N ((F i).T _), ← ih fun j m => ?_]
    · obtain ⟨A, o, rfl⟩ := h i (by simp)
      have c : C.Const (s.inf fun i => (F i).van (C.graph y (φ i)) ⊓ (F i).T (w i)) := by member
      have o' : On (F i).sitesᶜ (s.inf fun i => (F i).van (C.graph y (φ i)) ⊓ (F i).T (w i)) := by member
      generalize (s.inf fun i => (F i).van (C.graph y (φ i)) ⊓ (F i).T (w i)) = X at *
      have := (F i).rk_sections (A := A ⊓ X) (by member) (by member) (l i) (C.graph y (φ i))
      rw [C.degree_graph y (p i), ← (F i).rk_Γ_T (A ⊓ X) ((sub_le_self _ (mass_nonneg (p i))).trans (l i)), Factor.Γ_inf, (F i).Γ_eq X] at this
      convert mul_left_cancel₀ (F i).width_pos.ne' this using 2 <;> ac_rfl
    · obtain ⟨A, o, rfl⟩ := h j (by simp [m])
      have : Disjoint (F j).sites (F i).sites := d (ne_of_mem_of_not_mem m new)
      exact ⟨A ⊓ (F i).T (w i - mass (φ i)), by member, by rw [Factor.Γ_inf, (F j).Γ_eq ((F i).T _)]⟩

end GaussianFoundations.Rules
