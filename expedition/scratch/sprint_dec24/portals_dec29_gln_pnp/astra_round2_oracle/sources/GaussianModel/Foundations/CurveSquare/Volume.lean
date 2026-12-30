import GaussianModel.Foundations.CurveSquare.Symmetry
import GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.Rules
open Filter Topology MeasureTheory GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {B X : L.Sub Unit} {φ ψ : Z → ℝ} {a a' b b' c v v' w w' ε : ℝ}

namespace Factor
variable (F : Factor C) {G : Factor C}

theorem h0_swap (d : Disjoint F.sites G.sites) (h : IsOpenProfile ψ) (l : w ≤ F.width) (l' : w' ≤ G.width) (B J)
    (o : F.Off B := by member) (o' : On G.sitesᶜ B := by member) :
    F.width * h0 ⊥ (F.Γ B ⊓ F.van J ⊓ F.K ψ ⊓ F.T w) w' = G.width * h0 ⊥ (B ⊓ (G.K (Z.adj ψ) ⊓ G.T w')) (w - C.degree J) := by
  rw [← F.rk_sections (by member) (by member) l, ← G.rk_Γ_T (F.Γ B ⊓ F.van J ⊓ F.K ψ ⊓ F.T w) l', mul_left_comm]
  simp only [Γ_inf, symm d h, G.Γ_eq (F.Γ B), G.Γ_eq (F.van J), G.Γ_eq (F.T w), F.Γ_eq (G.T w')]
  congr 3; ac_rfl

variable [C.Wide]

theorem h0_K_T (h : IsOpenProfile ψ) (l : w ≤ F.width) (w' : ℝ) : F.width * h0 ⊥ (F.K ψ ⊓ F.T w) w' = C.V ψ w w' := by
  have e : ∃ F : Factor C, w ≤ F.width := ⟨F, l⟩
  obtain ⟨G, l', d⟩ := C.exists_factor (F.countable.union e.choose.countable) w'
  rw [Set.disjoint_union_left] at d
  simpa [Square.V, e] using (F.h0_swap d.1 h l l' ⊤ 0).trans (e.choose.h0_swap d.2 h e.choose_spec l' ⊤ 0).symm

theorem h0_K (h : IsOpenProfile ψ) (w' : ℝ) : F.width * h0 ⊥ (F.K ψ) w' = C.V ψ F.width w' := by simpa using F.h0_K_T h le_rfl w'

theorem _root_.GaussianFoundations.Rules.Square.V_adj (h : IsOpenProfile ψ) (w w' : ℝ) : C.V (Z.adj ψ) w' w = C.V ψ w w' := by
  obtain ⟨F, l, -⟩ := C.exists_factor Set.countable_empty w
  obtain ⟨G, l', d⟩ := C.exists_factor F.countable w'
  simpa [F.h0_K_T h l, G.h0_K_T h.adj l'] using (F.h0_swap d h l l' ⊤ 0).symm

theorem h0_van_K (J) (h : IsOpenProfile ψ) (l : w ≤ F.width) (w' : ℝ) :
    F.width * h0 ⊥ (F.van J ⊓ F.K ψ ⊓ F.T w) w' = C.V ψ (w - C.degree J) w' := by
  obtain ⟨G, l', d⟩ := C.exists_factor F.countable w'
  simpa [G.h0_K_T h.adj l', C.V_adj h] using F.h0_swap d h l l' ⊤ J

theorem rk_D (d : Disjoint F.sites G.sites) (h : IsOpenProfile ψ) (l : w ≤ F.width) (l' : w' ≤ G.width) :
    F.width * G.width * rk (G.Γ (F.K ψ) ⊓ F.T w ⊓ G.T w') = C.V ψ w w' := by
  rw [← F.h0_K_T h l, ← G.rk_Γ_T (F.K ψ ⊓ F.T w) l', Γ_inf, G.Γ_eq (F.T w), mul_assoc]

theorem h0_Γ_K (J) (h : IsOpenProfile ψ) (k : Bdl B) (fin : ∀ G : Factor C, Bdl (G.K (Z.adj ψ))) (l : w ≤ F.width) (w' : ℝ) (o : F.Off B := by member) :
    F.width * h0 ⊥ (F.Γ B ⊓ F.van J ⊓ F.K ψ ⊓ F.T w) w' = ∫ x, C.V ψ (x + (w - C.degree J)) w' ∂slopes ⊥ B := by
  obtain ⟨S, c, s⟩ := exists_on B
  obtain ⟨G, l', d⟩ := C.exists_factor (F.countable.union c) w'
  rw [Set.disjoint_union_left] at d
  have := On.compl s d.2.symm
  rw [F.h0_swap d.1 h l l' B J, (adds_sub_sub (Q := G.K (Z.adj ψ) ⊓ G.T w') k (by member) G.indep').h0_eq, ← integral_const_mul]
  simp only [G.h0_K_T h.adj l', C.V_adj h]

end Factor

variable [C.Wide]

namespace Square

theorem exists_wide (C : Square L Z) [C.Wide] (w : ℝ) : ∃ F : Factor C, w ≤ F.width := (C.exists_factor Set.countable_empty w).imp fun _ h => h.1

theorem V_nonneg (h : IsOpenProfile ψ) (w w' : ℝ) : 0 ≤ C.V ψ w w' := by
  obtain ⟨F, l⟩ := C.exists_wide w
  exact F.h0_K_T h l w' ▸ mul_nonneg F.width_pos.le (by simp)

theorem V_mono (h : IsOpenProfile φ) (h' : IsOpenProfile ψ) (k : φ ≤ ψ) (l : v ≤ w) (l' : v' ≤ w') : C.V ψ v v' ≤ C.V φ w w' := by
  obtain ⟨F, m⟩ := C.exists_wide w
  rw [← F.h0_K_T h m, ← F.h0_K_T h' (l.trans m)]
  exact mul_le_mul_of_nonneg_left (h0_bot_mono (inf_le_inf (F.K_anti h.profile h'.profile k) (F.T_mono l)) l') F.width_pos.le

theorem V_le_add (h : IsOpenProfile ψ) (w : ℝ) (l : v' ≤ w') : C.V ψ w w' ≤ C.V ψ w v' + max (w - mass ψ) 0 * (w' - v') := by
  obtain ⟨F, m⟩ := C.exists_wide w
  rw [← F.h0_K_T h m, ← F.h0_K_T h m, ← F.rk_K_T h.profile m]; nlinarith [F.width_pos, h0_le_add' (F.K ψ ⊓ F.T w) l]

theorem V_of_le_mass (h : IsOpenProfile ψ) (l : w ≤ mass ψ) (w' : ℝ) : C.V ψ w w' = 0 := by
  obtain ⟨F, m⟩ := C.exists_wide w
  simp [← F.h0_K_T h m, F.K_inf_T_eq_bot h.profile m l]

theorem V_of_le_comass (h : IsOpenProfile ψ) (w : ℝ) (l : w' ≤ comass ψ) : C.V ψ w w' = 0 := by rw [← V_adj h, V_of_le_mass h.adj (by simpa)]

theorem V_le (h : IsOpenProfile ψ) (w w' : ℝ) : C.V ψ w w' ≤ max (w - mass ψ) 0 * max (w' - comass ψ) 0 := by
  obtain l | l := le_total w' (comass ψ)
  · rw [V_of_le_comass h w l]; positivity
  · simpa [V_of_le_comass h w le_rfl, l] using C.V_le_add h w l

theorem defect_nonneg (h : IsOpenProfile ψ) (p : 0 ≤ a) (p' : 0 ≤ a') : 0 ≤ C.defect ψ a a' := sub_nonneg.2 ((V_le h ..).trans (by simp [p, p']))
theorem defect_adj (h : IsOpenProfile ψ) (a a' : ℝ) : C.defect (Z.adj ψ) a' a = C.defect ψ a a' := by simp [defect, V_adj h, mul_comm]

theorem defect_mono (h : IsOpenProfile ψ) (p : 0 ≤ a) (p' : 0 ≤ a') (l : a ≤ b) (l' : a' ≤ b') : C.defect ψ a a' ≤ C.defect ψ b b' := by
  have k {ψ a a' b'} (h : IsOpenProfile ψ) (p : 0 ≤ a) (l : a' ≤ b') : C.defect ψ a a' ≤ C.defect ψ a b' := by
    have := C.V_le_add h (mass ψ + a) (add_le_add_right l (comass ψ))
    rw [add_sub_cancel_left, max_eq_left p] at this; unfold defect; linarith
  exact (k h p l').trans (by simpa only [defect_adj h] using k h.adj (p'.trans l') l)

omit [C.Wide] in
theorem Fin.profile (h : C.Fin ψ) : IsProfile ψ := h.1.profile

omit [C.Wide] in
theorem Fin.defect_le (h : C.Fin ψ) (p : 0 ≤ a) (p' : 0 ≤ a') : C.defect ψ a a' ≤ C.E ψ :=
  le_csSup (h.2.imp fun _ => Set.forall_mem_image2.2) (Set.mem_image2_of_mem p p')

omit [C.Wide] in
theorem E_le (k : ∀ a ≥ 0, ∀ a' ≥ 0, C.defect ψ a a' ≤ c) : C.E ψ ≤ c := csSup_le (by simp) (Set.forall_mem_image2.2 k)

omit [C.Wide] in
theorem fin_of_defect (h : IsOpenProfile ψ) (k : ∀ a ≥ 0, ∀ a' ≥ 0, C.defect ψ a a' ≤ c) : C.Fin ψ ∧ C.E ψ ≤ c := ⟨⟨h, c, k⟩, E_le k⟩

theorem Fin.nonneg (h : C.Fin ψ) : 0 ≤ C.E ψ := (defect_nonneg h.1 le_rfl le_rfl).trans (h.defect_le le_rfl le_rfl)

theorem Fin.le_V (h : C.Fin ψ) (l : mass ψ ≤ w) (l' : comass ψ ≤ w') : (w - mass ψ) * (w' - comass ψ) - C.E ψ ≤ C.V ψ w w' :=
  sub_le_comm.1 (by simpa only [defect, add_sub_cancel] using h.defect_le (sub_nonneg.2 l) (sub_nonneg.2 l'))

theorem E_adj (h : IsOpenProfile ψ) : C.E (Z.adj ψ) = C.E ψ := by rw [E, Set.image2_swap]; simp only [defect_adj h]; rfl
theorem Fin.adj (h : C.Fin ψ) : C.Fin (Z.adj ψ) := ⟨h.1.adj, _, fun _ p _ p' => (defect_adj h.1 ..).trans_le (h.defect_le p' p)⟩

theorem exists_V_le (h : IsOpenProfile ψ) (w w' : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ φ v v', IsOpenProfile φ → mass (φ ⊔ ψ) - mass φ ≤ δ → v ≤ w + δ → v' ≤ w' + δ → C.V φ v v' ≤ C.V ψ w w' + ε := by
  obtain ⟨F, l⟩ := C.exists_wide (w + 1)
  have k := F.width_pos
  obtain ⟨b, hb⟩ := exists_hp_le (F.K ψ ⊓ F.T w) w' (div_pos (half_pos hε) k)
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt (half_pos hε) (2 * |b| + F.width)
  refine ⟨min δ 1, by positivity, fun φ v v' o m hv hv' => ?_⟩
  have m₁ := min_le_left δ 1; have m₂ := min_le_right δ 1; have m₀ : 0 < min δ 1 := by positivity
  generalize min δ 1 = d at *
  refine (V_mono o o le_rfl hv hv').trans ?_
  rw [← F.h0_K_T o (by linarith), ← F.h0_K_T h (by linarith)]
  have t : F.width * exc (F.T (w + d)) (F.T w) ≤ d := by
    rw [excess_of_ge₂ (F.T_mono (by linarith)), mul_sub, F.rk_T (by linarith), F.rk_T (by linarith)]; grind
  set A := F.K φ ⊓ F.T (w + d)
  have e : F.width * exc A (F.K ψ ⊓ F.T w) ≤ 2 * δ := by nlinarith [excess_inf_inf (F.K φ) (F.T (w + d)) (F.K ψ) (F.T w), F.width_mul_excess_kernel_le o.profile h.profile]
  have : h0 ⊥ A (w' + d) ≤ h0 ⊥ (F.K ψ ⊓ F.T w) w' + ε / 2 / F.width + |b| * exc A (F.K ψ ⊓ F.T w) + δ := by
    linarith [h0_le_add' A (le_add_of_nonneg_right m₀.le : w' ≤ w' + d), h0_le_hp b A w', hp_le_hp_add_mul_exc b A (F.K ψ ⊓ F.T w) w',
      mul_le_mul_of_nonneg_left (rk_le_one A) m₀.le]
  linarith [mul_le_mul_of_nonneg_left this k.le, mul_div_cancel₀ (ε / 2) k.ne', mul_le_mul_of_nonneg_left e (abs_nonneg b)]

theorem exists_elementary_V (h : IsOpenProfile ψ) (w w' : ℝ) (hε : 0 < ε) : ∃ χ, C.Elementary χ ∧ Within χ ψ ∧ C.V χ w w' ≤ C.V ψ w w' + ε := by
  obtain ⟨δ, p, k⟩ := C.exists_V_le h w w' hε
  obtain ⟨φ, i, m, -⟩ := h.exists_within p
  obtain ⟨χ, e, i₁, i₂⟩ := C.exists_elementary i h
  refine ⟨χ, e, i₂, k _ _ _ e.isOpen ?_ (by linarith) (by linarith)⟩
  rw [sup_eq_right.2 (i₂.le h)]; linarith [mass_mono i.1 i₂.1 (i₁.le i₂.isOpen)]

end Square

namespace Factor
variable (F : Factor C)

theorem h0_K_comass (h : IsOpenProfile ψ) : h0 ⊥ (F.K ψ) (comass ψ) = 0 := by
  simpa [C.V_of_le_comass h _ le_rfl, F.width_pos.ne'] using F.h0_K h (comass ψ)

theorem comass_mul_le (h : IsOpenProfile ψ) (k : Bdl X) (l : X ≤ F.K ψ) : comass ψ * rk X ≤ ht X := by
  linarith [le_h0_bot k l (comass ψ), F.h0_K_comass h]

theorem ht_van_K (J) (h : IsOpenProfile ψ) (l : w ≤ F.width) (k : Bdl (F.K ψ ⊓ F.T (w - C.degree J))) :
    Bdl (F.van J ⊓ F.K ψ ⊓ F.T w) ∧ ht (F.van J ⊓ F.K ψ ⊓ F.T w) = ht (F.K ψ ⊓ F.T (w - C.degree J)) := by
  have l' := (sub_le_self w (C.degree_nonneg J)).trans l
  refine one_mul (ht (F.K ψ ⊓ _)) ▸ ht_of_h0 k (mul_left_cancel₀ F.width_pos.ne' ?_) fun v => mul_left_cancel₀ F.width_pos.ne' ?_
  · rw [one_mul, F.rk_van_K J h.profile l, F.rk_K_T h.profile l']
  · rw [one_mul, F.h0_van_K J h l, F.h0_K_T h l']

section
variable (h : IsOpenProfile ψ) (p : 0 ≤ a) (l : mass ψ + a ≤ F.width)
include h p l

omit [C.Wide] in
theorem rk_excess : F.width * rk (F.K ψ ⊓ F.T (mass ψ + a)) = a := by simp [F.rk_K_T h.profile l, p]

theorem defect_eq (a' : ℝ) : C.defect ψ a a' =
    F.width * ht (F.K ψ ⊓ F.T (mass ψ + a)) - a * comass ψ - F.width * h1 ⊥ (F.K ψ ⊓ F.T (mass ψ + a)) (comass ψ + a') := by
  have := h0_sub_h1 ⊥ (F.K ψ ⊓ F.T (mass ψ + a)) (comass ψ + a')
  rw [ht_bot, rk_bot] at this; rw [Square.defect, ← F.h0_K_T h l]
  linear_combination -F.width * this - (comass ψ + a') * F.rk_excess h p l

theorem tendsto_defect (k : Bdl (F.K ψ ⊓ F.T (mass ψ + a))) :
    Tendsto (C.defect ψ a) atTop (𝓝 (F.width * ht (F.K ψ ⊓ F.T (mass ψ + a)) - a * comass ψ)) := by
  rw [funext (F.defect_eq h p l)]
  convert (((tendsto_h1 (isSubbundlePair_bot k)).comp (tendsto_atTop_add_const_left _ (comass ψ) tendsto_id)).const_mul F.width).const_sub _ using 2
  exacts [rfl, by simp]

theorem defect_le_ht (k : Bdl (F.K ψ ⊓ F.T (mass ψ + a))) (a' : ℝ) : C.defect ψ a a' ≤ F.width * ht (F.K ψ ⊓ F.T (mass ψ + a)) - a * comass ψ :=
  (F.defect_eq h p l a').trans_le (sub_le_self _ (mul_nonneg F.width_pos.le (h1_nonneg (isSubbundlePair_bot k) _)))

theorem subbundle_of_defect_le (k : ∀ a' ≥ 0, C.defect ψ a a' ≤ c) :
    Bdl (F.K ψ ⊓ F.T (mass ψ + a)) ∧ F.width * ht (F.K ψ ⊓ F.T (mass ψ + a)) ≤ a * comass ψ + c := by
  rw [← le_div_iff₀' F.width_pos]
  refine subbundle_of_h0_bound ((eventually_ge_atTop (comass ψ)).mono fun w m => le_of_mul_le_mul_left ?_ F.width_pos)
  have := k _ (sub_nonneg.2 m)
  rw [Square.defect, add_sub_cancel] at this
  rw [F.h0_K_T h l, mul_sub, mul_div_cancel₀ _ F.width_pos.ne', mul_left_comm, F.rk_excess h p l]; linarith

end

theorem bundle_kernel_inf_truncation (h : C.Fin ψ) (l : w ≤ F.width) : Bdl (F.K ψ ⊓ F.T w) ∧ F.width * ht (F.K ψ ⊓ F.T w) ≤ max (w - mass ψ) 0 * comass ψ + C.E ψ := by
  obtain m | m := le_total w (mass ψ)
  · simp [F.K_inf_T_eq_bot h.profile l m, m, h.nonneg]
  · simpa [m] using F.subbundle_of_defect_le h.1 (sub_nonneg.2 m) (by simpa) fun _ => h.defect_le (sub_nonneg.2 m)

theorem bundle_kernel_of_finite (h : C.Fin ψ) : Bdl (F.K ψ) := by simpa using (F.bundle_kernel_inf_truncation h le_rfl).1

theorem defect_le_ht_K (h : IsOpenProfile ψ) (k : Bdl (F.K ψ)) (p : 0 ≤ a) (p' : 0 ≤ a') (l : mass ψ + a ≤ F.width) :
    C.defect ψ a a' ≤ F.width * ht (F.K ψ) - (F.width - mass ψ) * comass ψ :=
  (C.defect_mono h p p' (le_sub_iff_add_le'.2 l) le_rfl).trans
    (by simpa using F.defect_le_ht (a := F.width - mass ψ) h (by linarith) (by simp) (by simpa) a')

end Factor

namespace Square

theorem Fin.lattice (h : C.Fin φ) (h' : C.Fin ψ) : C.Fin (φ ⊔ ψ) ∧ C.Fin (φ ⊓ ψ) ∧
    (C.E (φ ⊔ ψ) - mass (φ ⊔ ψ) * comass (φ ⊔ ψ)) + (C.E (φ ⊓ ψ) - mass (φ ⊓ ψ) * comass (φ ⊓ ψ)) ≤
      (C.E φ - mass φ * comass φ) + (C.E ψ - mass ψ * comass ψ) := by
  obtain ⟨c, e⟩ : ∃ c, c = (C.E φ - mass φ * comass φ) + (C.E ψ - mass ψ * comass ψ) + mass (φ ⊔ ψ) * comass (φ ⊔ ψ) + mass (φ ⊓ ψ) * comass (φ ⊓ ψ) := ⟨_, rfl⟩
  have p := h.profile; have q := h'.profile
  have k {a a' b b'} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hb' : 0 ≤ b') : C.defect (φ ⊔ ψ) a a' + C.defect (φ ⊓ ψ) b b' ≤ c := by
    obtain ⟨F, l⟩ := C.exists_wide (mass (φ ⊔ ψ) + a + b)
    have := mass_mono p (p.sup q) le_sup_left; have := mass_mono q (p.sup q) le_sup_right; have := mass_sup_add_inf p q
    have b₁ := F.bundle_kernel_inf_truncation h le_rfl; have b₂ := F.bundle_kernel_inf_truncation h' le_rfl
    rw [F.T_width, inf_top_eq, max_eq_left (by linarith)] at b₁ b₂
    have s := F.K_sup p q; have i := F.K_inf p q (by linarith)
    linarith [s ▸ F.defect_le_ht_K (h.1.sup h'.1) (s ▸ Bdl.inf b₁.1 b₂.1) ha ha' (by linarith), b₁.2, b₂.2,
      mul_le_mul_of_nonneg_left (ht_sup_add_inf b₁.1 b₂.1) F.width_pos.le,
      i ▸ F.defect_le_ht_K (h.1.inf h'.1) (i ▸ Bdl.sup b₁.1 b₂.1) hb hb' (by linarith), congrArg (F.width * ·) (comass_sup_add_inf p q)]
  have s {b b'} hb hb' := C.fin_of_defect (h.1.sup h'.1) fun _ ha _ ha' => le_sub_iff_add_le.2 (k (b := b) (b' := b') ha ha' hb hb')
  have i := C.fin_of_defect (h.1.inf h'.1) fun _ hb _ hb' => le_sub_comm.1 (s hb hb').2
  exact ⟨(s le_rfl le_rfl).1, i.1, by linarith [i.2]⟩

theorem fin_bump {h : ℝ} (k : C.Bump ψ) (o : IsOpenProfile ψ) (s : Z.adj ψ = ψ) (p : 0 < h) (u : Z) :
    C.Fin (h • Z.shift u ψ) ∧ C.E (h • Z.shift u ψ) ≤ h ^ 2 * Z.exp u * (C.genus + mass ψ ^ 2) := by
  refine fin_of_defect ((o.shift u).smul p.le) fun a ha a' ha' => ?_
  obtain ⟨F, l⟩ := C.exists_wide (mass (h • Z.shift u ψ) + a)
  have b := F.ht_bump k p F.width_pos.le le_rfl u
  rw [F.T_width, inf_top_eq] at b
  refine (F.defect_le_ht_K ((o.shift u).smul p.le) b.1 ha ha' l).trans ?_
  rw [comass_smul, comass_shift, ← mass_adj, s, mass_smul, mass_shift]; linarith [b.2]

theorem Elementary.fin (e : C.Elementary ψ) : C.Fin ψ := by
  induction e with
  | zero =>
    refine ⟨.zero, 0, fun a p a' p' => ?_⟩
    obtain ⟨F, l⟩ := C.exists_wide a
    simpa using F.defect_le_ht_K .zero (by simp) p p' (by simpa)
  | bump u k p c s h => exact (fin_bump k (.of_continuous p c) s h u).1
  | sup _ _ h h' => exact (h.lattice h').1

theorem Fin.zero : C.Fin 0 := Elementary.zero.fin

end Square
end GaussianFoundations.Rules
