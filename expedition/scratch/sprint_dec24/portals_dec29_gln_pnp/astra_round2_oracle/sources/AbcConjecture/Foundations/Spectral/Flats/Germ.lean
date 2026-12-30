module

public import AbcConjecture.Foundations.Models.LiouvilleClasses
public import AbcConjecture.Foundations.Spectral.Extension

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations.FlatBasic

variable {P : Type} (G : PFun P) (ι : E2 → P) (c : E2)

noncomputable def centred : PFun E2 := G.comap fun p => ι (c + p)

noncomputable def blow (s : ℝ) : PFun E2 :=
  ((centred G ι c).comap fun p => s • p).scale |s|⁻¹ (inv_nonneg.2 (abs_nonneg s))

theorem blow_val {s : ℝ} (hs : 0 < s) (x : Placed E2) :
    (blow G ι c s).val x = s⁻¹ * (centred G ι c).val (at' x.T fun v => s • x.y v) := by
  rw [blow, PFun.scale_val, abs_of_pos hs]
  rfl

theorem blow_mod {O : ThresholdClass} (h : G.Mod O) (s : ℝ) : (blow G ι c s).Mod O :=
  PFun.Mod.scale (PFun.Mod.comap (PFun.Mod.comap h _) _) _ _

theorem blow_smul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : Placed E2) :
    (blow G ι c s).val (at' x.T fun v => t • x.y v) = t * (blow G ι c (s * t)).val x := by
  rw [blow_val G ι c hs, blow_val G ι c (mul_pos hs ht), ← mul_assoc t, mul_inv_rev,
    mul_inv_cancel_left₀ ht.ne']
  simp only [smul_smul]

variable {ι c} {H : Set E2}

theorem eventually_mem (hc : H ∈ 𝓝 c) (p : E2) : ∀ᶠ s : ℝ in 𝓝[>] 0, c + s • p ∈ H := by
  have h : Continuous fun s : ℝ => c + s • p := by fun_prop
  exact nhdsWithin_le_nhds (h.tendsto' 0 c (by simp) hc)

theorem centred_smul_le (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : Placed E2) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (centred G ι c).val (at' x.T fun v => r • x.y v) ≤ r * (centred G ι c).val x := by
  have h := G.div x.T (fun _ => ι c) (fun v => ι (c + x.y v)) (fun v => ι (c + r • x.y v)) hr fun v => by
    have hm : c + r • x.y v ∈ H := hH.add_smul_mem hc (hx v) hr
    rw [hι _ hc _ hm, hι _ hc _ (hx v), hι _ hm _ (hx v), dist_self_add_right, dist_self_add_right, dist_add_left,
      dist_comm, dist_eq_norm, show x.y v - r • x.y v = (1 - r) • x.y v by module, norm_smul, norm_smul,
      Real.norm_of_nonneg hr.1, Real.norm_of_nonneg (sub_nonneg.2 hr.2)]
    exact ⟨rfl, rfl⟩
  rw [G.onePlace x.T (fun _ => ι c) fun _ _ => rfl, mul_zero, zero_add] at h
  exact h

theorem blow_le (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : Placed E2) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    (blow G ι c r).val x ≤ (centred G ι c).val x := by
  rw [blow_val G ι c hr.1, inv_mul_le_iff₀ hr.1]
  exact centred_smul_le G hH hc hι x hx ⟨hr.1.le, hr.2⟩

theorem exists_tendsto_blow (hH : Convex ℝ H) (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : Placed E2) : ∃ a, Tendsto (fun s => (blow G ι c s).val x) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨s₀, hs₀, hmem⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_all.2 fun v => eventually_mem hc (x.y v))
  refine ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hs₀) (fun s hs t ht hst => ?_)
    ⟨0, by rintro _ ⟨s, -, rfl⟩; exact PFun.nonneg ..⟩⟩
  have hr : s / t ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hs.1 ht.1, (div_le_one ht.1).2 hst⟩
  have h := blow_le G hH (mem_of_mem_nhds hc) hι (at' x.T fun v => t • x.y v) (hmem ht) hr
  rw [blow_smul G ι c hr.1 ht.1, div_mul_cancel₀ _ ht.1.ne'] at h
  show (blow G ι c s).val x ≤ (blow G ι c t).val x
  rwa [blow_val G ι c ht.1, le_inv_mul_iff₀ ht.1]

theorem eventually_blow_d (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) (p q : E2) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (blow G ι c s).d p q = dist p q := by
  filter_upwards [eventually_mem hc p, eventually_mem hc q, self_mem_nhdsWithin] with s hp hq hs
  rw [blow, centred, PFun.scale_d, PFun.comap_d, PFun.comap_d, hι _ hp _ hq, dist_add_left, dist_smul₀,
    Real.norm_eq_abs, inv_mul_cancel_left₀ (abs_pos.2 (ne_of_gt hs)).ne']

theorem homog_of_tendsto (F : Flat) (h : ∀ x, Tendsto (fun s => (blow G ι c s).val x) (𝓝[>] 0) (𝓝 (F.val x))) :
    F.Homog := fun x t ht => by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]
    exact F.onePlace x.T _ fun u v => by simp
  have hmul : Tendsto (fun s : ℝ => s * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_mul_const t).tendsto' 0 0 (zero_mul t)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun s hs => mul_pos hs ht⟩
  refine tendsto_nhds_unique (h _) ((((h x).comp hmul).const_mul t).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (blow_smul G ι c hs ht x).symm

theorem exists_germ (hH : Convex ℝ H) (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.Homog ∧ (∀ O, G.Mod O → F.Mod O) ∧
      ∀ x : Placed E2, (∀ v, c + x.y v ∈ H) → F.val x ≤ (centred G ι c).val x := by
  choose f hf using exists_tendsto_blow G hH hc hι
  obtain ⟨F, rfl, hmod⟩ := PFun.exists_of_tendsto (blow G ι c) f hf
  have heucl : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (PFun.tendsto_d hf p q)
      (tendsto_const_nhds.congr' ((eventually_blow_d G hc hι p q).mono fun _ h => h.symm))
  refine ⟨⟨F, heucl⟩, homog_of_tendsto G _ hf, fun O hO => hmod O (.of_forall (blow_mod G ι c hO)),
    fun x hx => le_of_tendsto (hf x) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  exact blow_le G hH (mem_of_mem_nhds hc) hι x hx hs

end AbcFoundations.FlatBasic
