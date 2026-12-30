module

public import AbcConjecture.Foundations.Models.LiouvilleClasses
public import AbcConjecture.Foundations.Spectral.Extension
public import AbcConjecture.Foundations.Spectral.CrossingIdentity
public import AbcConjecture.Foundations.Spectral.ChainRule
import AbcConjecture.Foundations.Spectral.Flats.Germ

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem PFun.flat_germ {P : Type} (G : PFun P) (ι : E2 → P) (H : Set E2) (hH : Convex ℝ H) (c : E2) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.Homog ∧ (∀ O, G.Mod O → F.Mod O) ∧
      ∀ x : Placed E2, (∀ v, c + x.y v ∈ H) → F.val x ≤ G.val { x with y := fun v => ι (c + x.y v) } :=
  FlatBasic.exists_germ G hH hc hι

private theorem le_of_convexOn_of_le {f : E2 → ℝ} (hf : ConvexOn ℝ Set.univ f) {B : ℝ} (hB : ∀ p, f p ≤ B)
    (a b : E2) : f a ≤ f b := by
  have hlim : Tendsto (fun r : ℝ => (1 - r) * f b + r * B) (𝓝[>] 0) (𝓝 (f b)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  have h := hf.2 (Set.mem_univ b) (Set.mem_univ (b + r⁻¹ • (a - b))) (sub_nonneg.2 hr.2) hr.1.le (sub_add_cancel ..)
  rw [smul_add, smul_inv_smul₀ hr.1.ne', show (1 - r) • b + (r • b + (a - b)) = a by module] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hB _) hr.1.le))

namespace Flat
variable (F : Flat)

@[ext] theorem ext {F G : Flat} (h : F.val = G.val) : F = G := by
  cases F; cases G; congr; exact PFun.ext h

theorem convexOn (T : (∀ v, X v) → ℚ) : ConvexOn ℝ Set.univ fun y : V → E2 => F.val (at' T y) := by
  refine ⟨convex_univ, fun y _ y' _ a r ha hr har => ?_⟩
  obtain rfl : a = 1 - r := eq_sub_of_add_eq har
  refine F.div T y y' _ ⟨hr, sub_nonneg.1 ha⟩ fun v => ?_
  rw [F.eucl, F.eucl, F.eucl, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show y v - ((1 - r) • y v + r • y' v) = r • (y v - y' v) by module,
    show (1 - r) • y v + r • y' v - y' v = (1 - r) • (y v - y' v) by module, norm_smul, norm_smul,
    Real.norm_of_nonneg hr, Real.norm_of_nonneg ha]
  exact ⟨rfl, rfl⟩

theorem translate (x : Placed E2) (c : E2) : F.val { x with y := fun v => x.y v + c } = F.val x := by
  have hconv : ConvexOn ℝ Set.univ fun c : E2 => F.val (at' x.T fun v => x.y v + c) :=
    ⟨convex_univ, fun p _ q _ a r ha hr har => by
      have h := (F.convexOn x.T).2 (Set.mem_univ fun v => x.y v + p) (Set.mem_univ fun v => x.y v + q) ha hr har
      have hy : (a • fun v => x.y v + p) + (r • fun v => x.y v + q) = fun v => x.y v + (a • p + r • q) := by
        obtain rfl : a = 1 - r := eq_sub_of_add_eq har
        funext v
        simp only [Pi.add_apply, Pi.smul_apply]
        module
      rwa [hy] at h⟩
  have hbdd : ∀ c : E2, F.val (at' x.T fun v => x.y v + c) ≤ (∑ v, ‖x.y v‖) * x.nats := fun c =>
    F.le_nats (x := at' x.T fun v => x.y v + c) x.natsLe_nats c (sum_nonneg fun _ _ => norm_nonneg _) fun v => by
      rw [F.eucl, dist_comm, dist_add_self_left]
      exact single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)
  simpa using le_antisymm (le_of_convexOn_of_le hconv hbdd c 0) (le_of_convexOn_of_le hconv hbdd 0 c)

theorem continuous_val (x : Placed E2) : Continuous fun G : Flat => G.val x :=
  (continuous_apply x).comp continuous_induced_dom

theorem compactSpace : CompactSpace Flat := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨F, hF, -⟩ := PFun.exists_ultralimit₂ 𝒰 (fun G : Flat => G.toPFun) fun p q =>
    ⟨dist p q, .of_forall fun G => (G.eucl p q).le⟩
  have heucl : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (PFun.tendsto_d hF p q) (tendsto_const_nhds.congr fun G => (G.eucl p q).symm)
  refine ⟨⟨F, heucl⟩, Set.mem_univ _, ?_⟩
  rw [nhds_induced, ← tendsto_iff_comap, tendsto_pi_nhds]
  exact hF

instance : CompactSpace Flat := compactSpace

theorem exists_similar (f : E2 → E2) {c : ℝ} (hc : 0 < c) (hf : ∀ p q, dist (f p) (f q) = c * dist p q) :
    ∃ G : Flat, (∀ x : Placed E2, c * G.val x = (F.comap f).val x) ∧ ∀ O, F.Mod O → G.Mod O :=
  ⟨⟨(F.comap f).scale c⁻¹ (inv_nonneg.2 hc.le), fun p q => by
      rw [PFun.scale_d, PFun.comap_d, F.eucl, hf, inv_mul_cancel_left₀ hc.ne']⟩,
    fun _ => mul_inv_cancel_left₀ hc.ne' _, fun _ hO => PFun.Mod.scale (PFun.Mod.comap hO f) _ (inv_nonneg.2 hc.le)⟩

theorem germ : ∃ G : Flat, G.Homog ∧ G.Below F.toPFun ∧ ∀ O, F.Mod O → G.Mod O := by
  obtain ⟨G, h1, h2, h3⟩ := F.toPFun.flat_germ id Set.univ convex_univ 0 univ_mem fun p _ q _ => F.eucl p q
  exact ⟨G, h1, fun x => by simpa using h3 x fun _ => trivial, h2⟩

end Flat

theorem isClosed_mod (O : ThresholdClass) : IsClosed {F : Flat | F.Mod O} := by
  refine isClosed_of_closure_subset fun F hF V X Y _ _ _ _ S T y hS hT hS0 hT0 H => ?_
  have hsub : {G : Flat | G.Mod O} ⊆ {G | G.val (at' S y) ≤ G.val (at' T y)} := fun G hG => hG S T y hS hT hS0 hT0 H
  exact closure_minimal hsub (isClosed_le (Flat.continuous_val _) (Flat.continuous_val _)) hF

theorem isClosed_homog : IsClosed {F : Flat | F.Homog} := by
  refine isClosed_of_closure_subset fun F hF x t ht => ?_
  have hsub : {G : Flat | G.Homog} ⊆ {G | G.val { x with y := fun v => t • x.y v } = t * G.val x} :=
    fun G hG => hG x t ht
  exact closure_minimal hsub (isClosed_eq (Flat.continuous_val _) ((Flat.continuous_val x).const_mul t)) hF

private theorem isClosed_below (F : Flat) : IsClosed {G : Flat | G.Below F.toPFun} := by
  simp only [PFun.Below, Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_le (Flat.continuous_val x) continuous_const

theorem exists_minimal_flat {K : Set Flat} (hK : IsClosed K) (h : K.Nonempty) :
    ∃ F ∈ K, ∀ G ∈ K, G.Below F.toPFun → G = F := by
  let _ : Preorder Flat := Preorder.lift fun F => OrderDual.toDual F.val
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨F, -, hF⟩ := zorn_le_nonempty₀ K (fun c hc hchain G₀ hG₀ => by
    have : Nonempty c := ⟨⟨G₀, hG₀⟩⟩
    have hcl : ∀ G : c, IsClosed (K ∩ {G' : Flat | G'.Below G.1.toPFun}) := fun G => hK.inter (isClosed_below _)
    obtain ⟨B, hB⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun G : c => K ∩ {G' : Flat | G'.Below G.1.toPFun})
      (fun G G' : c => by
        obtain ⟨G'', hG'', h₁, h₂⟩ := hchain.directedOn G G.2 G' G'.2
        exact ⟨⟨G'', hG''⟩, fun _ h => ⟨h.1, fun x => (h.2 x).trans (h₁ x)⟩,
          fun _ h => ⟨h.1, fun x => (h.2 x).trans (h₂ x)⟩⟩)
      (fun G => ⟨G.1, hc G.2, fun _ => le_rfl⟩) (fun G => (hcl G).isCompact) hcl
    rw [Set.mem_iInter] at hB
    exact ⟨B, (hB ⟨G₀, hG₀⟩).1, fun G hG => (hB ⟨G, hG⟩).2⟩) F₀ hF₀
  exact ⟨F, hF.1, fun G hG hGF => Flat.ext (funext fun x => le_antisymm (hGF x) (hF.2 hG hGF x))⟩

private theorem below_of_ball {F G : Flat} (hF : F.Homog) (hG : G.Homog)
    (h : ∀ l : Placed E2, (∀ v, ‖l.y v‖ ≤ 1) → G.val l ≤ F.val l) : G.Below F.toPFun := fun x => by
  have hR : 0 < 1 + ∑ v, ‖x.y v‖ := by positivity
  have := h { x with y := fun v => (1 + ∑ v, ‖x.y v‖)⁻¹ • x.y v } fun v => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_le_one₀ hR]
    exact (single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)).trans
      (le_add_of_nonneg_left zero_le_one)
  rw [hF x _ (inv_nonneg.2 hR.le), hG x _ (inv_nonneg.2 hR.le)] at this
  exact le_of_mul_le_mul_left this (inv_pos.2 hR)

theorem LiouvilleClass.isolate (C : LiouvilleClass) (x : Placed E2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : List (Placed E2)) (δ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < δ ∧
      ∀ G ∈ C.K, (∀ l ∈ L, G.val l ≤ C.F.val l + δ) → C.F.val x - ε ≤ G.val x := by
  let I := {i : List (Placed E2) × ℝ // (∀ l ∈ i.1, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < i.2}
  let t : I → Set Flat := fun i => {G | ∀ l ∈ i.1.1, G.val l ≤ C.F.val l + i.1.2}
  have : Nonempty I := ⟨⟨([], 1), by simp, one_pos⟩⟩
  have hcl : ∀ i, IsClosed (t i) := fun i => by
    simp only [t, Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le (Flat.continuous_val l) continuous_const
  have hdir : Directed (· ⊇ ·) t := fun i j =>
    ⟨⟨(i.1.1 ++ j.1.1, min i.1.2 j.1.2), List.forall_mem_append.2 ⟨i.2.1, j.2.1⟩, lt_min i.2.2 j.2.2⟩,
      fun _ hG l hl => (hG l (List.mem_append_left _ hl)).trans (add_le_add le_rfl (min_le_left ..)),
      fun _ hG l hl => (hG l (List.mem_append_right _ hl)).trans (add_le_add le_rfl (min_le_right ..))⟩
  have hbad : IsClosed (C.K ∩ {G | G.val x ≤ C.F.val x - ε}) :=
    C.closed.inter (isClosed_le (Flat.continuous_val x) continuous_const)
  obtain ⟨i, hi⟩ := hbad.isCompact.elim_directed_family_closed t hcl (Set.disjoint_left.2 fun G hG hGt => by
    obtain rfl := C.minimal G hG.1 (below_of_ball (C.homog _ C.mem) (C.homog G hG.1) fun l hl =>
      le_of_forall_pos_le_add fun δ hδ =>
        Set.mem_iInter.1 hGt ⟨([l], δ), List.forall_mem_singleton.2 hl, hδ⟩ l (List.mem_singleton_self l))
    exact (sub_lt_self _ hε).not_ge hG.2) hdir
  exact ⟨i.1.1, i.1.2, i.2.1, i.2.2, fun G hG h => le_of_not_ge fun hx => Set.disjoint_left.1 hi ⟨hG, hx⟩ h⟩

end AbcFoundations
