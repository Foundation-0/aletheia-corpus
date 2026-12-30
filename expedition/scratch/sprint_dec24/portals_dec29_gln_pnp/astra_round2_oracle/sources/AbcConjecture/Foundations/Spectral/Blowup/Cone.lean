module

public import AbcConjecture.Foundations.Spectral.Blowup.Geodesic

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

namespace Blowup
variable {P : Type} (G : GeoPFun P) (z : P)

abbrev Germ : Type := {p : ℕ → P // ∃ b, ∀ n : ℕ, n * G.d z (p n) ≤ b}

noncomputable def clamp (r : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one r

theorem clamp_mem (r : ℝ) : clamp r ∈ Set.Icc (0 : ℝ) 1 := (Set.projIcc (0 : ℝ) 1 zero_le_one r).2

theorem clamp_of_mem {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : clamp r = r := by
  rw [clamp, Set.projIcc_of_mem _ hr]

theorem clamp_le_abs (r : ℝ) : clamp r ≤ |r| := by
  rw [clamp, Set.coe_projIcc]
  exact max_le (abs_nonneg r) ((min_le_right ..).trans (le_abs_self r))

theorem germGeo_bounded (p q : Germ G z) (r : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.geo (p.1 n) (q.1 n) (clamp r)) ≤ b := by
  obtain ⟨b, hb⟩ := p.2
  obtain ⟨b', hb'⟩ := q.2
  have hr := clamp_mem r
  refine ⟨(1 - clamp r) * b + clamp r * b', fun n => ?_⟩
  have h := d_div_le _ hr (d_left_geo G (p.1 n) (q.1 n) hr) (d_geo_right G _ _ hr) z
  rw [G.d_comm _ z, G.d_comm _ z, G.d_comm _ z] at h
  have h1 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  have h2 := mul_le_mul_of_nonneg_left (hb n) (sub_nonneg.2 hr.2)
  have h3 := mul_le_mul_of_nonneg_left (hb' n) hr.1
  linarith

noncomputable def germGeo (p q : Germ G z) (r : ℝ) : Germ G z :=
  ⟨fun n => G.geo (p.1 n) (q.1 n) (clamp r), germGeo_bounded G z p q r⟩

theorem ray_bounded (p : P) (t : ℝ) : ∃ b, ∀ n : ℕ, n * G.d z (G.geo z p (clamp (t / n))) ≤ b := by
  refine ⟨|t| * G.d z p, fun n => ?_⟩
  rw [d_left_geo G z p (clamp_mem _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (G.d_nonneg ..)
  refine (mul_le_mul_of_nonneg_left (clamp_le_abs _) (Nat.cast_nonneg n)).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [abs_div, Nat.abs_cast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')]

noncomputable def ray (p : P) (t : ℝ) : Germ G z := ⟨fun n => G.geo z p (clamp (t / n)), ray_bounded G z p t⟩

def stage (n : ℕ) : PFun (Germ G z) := (G.comap fun p : Germ G z => p.1 n).scale n (Nat.cast_nonneg n)

theorem stage_d (n : ℕ) (p q : Germ G z) : (stage G z n).d p q = n * G.d (p.1 n) (q.1 n) := by
  rw [stage, PFun.scale_d, PFun.comap_d]

theorem eventually_frac {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in hyperfilter ℕ, (n : ℝ) ≠ 0 ∧ t / n ∈ Set.Icc (0 : ℝ) 1 := by
  refine Nat.hyperfilter_le_atTop ?_
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ).eventually_gt_atTop t] with n hn
  have h0 : (0 : ℝ) < n := ht.trans_lt hn
  exact ⟨h0.ne', div_nonneg ht h0.le, (div_le_one h0).2 hn.le⟩

def IsCone {Q : Type} (G₁ : PFun Q) (ray : P → ℝ → Q) : Prop :=
  ∀ p p' s t, 0 ≤ s → 0 ≤ t → Tendsto (fun n : ℕ => n * G.d (G.geo z p (s / n)) (G.geo z p' (t / n)))
    (hyperfilter ℕ) (𝓝 (G₁.d (ray p s) (ray p' t)))

theorem blowup : ∃ (Q : Type) (G₁ : GeoPFun Q) (ray : P → ℝ → Q), (∀ O, G.Mod O → G₁.Mod O) ∧
    (∀ x : Placed P, G₁.val { x with y := fun v => ray (x.y v) 1 } ≤ G.val x) ∧ IsCone G z G₁.toPFun ray := by
  obtain ⟨F, hF, hmod⟩ := PFun.exists_ultralimit₂ (hyperfilter ℕ) (stage G z) fun p q => by
    obtain ⟨b, hb⟩ := p.2
    obtain ⟨b', hb'⟩ := q.2
    refine ⟨b + b', Eventually.of_forall fun n => ?_⟩
    have t := mul_le_mul_of_nonneg_left (G.d_triangle (p.1 n) z (q.1 n)) (Nat.cast_nonneg (α := ℝ) n)
    rw [G.d_comm (p.1 n) z] at t
    rw [stage_d]
    linarith [hb n, hb' n]
  have hd := PFun.tendsto_d hF
  have hgeo : ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1, F.d p (germGeo G z p q r) = r * F.d p q ∧
      F.d (germGeo G z p q r) q = (1 - r) * F.d p q := fun p q r hr => by
    refine ⟨tendsto_nhds_unique (hd _ _) (((hd p q).const_mul r).congr fun n => ?_),
      tendsto_nhds_unique (hd _ _) (((hd p q).const_mul (1 - r)).congr fun n => ?_)⟩
    · simp only [stage_d, germGeo, clamp_of_mem hr, d_left_geo G _ _ hr]; ring
    · simp only [stage_d, germGeo, clamp_of_mem hr, d_geo_right G _ _ hr]; ring
  refine ⟨Germ G z, ⟨F, germGeo G z, hgeo⟩, ray G z, fun O hO => ?_, fun x => ?_, fun p p' s t hs ht => ?_⟩
  · exact hmod O (Eventually.of_forall fun n => PFun.Mod.scale (PFun.Mod.comap hO _) _ _)
  · refine le_of_tendsto (hF _) ?_
    filter_upwards [eventually_frac zero_le_one] with n ⟨hn, hr⟩
    have h := G.div x.T (fun _ => z) x.y (fun v => G.geo z (x.y v) (1 / n)) hr fun v => G.geo_spec _ _ _ hr
    rw [G.onePlace x.T (fun _ => z) fun _ _ => rfl, mul_zero, zero_add] at h
    have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
    rw [← mul_assoc, mul_one_div_cancel hn, one_mul] at h'
    refine le_of_eq_of_le ?_ h'
    show n * G.val (at' x.T fun v => G.geo z (x.y v) (clamp (1 / n))) = _
    rw [clamp_of_mem hr]
  · refine (hd (ray G z p s) (ray G z p' t)).congr' ?_
    filter_upwards [eventually_frac hs, eventually_frac ht] with n hs' ht'
    simp only [stage_d, ray, clamp_of_mem hs'.2, clamp_of_mem ht'.2]

namespace IsCone
variable {G z} {Q : Type} {G₁ : PFun Q} {ray : P → ℝ → Q} (h : IsCone G z G₁ ray)
include h

theorem d_same (p : P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : G₁.d (ray p s) (ray p t) = |s - t| * G.d z p := by
  refine tendsto_nhds_unique (h p p s t hs ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_frac hs, eventually_frac ht] with n hs' ht'
  rw [d_geo_geo G z p hs'.2 ht'.2, ← sub_div, abs_div, Nat.abs_cast]
  field_simp [hs'.1]

theorem d_apex (p p' : P) {t : ℝ} (ht : 0 ≤ t) : G₁.d (ray p 0) (ray p' t) = t * G.d z p' := by
  refine tendsto_nhds_unique (h p p' 0 t le_rfl ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_frac ht] with n ht'
  rw [zero_div, d_congr_left _ (d_geo_zero G z p), d_left_geo G z p' ht'.2]
  field_simp [ht'.1]

theorem d_one_le (p p' : P) : G₁.d (ray p 1) (ray p' 1) ≤ G.d p p' := by
  refine le_of_tendsto (h p p' 1 1 zero_le_one zero_le_one) ?_
  filter_upwards [eventually_frac zero_le_one] with n ⟨hn, hr⟩
  refine (mul_le_mul_of_nonneg_left (d_geo_le_left G z p p' hr) (Nat.cast_nonneg n)).trans_eq ?_
  field_simp

theorem d_opposite {a b : P} (hab : G.d a b = G.d z a + G.d z b) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    G₁.d (ray a s) (ray b t) = s * G.d z a + t * G.d z b := by
  refine tendsto_nhds_unique (h a b s t hs ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_frac hs, eventually_frac ht] with n hs' ht'
  have t1 := G.d_triangle (G.geo z a (s / n)) z (G.geo z b (t / n))
  have t2 := G.d_triangle a (G.geo z a (s / n)) b
  have t3 := G.d_triangle (G.geo z a (s / n)) (G.geo z b (t / n)) b
  rw [G.d_comm _ z, d_left_geo G z a hs'.2, d_left_geo G z b ht'.2] at t1
  rw [G.d_comm a (G.geo ..), d_geo_right G z a hs'.2] at t2
  rw [d_geo_right G z b ht'.2] at t3
  have he : G.d (G.geo z a (s / n)) (G.geo z b (t / n)) = s / n * G.d z a + t / n * G.d z b := by linarith
  rw [he]
  field_simp [hs'.1]

theorem d_sq_le (p q : P) {s t e : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : Tendsto (fun n : ℕ => n * (G.d q (G.geo z p (t / n)) - G.d z q)) (hyperfilter ℕ) (𝓝 e)) :
    G₁.d (ray q s) (ray p t) ^ 2 ≤ (t * G.d z p) ^ 2 + 2 * (s * G.d z q) * e + (s * G.d z q) ^ 2 := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have hlim := ((((hinv.const_mul s).const_sub 1).mul_const ((t * G.d z p) ^ 2)).add
    ((((he.pow 2).mul hinv).add (he.const_mul (2 * G.d z q))).const_mul s)).add_const ((s * G.d z q) ^ 2)
  refine (le_of_tendsto_of_tendsto ((h q p s t hs ht).pow 2) hlim ?_).trans_eq (by ring)
  filter_upwards [eventually_frac hs, eventually_frac ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
  have hcn := mul_le_mul_of_nonneg_left (cn_inequality_geodesic G z q hs' (G.geo z p (t / n))) (sq_nonneg (n : ℝ))
  rw [d_left_geo G z p ht'] at hcn
  rw [mul_pow]
  refine hcn.trans_eq ?_
  field_simp
  ring

end IsCone

end Blowup

end AbcFoundations
