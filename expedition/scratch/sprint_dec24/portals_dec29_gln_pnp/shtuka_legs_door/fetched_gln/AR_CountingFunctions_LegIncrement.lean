import GaussianModel.AllRanks.CountingFunctions.GainingSystems
import GaussianModel.AllRanks.CountingFunctions.Heights
import GaussianModel.AllRanks.Growth.Entropy
import GaussianModel.MaassForms.Variety.Yomdin.Cuts
import GaussianModel.MaassForms.Variety.Degree.HighPowers

noncomputable section
namespace Grand.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Real

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {φ : Scaling k} {h : Maass.Height k ⊤} {N : Sys Ω} {𝒯 : Sys Ω → Prop}

structure Scaling.Leg (φ : Scaling k) (h : Maass.Height k ⊤) (N : Sys Ω) : Prop where
  scales : φ.Scales h
  finite : ∃ s, Count.Sizes.Size {h} N s
  pos : ¬Count.Sizes.Size {h} N 0

theorem Sizes.Size.ht_eq_zero {A : Ω.Sub Unit} (x : Count.Sizes.Size {h} (sys ⊤ A) 0) : Bdl (h.emb A) ∧ ht (h.emb A) = 0 := by
  have z := (Maass.Height.size_sys.1 (x.size (mem_singleton_self h))).2
  rw [zero_mul, hasSize_zero, ← h.emb.map_inf trivial trivial, top_inf_eq] at z
  exact ⟨z.1, z.2.antisymm (Degrees.ht_nonneg z.1)⟩

variable [Complete Ω]

theorem Sizes.Gains.of_even {c : ℝ} (c0 : 0 < c) : ∃ C : ℕ, ∀ (H : Count.Sizes k) h V t D, k.Rich → h ∈ H → V.Over k ⊤ → 0 < t → t ≤ c * D →
    h.Even V D c t⁻¹ → H.Gains 1 C V t := by
  obtain ⟨C, big⟩ := pow_unbounded_of_one_lt (12 * c ^ 2 + 4 * c + 2) one_lt_two
  refine ⟨C + 1, fun H h V t D r m v t0 deg e => .of_lt r v t0 fun _ X Λ K T x l full K2 T0 lt le => ?_⟩
  have D0 : 0 < D := pos_of_mul_pos_right (t0.trans_le deg) c0.le
  have τ0 := H.tilt_nonneg X T0.le
  have tl := mul_le_mul_of_nonneg_left (H.le_tilt m X T0.le) x.pos.le
  generalize H.tilt X T = τ at *
  replace le : K * ((12 * c ^ 2 + 4 * c + 2) * (1 + τ)) ≤ T := by rw [pow_succ', mul_assoc] at le; exact le_trans (by gcongr _ * (?_ * _); grw [big, K2]) le
  have τT : τ ≤ T := by grw [← le, ← K2]; linarith [show 0 ≤ (12 * c ^ 2 + 4 * c) * (1 + τ) by positivity]
  have r0 := x.pos
  have mv : Yomdin.Moved h D c t⁻¹ X ((1 - 1 / 2) * D * (2 * c * (τ + 2 * c) * X.rank / t)) (1 / 2 * D * (2 * (τ + 1 + 2 * c ^ 2) * X.rank / T)) := by
    obtain ⟨N, A, rfl⟩ := X.exists_rep
    have n := (Sys.over_sys.1 x).1
    obtain ⟨B, b, lB, -, eB⟩ := exists_tiltHt T0.le (h.neutral n) (inf_le_left (b := h.emb A))
    rw [Sys.rank_sys] at r0 tl ⊢
    rw [h.excess_mul_tilt_eq_tiltHt n trivial T0.le, ← eB] at tl
    have e₁ : exc B (h.emb A) ≤ dist B (h.emb N ⊓ h.emb A) := (excess_mono₃ le_rfl inf_le_right).trans (excess_le_dist₂ ..)
    have e₂ : exc (h.emb N) B ≤ exc N A + dist B (h.emb N ⊓ h.emb A) := (excess_triangle₄ _ (h.emb N ⊓ h.emb A) _).trans
      (add_le_add (by rw [Hulls.excess_self_inf₃, h.emb.exc_apply_apply trivial trivial]) ((excess_le_dist₂ ..).trans_eq (dist_comm ..)))
    have d0 := dist_nonneg (x := B) (y := h.emb N ⊓ h.emb A)
    generalize dist B (h.emb N ⊓ h.emb A) = d at *
    have b0 := Degrees.ht_nonneg b
    have d1 : d ≤ exc N A := le_of_mul_le_mul_left (by linear_combination tl + b0 + exc N A * τT) T0
    refine ⟨N, A, B, rfl, n, trivial, b, lB, ?_, ?_⟩
    · linear_combination tl + T * d0 + c * (e₂ + d1) + (τ + 2 * c) * exc N A * (one_le_div t0).2 deg
    · have : d ≤ exc N A * τ / T := (le_div_iff₀' T0).2 (by linarith)
      linear_combination D * (e₁ + this) + c * (e₂ + d1) + D * exc N A * inv_anti₀ T0 lt.le + 2 * c * exc N A * (one_le_div T0).2 (lt.le.trans deg)
  have z : 0 < Λ * (t / T) := by positivity
  have cuts := mv.cuts (Λ := 2 * (Λ * (t / T))) r v e D0 c0.le (by positivity) (by positivity) l.le (by norm_num) (by norm_num) 1 (by positivity)
  have share : Yomdin.share k (2 * (Λ * (t / T))) (X * V) 0 / V.rank ≤ X.rank * ((X * V).hull k (Λ * (t / T)) / (Λ * (t / T))) := by
    generalize Λ * (t / T) = y at z
    have := v.pos
    simp only [Yomdin.share, Nat.cast_zero, zero_add, div_one, mul_div_cancel_left₀ y two_ne_zero, (x.mul v).raw_eq_rank_mul_hull, Sys.rank_mul, show 2 * y - y = y by ring]
    field_simp; linarith [(X * V).hull_mul_le (k := k) z.le one_le_two]
  rw [sum_range_one, x.raw_eq_rank_mul_hull, Nat.cast_one] at cuts
  have err : (12 * c ^ 2 + 4 * c + 2) * (1 + τ) / T ≤ K⁻¹ := by rw [div_le_iff₀ T0]; exact (le_inv_mul_iff₀ (by positivity)).2 le
  have spare : 0 ≤ (12 * c ^ 2 * τ + 4 * c) / T := by positivity
  rw [pow_one]
  exact le_of_mul_le_mul_left (by linear_combination cuts + X.rank * full + Λ * share + Λ * X.rank * (err + spare) +
    4 * c * (τ + 2 * c) * X.rank * Λ / T * div_self t0.ne') (mul_pos l r0)

namespace Scaling.Leg
variable (g : φ.Leg h N) (r : k.Rich)
include g r

theorem gains : ∃ C : ℕ, ∀ t ≥ (1 : ℝ), ∃ s > (0 : ℝ), ∃ p : ℕ, p * s = t ∧ Count.Sizes.Gains {h} 1 C (φ.flow s N ^ p) t := by
  obtain ⟨s, x⟩ := g.finite
  obtain ⟨D, lub⟩ := exists_isLUB (s := h.tilt N '' Set.Ici 0) (by simp) ⟨s, Set.forall_mem_image.2 fun T l => by simpa [Sizes.tilt] using x.le l⟩
  have hi {T} (l : 0 ≤ T) : h.tilt N T ≤ D := lub.1 ⟨T, l, rfl⟩
  have D0 : 0 < D := not_le.1 fun z => g.pos ⟨x.over, fun l => by simpa [Sizes.tilt] using (hi l).trans z⟩
  obtain ⟨c, margin, inv⟩ := exists_ge_ge (5 * (D + 2)) (1 / D)
  obtain ⟨C, even⟩ := Sizes.Gains.of_even (k := k) (c := c) (by linarith)
  refine ⟨C, fun t (t1 : 1 ≤ t) => ?_⟩
  have t0 : 0 < t := by linarith
  obtain ⟨_, ⟨T, T0, rfl⟩, lo, -⟩ := lub.exists_between (sub_lt_self D (show 0 < 1 / (8 * t ^ 3) by positivity))
  obtain ⟨p, big⟩ := exists_nat_gt (2 * t ^ 2 * T)
  have p0 : (0 : ℝ) < p := (mul_nonneg (by positivity) T0).trans_lt big
  have tl {y} (l : 0 ≤ y) : h.tilt (φ.flow (t / p) N) y = t / p * h.tilt N (y / (t / p)) := by
    rw [← g.scales.tilt N (by positivity) (by positivity), mul_div_cancel₀ _ (by positivity)]
  have o := φ.over_flow (t / p) x.over
  have i := inv_le_one_of_one_le₀ t1
  have e := Maass.Height.even_pow (h := h) (Λ := t⁻¹) (D := t / p * D) (δ := t / p * (1 / (8 * t ^ 3))) (m := p) (s := D + 2) o (by positivity)
    (by grw [tl (by positivity), hi (by positivity)]; exact le_add_of_nonneg_right (by positivity))
    (by rw [tl (by positivity), ← mul_sub]; gcongr _ * ?_; exact lo.le.trans (h.tilt_mono N T0 (by field_simp; linarith))) i (le_of_eq (by field_simp)) (by linarith)
    (le_of_eq_of_le (b := D + 9 / (8 * t ^ 3)) (by field_simp) (by grw [← t1]; nlinarith))
  exact ⟨t / p, by positivity, p, by field_simp, even _ h _ t _ r (by simp) (o.pow p) t0
    (by rw [div_le_iff₀ D0] at inv; field_simp; linarith) (e.mono margin le_rfl)⟩

theorem exists_ent : ∃ s C, ∀ t ≥ 1, ∀ U > 0, ∃ y > 0, ∃ p : ℕ, Count.Sizes.Size {h} (φ.flow y N ^ p) (s * U * t) ∧
    ∀ X, Count.Sizes.Size {h} X (2 * ((1 + s) * U)) → ent k X + log t ≤ ent k (X * φ.flow y N ^ p) + C := by
  obtain ⟨s, x⟩ := g.finite
  obtain ⟨C, gains⟩ := g.gains r
  obtain ⟨C', le⟩ := Sizes.Gains.ent_le (k := k) 1 C
  have sc : ∀ a ∈ ({h} : Count.Sizes k), φ.Scales a := by simpa using g.scales
  have s0 := x.nonneg
  refine ⟨s, C' + log (2 * (1 + s)), fun t t1 U U0 => ?_⟩
  obtain ⟨y, y0, p, e, v⟩ := gains t t1
  refine ⟨U * y, by positivity, p, ((x.flow sc (by positivity)).pow p).mono (le_of_eq (by rw [← e]; ring)), fun X z => ?_⟩
  have := le _ _ _ _ (2 * (1 + s)) r v (by linarith) ((z.flow sc (inv_pos.2 U0)).mono (le_of_eq (by field_simp)))
  rw [φ.ent_flow _ z.over, log_div v.pos.ne' (by positivity), Nat.cast_one] at this
  rw [← φ.ent_flow U⁻¹ (z.over.mul ((φ.over_flow _ x.over).pow p)), map_mul, map_pow, φ.flow_flow (by positivity) (by positivity), inv_mul_cancel_left₀ U0.ne']
  linarith

end Scaling.Leg

section
variable {d t : ℝ} (one : 𝒯 1) (mul : ∀ {X Y}, 𝒯 X → 𝒯 Y → 𝒯 (X * Y)) (flow : ∀ {X}, ∀ t > 0, 𝒯 X → 𝒯 (φ.flow t X))
include one mul flow

theorem Scaling.DimLe.up_units (dim : φ.DimLe d) (m : 𝒯 N) (n : N.Over k ⊤) (l : 2 ≤ t) : ∃ O, 𝒯 O ∧
    (∀ (H : Count.Sizes k) s, (∀ h ∈ H, φ.Scales h) → H.Size N (s * t) → H.Size O (2 * s)) ∧ ent k (O * N) ≤ ent k O + d * log t + 1 := by
  have t0 : 0 < t := by linarith
  by_contra! big
  have all (j : ℕ) : ∃ O, O.Over k ⊤ ∧ 𝒯 O ∧ (∀ (H : Count.Sizes k) s, (∀ h ∈ H, φ.Scales h) → H.Size N (s * t) → H.Size O (2 * s)) ∧
      φ.flow (t ^ j) O = φ.run N t j ∧ (d * log t + 1) * j + ent k (1 : Sys Ω) ≤ ent k O := by
    induction j with
    | zero => exact ⟨1, .one, one, fun H s _ x => Sizes.Size.one.mono (by nlinarith [x.nonneg]), by simp⟩
    | succ j ih =>
      obtain ⟨O, o, tame, size, e, le⟩ := ih
      refine ⟨φ.flow t⁻¹ (O * N), φ.over_flow _ (o.mul n), flow _ (by positivity) (mul tame m),
        fun H s sc x => (((size H s sc x).mul x).flow sc (by positivity)).mono ?_, ?_, ?_⟩
      · rw [inv_mul_le_iff₀ t0]; nlinarith [nonneg_of_mul_nonneg_left x.nonneg t0]
      · rw [φ.flow_flow (by positivity) (by positivity), pow_succ, mul_inv_cancel_right₀ t0.ne', map_mul, e, φ.run_succ]
      · rw [φ.ent_flow _ (o.mul n)]; push_cast; linarith [big O tame size]
  obtain ⟨j, few, large⟩ := ((dim N n t (by linarith) _ one_half_pos).and_eventually (tendsto_natCast_atTop_atTop.eventually_gt_atTop (-2 * ent k (1 : Sys Ω)))).exists
  obtain ⟨O, o, -, -, e, le⟩ := all j
  rw [← e, φ.ent_flow _ o] at few; linarith

theorem Scaling.DimLe.up_hidden {ι : Type} [Fintype ι] {a : ι → Maass.Height k ⊤} {M : ι → Sys Ω} {H : Count.Sizes k} (dim : φ.DimLe (d + Fintype.card ι))
    (r : k.Rich) (sc : ∀ h ∈ H, φ.Scales h) (leg : ∀ i, φ.Leg (a i) (M i)) (tame : ∀ i, 𝒯 (M i)) (zero : ∀ i, H.Size (M i) 0)
    (apart : ∀ i j, j ≠ i → Count.Sizes.Size {a i} (M j) 0) (finite : ∀ N, 𝒯 N → N.Over k ⊤ → ∀ i, ∃ s, Count.Sizes.Size {a i} N s) :
    ∃ C, ∀ N t, 𝒯 N → 2 ≤ t → H.Size N t → ∃ O, 𝒯 O ∧ H.Size O C ∧ ent k (O * N) ≤ ent k O + d * log t + C := by
  classical
  choose s C gain using fun i => (leg i).exists_ent r
  refine ⟨max 2 (∑ i, C i + 1), fun N t m t2 n => ?_⟩
  have unit (i) : ∃ U > 0, Count.Sizes.Size {a i} N (U * t) :=
    have ⟨s, x⟩ := finite N m n.over i; ⟨s + 1, by linarith [x.nonneg], x.mono (by nlinarith [x.nonneg])⟩
  choose U U0 size using unit
  choose y y0 p own gain using fun i => gain i t (by linarith) _ (U0 i)
  let V (i) := φ.flow (y i) (M i) ^ p i
  have sa (i) : ∀ h ∈ ({a i} : Count.Sizes k), φ.Scales h := by simpa using (leg i).scales
  have none {H : Count.Sizes k} (sc : ∀ h ∈ H, φ.Scales h) (A : Finset ι) (z : ∀ j ∈ A, H.Size (M j) 0) : H.Size (∏ j ∈ A, V j) 0 := by
    simpa using Sizes.Size.prod fun j m => ((z j m).flow sc (y0 j)).pow (p j)
  have v := none sc univ fun j _ => zero j
  have tv : 𝒯 (∏ j, V j) := prod_induction _ 𝒯 (fun _ _ => mul) one fun j _ => by
    simpa using prod_induction (s := range (p j)) (fun _ => φ.flow (y j) (M j)) 𝒯 (fun _ _ => mul) one fun _ _ => flow _ (y0 j) (tame j)
  obtain ⟨O, tO, small, le⟩ := dim.up_units one mul flow (mul tv m) (v.over.mul n.over) t2
  have lo (A : Finset ι) : ent k O + #A * log t ≤ ent k (O * ∏ j ∈ A, V j) + ∑ j ∈ A, C j := by
    induction A using Finset.cons_induction with
    | empty => simp
    | cons i A out ih =>
      have o := small {a i} ((1 + s i) * U i) (sa i) <| by
        rw [← mul_prod_erase _ _ (mem_univ i)]
        exact (((own i).mul (none (sa i) _ fun j m => apart i j (ne_of_mem_erase m))).mul (size i)).mono (le_of_eq (by ring))
      have := gain i _ ((o.mul (none (sa i) A fun j m => apart i j (ne_of_mem_of_not_mem m out))).mono (add_zero _).le)
      rw [prod_cons, sum_cons, card_cons, mul_comm (V i), ← mul_assoc]; push_cast; linarith
  refine ⟨_, mul tO tv, ((small H 1 sc (by simpa using v.mul n)).mul v).mono (by simp), ?_⟩
  specialize lo univ
  rw [card_univ] at lo
  rw [mul_assoc]; linarith [le_max_right 2 (∑ i, C i + 1)]

end
end Grand.Count
