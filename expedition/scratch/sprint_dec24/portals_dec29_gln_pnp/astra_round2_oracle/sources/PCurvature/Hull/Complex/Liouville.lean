import PCurvature.Hull.Complex.Defs
noncomputable section
namespace PCurvatureTheory.Hull.Arch
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Sheaf Lin.Sub Filter Topology MeasureTheory GaussianVarieties Setting Ground
open Arakelov.Places (Over powers numbers spot)
open Maass.Reduction.ValuationRanks.Valuations hiding spot numbers
open Maass.Remote (rkAt rkAt_eq)
variable [Ground] {ι κ : Type} [Finite ι] [Finite κ] {v : L.Place} {s t c : ℝ} {u : L.Map ι κ}

theorem zeros_le {X : L.Sub ι} (b : Bdl X) (f : Mat ι κ) {g : L.Place → ℝ} (pos : 0 < s) (lt : s < t)
    (h : ∀ v (o : Over none v), g v + (powers o).rOn t X (.ofMat f) ≤ rk (X.map f)) : s * ∫ v, g v ∂arch ≤ ht X := by
  rw [integral_arch, ← integral_const_mul]
  have : ∀ᵐ v, s * (order matrices.infty v * g v) ≤ locLen ((sheaf X).map f) v := by
    filter_upwards [Motives.ae_ordAt matrices.infty, ae_mul_tail_le ((sheaf X).map f)] with v eq le
    replace eq : ord (spot none) v = order matrices.infty v := by simp [Maass.Reduction.ValuationRanks.Valuations.ord, spot, eq, order_nonneg]
    obtain z | o := (order_nonneg matrices.infty v).eq_or_lt
    · simp [← z]
    rw [← eq] at o ⊢
    replace h := h v o
    have k : rkAt v _ f X ≤ (powers o).rOn t X _ := ((numbers none).scalesPos o f X pos lt).2
    refine le_trans ?_ (le (ord (spot none) v * s) (by positivity))
    rw [← mul_assoc, mul_comm s]; gcongr
    rw [rkAt_eq _ _ _ b] at k
    rw [sheafCorank, show sat ((sheaf X).map f) = X.map f by simp [sat_sheaf b]]; linarith
  by_cases i : Integrable fun v => s * (order matrices.infty v * g v); swap
  · rw [integral_undef i, ← height_sheaf b]; exact height_nonneg _
  grw [integral_mono_ae i (integrable_locLen _) this, integral_locLen, height_map_le, height_sheaf b]
  simp

theorem comp_proj (v) (u : L.Map ι κ) : u.comp ((Lin.Map.ofMat .fst).comp (proj v u.graph)) = (Lin.Map.ofMat .snd).comp (proj v u.graph) := by
  ext1 x; simpa using Lin.Map.mem_graph.1 ((isProj v u.graph).mem x)

theorem r_add_rOn (o : Over none v) (t) (u : L.Map ι κ) : rkBelow v (-t) u + (powers o).rOn t u.graph (.ofMat .fst) ≤ rk (u.graph.map .fst) := by
  have int := (pol_mat_comp .snd _).trans (isProj v u.graph).pol
  rw [← comp_proj] at int; rw [Powers.rOn]
  generalize (Lin.Map.ofMat .fst).comp (proj v u.graph) = g at *
  obtain ⟨c, -, h⟩ := (powers o).exists_smith .top (a := g) trivial t
  have : rk (1 - g.comp c).range ≤ rk c.ker := rk_mono (Lin.Map.image_le_iff.2 fun x _ => by simp [h.inv])
  grw [rkBelow_eq o, (powers o).r_le_add_rk _ u ((u.comp g).comp c), (powers o).r_comp_left _ int, h.r_inv, ← h.rk_source, rk_comp_le_left c,
    show u - (u.comp g).comp c = u.comp (1 - g.comp c) by ext1; simp, rk_comp_le_right, this]
  simpa [add_comm] using c.rk_ker_add_range.le

theorem poles_le {X} (b : Bdl X) (u : L.Map ι κ) (pos : 0 < s) (lt : s < t) : ∫ v, rkBelow v (-t) u ∂arch ≤ ht X / s + 2 * dist X u.graph := by
  have := zeros_le (g := (rkBelow · (-t) u - 2 * dist X u.graph)) b .fst pos lt fun v o => by
    linarith [r_add_rOn o t u, (powers o).rankOn_le_add_excess t X (.ofMat .fst) u.graph, excess_le_dist₂ X u.graph,
      (abs_le.1 ((abs_rk_sub_le ..).trans (dist_map_le .fst X u.graph))).1]
  rw [integral_sub (integrable_rkBelow ..) (integrable_const _), ← le_div_iff₀' pos] at this; simpa using this

theorem height_domain (b : Bdl u.graph) {G} (l : G ≤ sheaf u.graph) : height (G.map .fst) = height G :=
  have i : sheaf u.graph ⊓ .ker .fst ≤ ⊥ := le_bot_iff.2 <| sat_eq_bot.1 <| by simpa [sat_sheaf b] using rk_exact .fst u.graph
  height_map_eq fun _ h z => i ⟨l h, z⟩

theorem ideal_le {P : L.Div} (m : u.Mor 0 fun _ => P) (p : 0 ≤ P) : (ideal P).pow ι ≤ (sheaf u.graph).map .fst := by
  refine (Sheaf.eq_of_le (F := (sheaf u.graph ⊓ ideals (Sum.elim (fun _ => P) 0)).map .fst)
    (by rw [map_le_iff]; intro x h; simpa using fun i => mem_ideals.1 h.2 (.inl i)) (by simp [sat_sheaf m.bundle_graph₃]) ?_).ge.trans (map_mono _ inf_le_left)
  rw [height_domain m.bundle_graph₃ inf_le_left, height_inf_ideals (by simp [p]) m.bundle_graph₃]
  exact (congrArg _ (Eq.trans (by congr 1; funext i; cases i <;> simp) (m.add_const (-P)).deg_eq)).trans_le (by simp [deg_const, height_ideal p])

theorem pol_le {D : L.Div} (m : u.Mor 0 fun _ => D) : Arakelov.Places.Avoids v D → pol (val v) u ≤ 0
  | ⟨P, p, l, e⟩ => by
    simpa [pol_eq, m.bundle_graph₃, Lax.map_pow, e] using rk_mono ((image v).mono (ideal_le (m.mono (by simp) fun _ => l) p))

theorem ht_le (m : u.Mor 0 fun _ => c • matrices.infty) (p : 0 ≤ c) : ht u.graph ≤ c * ∫ v, rkBelow v 0 u ∂arch := by
  have P := smul_div_nonneg p matrices.infty_nonneg
  have le := integral_rk_le_lenAt .fst P u.graph
  rw [lenAt_eq_lenMod _ P m.bundle_graph₃, lenMod_order P, len_of_ge (ideal_le m P), height_domain m.bundle_graph₃ le_rfl, height_sheaf m.bundle_graph₃, height_pow, height_ideal P,
    integral_congr_ae ((order_smul matrices.infty_nonneg p).mono fun v h => (congrArg (· * _) h).trans (mul_assoc ..)), integral_const_mul, ← integral_arch,
    integral_congr_ae (g := fun v => Nat.card ι - rkBelow v 0 u) (ae_arch_over.mono fun v o => by simp [rkBelow_eq o, Powers.r_at_zero, pol_eq]),
    integral_sub (by simp) (integrable_rkBelow ..)] at le
  simp at le; linarith

theorem liouville (m : u.Mor 0 fun _ => c • matrices.infty) (p : 0 ≤ c) (pos : 0 < s) (lt : s < t) :
    s * ∫ v, rk u.range - rkBelow v t u ∂arch ≤ c * ∫ v, rkBelow v 0 u ∂arch := by
  refine (zeros_le m.bundle_graph₃ .snd pos lt fun v o => ?_).trans (ht_le m p)
  grw [Powers.rOn, ← comp_proj, (powers o).r_comp_right _ ((pol_mat_comp ..).trans (isProj ..).pol), rkBelow_eq o, sub_add_cancel]
  exact rk_mono (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (mem_map_snd.2 ⟨x, by simp⟩))
end PCurvatureTheory.Hull.Arch
