import PCurvature.Hull.Infinity.Defs
import PCurvature.Hull.Infinity.Compare.Ranks
import GaussianModel.MaassForms.Reduction.ValuationRanks.PairRanks

namespace PCurvatureTheory.Hull.Infinity
open GaussianFoundations Filter Topology GaussianVarieties Setting Ground RankTwoForms.Planes NumberField Compare
open Maass.Reduction.ValuationRanks.Valuations (proj isProj rk_comp_le_left)
open scoped Matrix.Norms.Elementwise
variable [Ground] {ι κ μ F : Type} [Finite ι] [Finite κ] [Finite μ] [Field F] [NumberField F] {e : F →+* Qbar} {φ : F →+* ℂ} {Q : Width τ}
  {I J K : τ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] [∀ i, Fintype (K i)] {Φ : Frame matrices Q} (U : Space Q I ι) {V : Space Q J κ} (W : Space Q K μ)
  {A : ∀ i, Matrix (J i) (I i) F} {T : ∀ i, Matrix (K i) (I i) F} {Z : ∀ i, Submodule F (J i → F)} {X : L.Sub κ} {s t θ θ' : ℝ}
  (complex : ¬ComplexEmbedding.IsReal φ) (hA : Entries Adm fun i => (A i).map e) (hT : Entries Adm fun i => (T i).map e) (spans : Steps.Spans Φ e V Z X)

theorem Compare.exists_section (H : L.Map ι κ) : ∃ S : L.Map κ ι, ∀ y ∈ H.range, H (S y) = y := by
  obtain ⟨v, -⟩ := ae_arch_over.exists
  have p := isProj v H.range
  have k := isProj v H.ker
  have ex (y) : ∃ x, ∀ x', proj v H.range y = H x' ∧ proj v H.ker x' = 0 ↔ x = x' := by
    obtain ⟨x, eq⟩ : ∃ x, H x = proj v H.range y := by simpa using p.mem y
    refine ⟨x - proj v H.ker x, fun x' => ⟨fun h => ?_, ?_⟩⟩
    · have z := k.fix (u := x - x') (by simp [eq, h])
      rw [map_sub, h.2, sub_zero] at z; simp [z]
    · rintro rfl; simp [k.fix (k.mem x), eq, show H (proj v H.ker x) = 0 by simpa using k.mem x]
  choose f h using ex
  exact ⟨⟨f, ((proj v H.range).copair (-H)).ker ⊓ (Lin.Map.copair 0 (proj v H.ker)).ker, by simpa [Lin.Sub.Rel, add_neg_eq_zero] using h⟩,
    fun y m => ((h y _).2 rfl).1.symm.trans (p.fix m)⟩

include complex in
theorem Compare.exists_deep_cut (Φ : Frame matrices Q) (V : Space Q J κ) {G : ∀ i, Matrix (J i) (J i) F} (adm : Entries Adm fun i => (G i).map e) (pos : 0 < θ) :
    ∃ s c, Cut s (fun i => (G i).map φ) c ∧ ∀ᶠ i in τ.𝒰, (((G i).map φ - (G i).map φ * c i * (G i).map φ).rank : ℝ) ≤ θ * Q i := by
  classical
  have ratio := Φ.ratio_rank V V adm
  have hH := stands φ Φ V V adm
  generalize (Φ.op V V fun i => (G i).map e) = H at ratio hH
  obtain ⟨S, inv⟩ := exists_section H
  obtain ⟨s, l⟩ := (eventually_meanRk_le e (.mk φ) S (ε := θ / 3) (by positivity)).exists
  obtain ⟨c, cut, -⟩ := exists_cuts V (1 - s) fun i => (G i).map φ
  refine ⟨_, c, cut, by_contra fun n => ?_⟩
  obtain ⟨-, le⟩ := (hH.le_of_thin complex (θ := rk H.range - θ / 2) ⟨_, cut.rest, by
    filter_upwards [Ultrafilter.eventually_not.2 n, Tendsto.eventually_le_const (lt_add_of_pos_right _ (half_pos pos)) ratio] with i n h
    have k := Nat.cast_le (α := ℝ).2 ((Nat.add_le_add_left (Matrix.rank_mul_le_right ((G i).map φ) _) _).trans (rank_rest (cut.idem i)))
    have eq : ((G i).map e).rank = ((G i).map φ).rank := by
      rw [Matrix.rank, Matrix.rank, ← Steps.extend_range, ← Steps.extend_range, Steps.finrank_extend, Steps.finrank_extend]
    rw [div_le_iff₀ (mod_cast Q.pos i), eq] at h
    rw [Nat.cast_add, ← Matrix.mul_assoc] at k
    rw [sub_sub_cancel]; linarith⟩).exists
  have k := meanRk_comp e (.mk φ) H S (sub_add_cancel 1 s).ge
  rw [meanRk_proj e _ (p := H.comp S) (fun _ => inv _ (by simp)) one_pos] at k
  have h := rk_comp_le_left (H.comp S) H
  rw [show (H.comp S).comp H = H from Lin.Map.ext fun _ => inv _ (by simp)] at h
  linarith

include complex hA hT spans

theorem deep_of_near
    (h : ∀ᶠ i in τ.𝒰, Near φ (((A i).map φ).mulVec '' {x | ‖x‖ ≤ 1 ∧ ‖((T i).map φ).mulVec x‖ ≤ 1}) (Z i) (Real.exp (-s * τ.N i)) (θ * Q i))
    (l : t < s) (l' : θ < θ') : Deep e (.mk φ) t θ' (Φ.op U V fun i => (A i).map e) (Φ.op U W fun i => (T i).map e) X := by
  classical
  obtain ⟨G, whole, eq, rfl⟩ := spans
  obtain ⟨r, c, cut, rank⟩ := exists_deep_cut complex Φ V (whole.adm e) (sub_pos.2 l')
  obtain ⟨d, ball, -⟩ := exists_cuts U 0 fun i => (T i).map φ
  obtain ⟨x, hx⟩ := cut.size.stands e Φ V V complex
  obtain ⟨y, hy⟩ := ball.size.stands e Φ W U complex
  have thin {M : τ → Type} [∀ i, Fintype (M i)] {q : ∀ i, Matrix (I i) (M i) ℂ} (tq : Tiny 0 q) (tT : Tiny 0 fun i => (T i).map φ * q i) :
      Thin Q t θ' fun i => ((A i).map φ - (G i).map φ * c i * (A i).map φ) * q i := by
    obtain ⟨b, k⟩ := Filter.skolem.1 ((h.and eq).mono fun i h => exists_of_near (h.2 ▸ Steps.extend_range φ (G i)) h.1 (Real.exp_nonneg _) (1 - (G i).map φ * c i) (q i))
    have tb : Tiny s b := ⟨(((tq.1.add tT.1).add (.const 1)).mul (.exp le_rfl) (zero_add s).ge).of_le (k.mono fun _ => And.left)⟩
    refine ⟨_, (Tiny.one.sub cut.target).mul V tb, (k.and rank).mono fun i ⟨⟨_, k⟩, rank⟩ => ?_⟩
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] at k rank ⊢
    linarith
  have rest := (stands φ Φ U V hA).sub (((stands φ Φ V V (whole.adm e)).mul hx).mul (stands φ Φ U V hA))
  obtain ⟨k, hB, hC⟩ := (((rest.sub ((rest.mul hy).mul (stands φ Φ U W hT))).le_of_thin complex (s := t) (θ := θ') (by
    simpa only [Matrix.mul_sub _ 1, Matrix.mul_one, ← Matrix.mul_assoc] using
      thin (Tiny.one.sub ball.source) (ball.rest.congr (by simp [Matrix.mul_sub, Matrix.mul_assoc])))).and
    ((rest.mul hy).le_of_thin complex (thin (ball.size.mono neg_zero.ge) ball.target))).exists
  exact ⟨_, _, hB, hC, fun u => by simp [sub_sub _ (_ - _)]⟩

theorem near_of_deep (h : Deep e (.mk φ) s θ (Φ.op U V fun i => (A i).map e) (Φ.op U W fun i => (T i).map e) X) (l : t < s) (l' : 4 * θ < θ') :
    ∀ᶠ i in τ.𝒰, Near φ (((A i).map φ).mulVec '' {x | ‖x‖ ≤ 1 ∧ ‖((T i).map φ).mulVec x‖ ≤ 1}) (Z i) (Real.exp (-t * τ.N i)) (θ' * Q i) := by
  classical
  obtain ⟨G, whole, eq, rfl⟩ := spans
  obtain ⟨B, C, hB, hC, mem⟩ := h
  have hH := stands φ Φ V V (whole.adm e)
  replace hA := stands φ Φ U V hA
  replace hT := stands φ Φ U W hT
  generalize (Φ.op V V fun i => (G i).map e) = H, (Φ.op U V fun i => (A i).map e) = A', (Φ.op U W fun i => (T i).map e) = T' at mem hH hA hT
  obtain ⟨S, inv⟩ := exists_section H
  obtain ⟨r, hS⟩ := (eventually_meanRk_le e (.mk φ) (S.comp (A' - B - C.comp T')) (ε := θ' / 4 - θ) (by linarith)).exists
  obtain ⟨c, cut, -⟩ := exists_cuts V (s - r) fun i => (G i).map φ
  obtain ⟨d, ball, -⟩ := exists_cuts U 0 fun i => (T i).map φ
  obtain ⟨x, hx⟩ := cut.size.stands e Φ V V complex
  obtain ⟨m, lo, hi⟩ := exists_between l
  have thin {M : τ → Type} [∀ i, Fintype (M i)] {ν : Type} [Finite ν] (Y : Space Q M ν) {q : ∀ i, Matrix (I i) (M i) ℂ} (tq : Tiny 0 q)
      (tT : Tiny 0 fun i => (T i).map φ * q i) : Thin Q m (θ' / 2) fun i => ((A i).map φ - (G i).map φ * c i * (A i).map φ) * q i := by
    obtain ⟨y, hy⟩ := tq.stands e Φ Y U complex
    refine ((hA.sub ((hH.mul hx).mul hA)).mul hy).thin complex (θ := θ + θ' / 4) ?_ hi (by linarith)
    filter_upwards [hy.tiny tq, (hT.mul hy).tiny tT, (hH.mul hx).tiny cut.target, (hH.sub ((hH.mul hx).mul hH)).tiny cut.rest] with k zq zT zP zH
    have eq : (A' - (H.comp (x k)).comp A').comp (y k) = (1 - H.comp (x k)).comp (B.comp (y k) + C.comp (T'.comp (y k))) +
        (H - (H.comp (x k)).comp H).comp ((S.comp (A' - B - C.comp T')).comp (y k)) := Lin.Map.ext fun u => by
      simp [-map_sub, inv _ (mem _)]; simp; abel
    have one : meanRk e (.mk φ) 0 (1 : L.Map κ κ) = 0 := meanRk_neutral e _ (by simp) le_rfl
    grw [eq, meanRk_add, meanRk_comp e _ (1 - _) _ (zero_add s).ge, meanRk_comp e _ (H - _) _ (sub_add_cancel s r).ge, zH, Compare.meanRk_sub, one, zP, meanRk_add,
      meanRk_comp e _ B _ (add_zero s).ge, meanRk_comp e _ C _ (add_zero s).ge, meanRk_comp e _ _ (y k) (add_zero r).ge]
    linarith
  obtain ⟨b, tb, rank⟩ := thin U (Tiny.one.sub ball.source) (ball.rest.congr (by simp [Matrix.mul_sub, Matrix.mul_assoc]))
  obtain ⟨b', tb', rank'⟩ := thin W (ball.size.mono neg_zero.ge) ball.target
  filter_upwards [eq, rank, rank', ((deep_card U).mul tb.1 (zero_add m).ge).add ((deep_card W).mul tb'.1 (zero_add m).ge) t lo] with i eq rank rank' small
  exact near_of_eq (eq ▸ Steps.extend_range φ (G i)) (Y := c i * (A i).map φ) (thin := (add_le_add rank rank').trans (by linarith)) (small := small)
    (by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]; abel)

end PCurvatureTheory.Hull.Infinity
