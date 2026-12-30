import PCurvature.Hull.Infinity.Compare.Split
import PCurvature.Hull.Complex.Mean
import PCurvature.Hull.Steps.Spans

namespace PCurvatureTheory.Hull.Infinity.Compare
open GaussianFoundations Filter Topology GaussianVarieties Setting Ground RankTwoForms.Planes NumberField
open Fintype (card)
open scoped Matrix.Norms.Elementwise
variable [Ground] {I J K : τ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] [∀ i, Fintype (K i)] {s t r θ θ' : ℝ} {Q : Width τ}
  {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {a a' : ∀ i, Matrix (J i) (I i) ℂ} {b : ∀ i, Matrix (K i) (J i) ℂ}

theorem deep_card (U : Space Q I ι) : Arch.Deep 0 fun i => card (I i) := fun _ l => U.poly.le_exp (neg_pos.2 l)

structure Tiny (s : ℝ) (a : ∀ i, Matrix (J i) (I i) ℂ) : Prop where
  deep : Arch.Deep s fun i => ‖a i‖

namespace Tiny
theorem mono (h : Tiny s a) (l : t ≤ s) : Tiny t a := ⟨h.1.mono l⟩
theorem congr (h : Tiny s a) (e : ∀ i, a i = a' i) : Tiny s a' := funext e ▸ h
theorem zero : Tiny s fun i => (0 : Matrix (J i) (I i) ℂ) := ⟨fun _ _ => .of_forall fun _ => by simp [Real.exp_nonneg]⟩
theorem one [∀ i, DecidableEq (I i)] : Tiny 0 fun i => (1 : Matrix (I i) (I i) ℂ) :=
  ⟨(Arch.Deep.const 1).le fun i => (Matrix.norm_le_iff zero_le_one).2 fun u v => by rw [Matrix.one_apply]; split <;> simp⟩
theorem add (h : Tiny s a) (k : Tiny s a') : Tiny s fun i => a i + a' i := ⟨(h.1.add k.1).le fun _ => norm_add_le ..⟩
theorem sub (h : Tiny s a) (k : Tiny s a') : Tiny s fun i => a i - a' i := ⟨(h.1.add k.1).le fun _ => norm_sub_le ..⟩
theorem mul (h : Tiny s b) (V : Space Q J κ) (k : Tiny t a) (l : r ≤ s + t := by linarith) : Tiny r fun i => b i * a i :=
  ⟨((deep_card V).mul (h.1.mul k.1 l) (zero_add r).ge).le fun _ => norm_mul_le_card ..⟩
end Tiny

theorem exists_greatest {R : Type} [Zero R] (a : ∀ i, Matrix (J i) (I i) R) (f : R → ℂ) : ∃ x : τ → R, ∀ i, ‖(a i).map f‖ ≤ ‖f (x i)‖ ∧ (x i = 0 ∨ ∃ u v, a i u v = x i) := by
  refine Classical.skolem (p := fun i x => ‖(a i).map f‖ ≤ ‖f x‖ ∧ (x = 0 ∨ ∃ u v, a i u v = x)) |>.1 fun i => ?_
  obtain h | h := isEmpty_or_nonempty (J i × I i)
  · exact ⟨0, (Matrix.norm_le_iff (norm_nonneg _)).2 fun u v => h.elim (u, v), .inl rfl⟩
  · obtain ⟨p, l⟩ := Finite.exists_max fun p : J i × I i => ‖f (a i p.1 p.2)‖
    exact ⟨_, (Matrix.norm_le_iff (norm_nonneg _)).2 fun u v => l (u, v), .inr ⟨_, _, rfl⟩⟩

variable {F : Type} [Field F] [NumberField F] {e : F →+* Qbar} {φ : F →+* ℂ} {Φ : Frame matrices Q} {U : Space Q I ι} {V : Space Q J κ} {W : Space Q K μ}
  {A : ∀ i, Matrix (J i) (I i) F} {x x' : ℝ → L.Map ι κ} {y : ℝ → L.Map κ μ}

variable (φ) in
theorem tiny_of_adm (h : Entries Adm fun i => (A i).map e) : ∃ s, Tiny s fun i => (A i).map φ := by
  obtain ⟨x, k⟩ := exists_greatest A φ
  have adm : Adm fun i => e (x i) := (Ultrafilter.eventually_or.1 (.of_forall (f := τ.𝒰) fun i => (k i).2)).elim
    (fun z => SumClosed.congr SumClosed.zero (z.mono fun _ z => by simp [z])) fun m => h (m.mono fun _ ⟨u, v, m⟩ => ⟨u, v, congrArg e m⟩)
  exact (Arch.deep_of_adm e (S := fun i => {x i}) fun _ m => SumClosed.congr adm (m.mono (by simp +contextual))).imp fun s h =>
    ⟨(h (.mk φ) x (by simp)).le fun i => (k i).1⟩

variable (e φ Φ U V) in
def Stands (a : ∀ i, Matrix (J i) (I i) ℂ) (x : ℝ → L.Map ι κ) : Prop := ∀ s, ∀ᶠ k in atTop, ∃ A : ∀ i, Matrix (J i) (I i) F,
  (Entries Adm fun i => (A i).map e) ∧ (Tiny s fun i => (A i).map φ - a i) ∧ (Φ.op U V fun i => (A i).map e) = x k

variable (φ Φ U V) in
theorem stands (h : Entries Adm fun i => (A i).map e) : Stands e φ Φ U V (fun i => (A i).map φ) fun _ => Φ.op U V fun i => (A i).map e :=
  fun _ => .of_forall fun _ => ⟨A, h, Tiny.zero.congr (by simp), rfl⟩

variable (e Φ U V) in
theorem Tiny.stands (h : Tiny s a) (complex : ¬ComplexEmbedding.IsReal φ) : ∃ x, Stands e φ Φ U V a x := by
  choose f near adm using exists_rounding e complex
  refine ⟨fun k => Φ.op U V fun i => ((a i).map (f k i)).map e, fun t => (eventually_ge_atTop t).mono fun k l => ⟨_, ?_, ⟨?_⟩, rfl⟩⟩
  · exact .of_fun (fun i z => e (f k i z)) (fun i z => ‖z‖ ≤ Real.exp (-(s - 1) * τ.N i))
      ((h.1 _ (sub_one_lt s)).mono fun i l u v => ⟨_, (Matrix.norm_entry_le_entrywise_sup_norm _).trans l, rfl⟩) fun z => adm k z _
  · exact (Arch.Deep.exp (neg_le_neg l)).of_le ((near k).mono fun i h => (Matrix.norm_le_iff (Real.exp_nonneg _)).2 fun _ _ => h _)

theorem meanRk_sub (e : F →+* Qbar) (w s) (f g : L.Map ι κ) : meanRk e w s (f - g) ≤ meanRk e w s f + meanRk e w s g := by
  simpa [sub_eq_add_neg] using meanRk_add e w s f (-g)

namespace Stands
theorem congr (h : Stands e φ Φ U V a x) (k : ∀ i, a i = a' i) : Stands e φ Φ U V a' x := funext k ▸ h

theorem moderate (h : Stands e φ Φ U V a x) : ∃ s ≤ 0, Tiny s a := by
  obtain ⟨-, A, adm, l, -⟩ := (h 0).exists
  obtain ⟨s, k⟩ := tiny_of_adm φ adm
  exact ⟨min s 0, inf_le_right, ((k.mono inf_le_left).sub (l.mono inf_le_right)).congr (by simp)⟩

theorem sub (h : Stands e φ Φ U V a x) (k : Stands e φ Φ U V a' x') : Stands e φ Φ U V (fun i => a i - a' i) fun k => x k - x' k := fun s => by
  filter_upwards [h s, k s] with k ⟨A, h, l, p⟩ ⟨B, h', l', q⟩
  refine ⟨fun i => A i - B i, ?_⟩
  simp only [Matrix.map_sub _ (map_sub e), Matrix.map_sub _ (map_sub φ)]
  exact ⟨h.sub h', (l.sub l').congr fun _ => by abel, by rw [Φ.op_sub U V h h', p, q]⟩

theorem mul (h : Stands e φ Φ V W b y) (k : Stands e φ Φ U V a x) : Stands e φ Φ U W (fun i => b i * a i) fun k => (y k).comp (x k) := fun s => by
  obtain ⟨c, -, tb⟩ := h.moderate
  obtain ⟨d, -, ta⟩ := k.moderate
  filter_upwards [h (s - d), k (max d (s - c))] with k ⟨B, h, l, p⟩ ⟨A, h', l', q⟩
  refine ⟨fun i => B i * A i, ?_⟩
  simp only [Matrix.map_mul]
  exact ⟨h.mul h' V.poly, ((l.mul V ((l'.mono le_sup_left).add ta) (r := s)).add (tb.mul V (l'.mono le_sup_right))).congr fun _ => by
    simp [Matrix.sub_mul, Matrix.mul_sub], by rw [← Φ.op_comp U V W h h', p, q]⟩

theorem tiny (h : Stands e φ Φ U V a x) (k : Tiny s a) : ∀ᶠ k in atTop, meanRk e (.mk φ) s (x k) = 0 := (h s).mono fun _ ⟨_, adm, l, q⟩ =>
  q ▸ meanRk_op e _ Φ U V adm fun c lt => ((l.add k).1 c lt).mono fun i h u v => by
    simpa using (Matrix.norm_le_iff (Real.exp_nonneg _)).1 h u v
end Stands

theorem adm_keep [∀ i, DecidableEq (I i)] (e : F →+* Qbar) (S : ∀ i, Finset (I i)) : Entries Adm fun i => (keep F (S i)).map e :=
  .of_zero_one fun i u v => by rw [map_keep, keep, Matrix.diagonal_apply]; split_ifs <;> simp

structure Cut (s : ℝ) (a : ∀ i, Matrix (J i) (I i) ℂ) (c : ∀ i, Matrix (I i) (J i) ℂ) : Prop where
  size : Tiny (-s) c
  source : Tiny 0 fun i => c i * a i
  target : Tiny 0 fun i => a i * c i
  rest : Tiny s fun i => a i - a i * c i * a i
  idem (i) : c i * a i * (c i * a i) = c i * a i

theorem exists_cuts [∀ i, DecidableEq (I i)] (U : Space Q I ι) (s) (a : ∀ i, Matrix (J i) (I i) ℂ) : ∃ c, Cut s a c ∧
    ∃ (v v' : ∀ i, Matrix (I i) (I i) ℂ) (S : ∀ i, Finset (I i)), Tiny 0 v ∧ Tiny 0 v' ∧ ∀ i, v' i * v i = 1 ∧ c i * a i = v i * keep ℂ (S i) * v' i := by
  choose c v v' S l l' one eq size target rest using fun i => exists_cut (a i) (Real.exp_nonneg (-s * τ.N i))
  have h : Tiny 0 v := ⟨(Arch.Deep.const 1).le l⟩
  have h' : Tiny 0 v' := ⟨(Arch.Deep.const 1).le l'⟩
  have k : Tiny 0 fun i => keep ℂ (S i) :=
    ⟨(Arch.Deep.const 1).le fun i => (Matrix.norm_le_iff zero_le_one).2 fun u v => by rw [keep, Matrix.diagonal_apply]; split_ifs <;> simp⟩
  have big (s) : Arch.Deep s fun i => card (I i) * Real.exp (-s * τ.N i) := (deep_card U).mul (.exp le_rfl)
  refine ⟨c, ⟨⟨(big _).le fun i => by simpa [Real.exp_neg] using size i (Real.exp_pos _)⟩, ((h.mul U k (r := 0)).mul U h').congr fun i => (eq i).symm,
    ⟨(big 0).le (by simpa using target)⟩, ⟨(big s).le rest⟩, fun i => ?_⟩, v, v', S, h, h', fun i => ⟨one i, eq i⟩⟩
  rw [eq, Matrix.mul_assoc, Matrix.mul_assoc (v i) _ (v' i), ← Matrix.mul_assoc (v' i), one, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (keep ℂ _)]
  simp +contextual [keep]

variable (Q) in
def Thin (s θ : ℝ) (a : ∀ i, Matrix (J i) (I i) ℂ) : Prop := ∃ b, Tiny s b ∧ ∀ᶠ i in τ.𝒰, ((a i - b i).rank : ℝ) ≤ θ * Q i

variable (complex : ¬ComplexEmbedding.IsReal φ)
include complex

theorem Stands.le_of_thin (h : Stands e φ Φ U V a x) (thin : Thin Q s θ a) : ∀ᶠ k in atTop, meanRk e (.mk φ) s (x k) ≤ θ := by
  classical
  obtain ⟨b, tb, rank⟩ := thin
  choose c v v' S l l' one eq _ _ rest using fun i => exists_cut (a i - b i) le_rfl
  obtain ⟨y, hy⟩ := tb.stands e Φ U V complex
  obtain ⟨u, hu⟩ := Tiny.stands e Φ U U ⟨(Arch.Deep.const 1).le l⟩ complex
  obtain ⟨u', hu'⟩ := Tiny.stands e Φ U U ⟨(Arch.Deep.const 1).le l'⟩ complex
  have le := le_of_tendsto (b := θ) (Φ.ratio_rank U U (adm_keep e S)) <| rank.mono fun i h => by
    have k : keep ℂ (S i) = v' i * (c i * (a i - b i)) * v i := by simp [eq, Matrix.mul_assoc, one, ← Matrix.mul_assoc (v' i)]
    rw [div_le_iff₀ (mod_cast Q.pos i)]; refine le_trans (Nat.cast_le.2 ?_) h
    dsimp only; rw [map_keep, rank_keep, ← rank_keep (R := ℂ), k]
    exact (Matrix.rank_mul_le_left ..).trans ((Matrix.rank_mul_le_right ..).trans (Matrix.rank_mul_le_right ..))
  filter_upwards [(h.sub ((h.sub hy).mul ((hu.mul (stands φ Φ U U (adm_keep e S))).mul hu'))).tiny (tb.congr fun i => by
    have k := rest i
    rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at k
    rw [map_keep, ← eq, ← Matrix.mul_assoc, ← k, sub_sub_cancel])] with k z
  refine ((meanRk_le_add_rk ..).trans (add_le_add z.le ?_)).trans (zero_add θ).le
  rw [sub_sub_cancel]
  open Maass.Reduction.ValuationRanks.Valuations in exact (rk_comp_le_right ..).trans ((rk_comp_le_left ..).trans ((rk_comp_le_right ..).trans le))

theorem Stands.thin (h : Stands e φ Φ U V a x) (le : ∀ᶠ k in atTop, meanRk e (.mk φ) t (x k) ≤ θ) (l : s < t) (l' : θ < θ') : Thin Q s θ' a := by
  classical
  obtain ⟨c, cut, v, v', S, tv, tv', eq⟩ := exists_cuts U s a
  obtain ⟨u, hu⟩ := tv.stands e Φ U U complex
  have tp := tv'.mul U cut.size (r := -s)
  obtain ⟨p, hp⟩ := tp.stands e Φ V U complex
  obtain ⟨k, le, zu, zp, z⟩ := (le.and <| (hu.tiny tv).and <| (hp.tiny tp).and <| ((stands φ Φ U U (adm_keep e S)).sub (hp.mul (h.mul hu))).tiny (s := t - s) <|
    Tiny.zero.congr fun i => by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (c i)]; simp [eq, Matrix.mul_assoc, ← Matrix.mul_assoc (v' i)]).exists
  have ratio := Φ.ratio_rank U U (adm_keep e S)
  rw [← meanRk_proj e (.mk φ) (fun _ => by rw [Φ.op_op U U U (adm_keep e S) (adm_keep e S)]; simp +contextual [keep]) (sub_pos.2 l)] at ratio
  refine ⟨_, cut.rest, (Tendsto.eventually_le_const (lt_of_le_of_lt ?_ l') ratio).mono fun i h => le_trans (Nat.cast_le.2 ?_) ((div_le_iff₀ (mod_cast Q.pos i)).1 h)⟩
  · rw [← sub_add_cancel (Φ.op U U _) ((p k).comp ((x k).comp (u k)))]
    grw [meanRk_add, z, meanRk_comp e _ _ _ (s := -s) (t := t) (by linarith), zp, meanRk_comp e _ _ _ (add_zero t).ge, zu, le]; simp
  · dsimp only; rw [sub_sub_cancel, map_keep, rank_keep, ← rank_keep (R := ℂ), Matrix.mul_assoc, (eq i).2]
    exact (Matrix.rank_mul_le_right ..).trans ((Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_right ..))

end PCurvatureTheory.Hull.Infinity.Compare
