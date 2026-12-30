module

public import AbcConjecture.Foundations.Places.Real.Place.Coordinates

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace RealTag
open Arith
variable {A : Arith} {σ : RScale}

theorem plus_rank (l l' : RealTag A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    (Fintype.card (Fin (l.m J) ⊕ Fin (l'.m J)) : ℝ) ^ 3 ≤ c * σ.u J := by
  obtain ⟨c, hc⟩ := l.rank
  obtain ⟨c', hc'⟩ := l'.rank
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (l.m J)) (Nat.cast_nonneg (l'.m J)) 3
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  norm_num at this
  linarith

theorem plus_norm (l l' : RealTag A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    NormLe (Matrix.fromCols (l.t J) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l.norm
  obtain ⟨c', hc'⟩ := l'.norm
  refine ⟨max c c', ?_⟩
  filter_upwards [hc, hc', σ.eventually_pos] with J h h' pos k i
  cases i with
  | inl i => exact (h k i).trans (by gcongr; exact le_max_left _ _)
  | inr i => exact (h' k i).trans (by gcongr; exact le_max_right _ _)

theorem meet_norm (l l' : RealTag A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    NormLe (Matrix.fromCols (0 : Matrix Unit (Fin (l.m J)) ℚ) (l'.t J)) (Real.exp (c * σ.u J)) := by
  refine l'.norm.imp fun c hc => hc.mono fun J h k i => ?_
  cases i with
  | inl i => simpa using (Real.exp_pos _).le
  | inr i => exact h k i

def plus (l l' : RealTag A σ) : RealTag A σ :=
  of (fun J => subDirectSum (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J => word_osum_of_word (l.word J) (l'.word J)) (plus_rank l l') (plus_norm l l')

def meetSub (l l' : RealTag A σ) (J : ℕ) : A.M.Sub (Fin (l.m J) ⊕ Fin (l'.m J)) :=
  subDirectSum (l.S J) (l'.S J) ⊓ PP.Sub.comap (Matrix.fromCols (l.t J) (l'.t J)) ⊥

theorem mem_meetSub {l l' : RealTag A σ} {J : ℕ} {x} : x ∈ (meetSub l l' J).1 ↔
    (x ∘ .inl ∈ (l.S J).1 ∧ x ∘ .inr ∈ (l'.S J).1) ∧
      AbcFoundations.act A.M.W (l.t J) (x ∘ .inl) + AbcFoundations.act A.M.W (l'.t J) (x ∘ .inr) = 0 := by
  rw [meetSub, PP.Sub.mem_inf, PP.Sub.mem_comap, PP.Sub.mem_bot, act_fromCols]
  rfl

theorem word_meetSub (l l' : RealTag A σ) (J : ℕ) : A.Word (meetSub l l' J) :=
  word_inf (word_osum_of_word (l.word J) (l'.word J)) (word_comap _ word_bot)

def meet (l l' : RealTag A σ) : RealTag A σ :=
  of (meetSub l l') (fun J => Matrix.fromCols 0 (l'.t J)) (word_meetSub l l') (plus_rank l l') (meet_norm l l')

theorem le_plus_left (l l' : RealTag A σ) : l ≤ plus l l' :=
  le_of_iff.2 ⟨_, (small_selection fun _ => id).fromRows small_zero, .of_forall fun J x hx => by
    rw [act_fromRows, act_sel_apply_eq_comp, act_zero, act_fromCols]
    exact ⟨⟨hx, (l'.S J).1.zero_mem⟩, by simp [← Pi.zero_def]⟩⟩

theorem le_plus_right (l l' : RealTag A σ) : l' ≤ plus l l' :=
  le_of_iff.2 ⟨_, small_zero.fromRows (small_selection fun _ => id), .of_forall fun J x hx => by
    rw [act_fromRows, act_sel_apply_eq_comp, act_zero, act_fromCols]
    exact ⟨⟨(l.S J).1.zero_mem, hx⟩, by simp [← Pi.zero_def]⟩⟩

theorem meet_le_left (l l' : RealTag A σ) : meet l l' ≤ l :=
  of_le_iff.2 ⟨_, (small_selection fun _ => .inl).neg, .of_forall fun J x hx => by
    rw [act_neg, act_sel_apply_eq_comp, act_fromCols, act_zero, zero_add, map_neg]
    exact ⟨(l.S J).1.neg_mem (mem_meetSub.1 hx).1.1, eq_neg_of_add_eq_zero_right (mem_meetSub.1 hx).2⟩⟩

theorem meet_le_right (l l' : RealTag A σ) : meet l l' ≤ l' :=
  of_le_iff.2 ⟨_, small_selection fun _ => .inr, .of_forall fun J x hx => by
    rw [act_sel_apply_eq_comp, act_fromCols, act_zero, zero_add]
    exact ⟨(mem_meetSub.1 hx).1.2, rfl⟩⟩

theorem IsBoundedBelowTag.mono {l l' : RealTag A σ} (h : l.IsBoundedBelowTag) (le : l ≤ l') : l'.IsBoundedBelowTag :=
  h.imp fun _ hφ => hφ.trans le

theorem floored_o : (o : RealTag A σ).IsBoundedBelowTag := ⟨0, by rw [neg_zero]; exact sh_zero o⟩

theorem sh_mono_left (l : RealTag A σ) {ϑ ϑ' : ℝ} (h : ϑ ≤ ϑ') : sh ϑ l ≤ sh ϑ' l :=
  (le_sh (ϑ' - ϑ) (sub_nonneg.2 h) _).trans (by simpa using (sh_add ϑ (ϑ' - ϑ) l).1)

theorem IsBoundedBelowTag.meet {l l' : RealTag A σ} (h : l.IsBoundedBelowTag) (h' : l'.IsBoundedBelowTag) : (meet l l').IsBoundedBelowTag := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨g, hg, e⟩ := floor_le_iff.1 ((sh_mono_left o (neg_le_neg (le_max_left φ φ'))).trans hφ)
  obtain ⟨g', hg', e'⟩ := floor_le_iff.1 ((sh_mono_left o (neg_le_neg (le_max_right φ φ'))).trans hφ')
  refine ⟨max φ φ', floor_le_of_iff.2 ⟨_, hg.neg.fromRows hg', ?_⟩⟩
  filter_upwards [e, e'] with J e e' x hx
  rw [act_fromRows, act_neg, mem_meetSub, act_fromCols, act_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
    map_neg, ← (e x hx).2, ← (e' x hx).2]
  exact ⟨⟨⟨(l.S J).1.neg_mem (e x hx).1, (e' x hx).1⟩, neg_add_cancel _⟩, (e' x hx).2⟩

theorem ratVolume_meetSub (d : Degree A) {ι ι' : Type} [Fintype ι] [Fintype ι'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.Word S) (hS' : A.Word S') {t : Matrix Unit ι ℚ} (t' : Matrix Unit ι' ℚ)
    (ht : (S.map t : A.M.Sub Unit) = ⊤) :
    d.ratVolume (subDirectSum S S' ⊓ PP.Sub.comap (Matrix.fromCols t t') ⊥) (Matrix.fromCols 0 t') =
      d.ratVolume S t + d.ratVolume S' t' - d.ratVolume (subDirectSum S S') (Matrix.fromCols t t') := by
  classical
  set K : A.M.Sub (ι ⊕ ι') := subDirectSum S S' ⊓ PP.Sub.comap (Matrix.fromCols t t') ⊥ with hK
  set pr : Matrix ι' (ι ⊕ ι') ℚ := Matrix.fromCols 0 1 with hpr
  have act_pairGenerator : ∀ x, AbcFoundations.act A.M.W pr x = fun k => x (.inr k) := fun x => by
    rw [act_fromCols, act_zero, act_one, zero_add]
  have wK : A.Word K := word_inf (word_osum_of_word hS hS') (word_comap _ word_bot)
  have mul : t' * pr = Matrix.fromCols 0 t' := by simp [hpr, Matrix.mul_fromCols]
  have onto : (K.map pr : A.M.Sub ι') = S' := by
    refine PP.Sub.ext fun y => ⟨fun ⟨x, hx, e⟩ => ?_, fun hy => ?_⟩
    · rw [← e, act_pairGenerator]
      exact hx.1.2
    · obtain ⟨x, hx, e⟩ : -AbcFoundations.act A.M.W t' y ∈ (S.map t).1 := ht ▸ PP.Sub.mem_top _
      refine ⟨Sum.elim x y, ⟨⟨hx, hy⟩, PP.Sub.mem_comap.2 (PP.Sub.mem_bot.2 ?_)⟩, act_pairGenerator _⟩
      rw [act_fromCols]
      exact add_eq_zero_iff_eq_neg.2 e
  have ker : K ⊓ PP.Sub.comap (t' * pr) ⊥ = subDirectSum (S ⊓ PP.Sub.comap t ⊥) (S' ⊓ PP.Sub.comap t' ⊥) := by
    refine PP.Sub.ext fun x => ?_
    simp only [hK, PP.Sub.mem_inf, PP.Sub.mem_oplus, PP.Sub.mem_comap, PP.Sub.mem_bot, act_fromCols, act_mul, act_pairGenerator]
    exact ⟨fun ⟨⟨h, e⟩, e'⟩ => ⟨⟨h.1, by simpa [e'] using e⟩, h.2, e'⟩,
      fun ⟨h, h'⟩ => ⟨⟨⟨h.1, h'.1⟩, by rw [h.2, h'.2, add_zero]⟩, h'.2⟩⟩
  have zero : ∀ {X : A.M.Sub ι} {X' : A.M.Sub ι'}, A.Word X → A.Word X' → d.ratVolume (subDirectSum X X') pr = 0 := by
    intro X X' hX hX'
    have := d.ratVolume_fromCols_eq_sub_snd hX hX' (0 : Matrix Unit ι ℚ) 0 (by simp)
    rw [Matrix.fromCols_zero, d.ratVolume_eq_zero hX (by simp), d.ratVolume_eq_zero (word_osum_of_word hX hX') (by simp),
      PP.Sub.comap_zero, inf_top_eq] at this
    linarith
  have h₁ := d.ratVolume_fromCols_eq_sub_snd hS hS' t t' (ht ▸ le_top)
  have h₂ := d.ratVolume_mul wK t' pr
  rw [ker, zero (word_inf hS (word_comap _ word_bot)) (word_inf hS' (word_comap _ word_bot)), onto, mul] at h₂
  linarith

variable {d : Degree A} (R : (sys d σ).Real)

theorem U_plus (l l' : RealTag A σ) : R.U (plus l l') = R.U l ⊔ R.U l' := by
  have le : R.U l ⊔ R.U l' ≤ R.U (plus l l') := sup_le (R.mono (le_plus_left l l')) (R.mono (le_plus_right l l'))
  have mem := (R.C.C Unit).supClosed (R.mem l) (R.mem l')
  refine le_antisymm (Closed.le_of_le_window (R.mem _) mem fun φ => ?_) le
  refine le_sup_left.trans (ge_of_eq (b := R.C.win φ (R.U (plus l l'))) ?_)
  have vol : _ = R.C.toNormSys.vol (R.C.win φ (R.U (plus l l'))) :=
    tendsto_nhds_unique (tendsto_vol_window_sup R φ l l') (tendsto_vol_window_of R φ)
  exact congrArg Subtype.val (ValLat.eq_of_le_of_val_le (L := R.C.L Unit)
    (a := ⟨_, R.C.window_mem φ _ mem⟩) (b := ⟨_, R.C.window_mem φ _ (R.mem _)⟩) (sup_le_sup_right le _) vol.ge)

theorem U_meet {l l' : RealTag A σ} (h : l.IsBoundedBelowTag) (h' : l'.IsBoundedBelowTag) : R.U (meet l l') = R.U l ⊓ R.U l' := by
  have le : R.U (meet l l') ≤ R.U l ⊓ R.U l' := le_inf (R.mono (meet_le_left l l')) (R.mono (meet_le_right l l'))
  obtain ⟨mem, -, lim⟩ := h.U R
  obtain ⟨mem', -, lim'⟩ := h'.U R
  obtain ⟨-, -, limp⟩ := (h.mono (le_plus_left l l')).U R
  obtain ⟨memm, -, limm⟩ := (h.meet h').U R
  have vol := tendsto_nhds_unique limm (((lim.add lim').sub limp).congr' ?_)
  · have modular := NormSys.vol_modular (⟨_, mem⟩ : R.C.L Unit) ⟨_, mem'⟩
    rw [U_plus] at vol
    refine congrArg Subtype.val (ValLat.eq_of_le_of_val_le (L := R.C.L Unit)
      (a := ⟨_, memm⟩) (b := ⟨_, mem⟩ ⊓ ⟨_, mem'⟩) le ?_)
    exact (eq_sub_of_add_eq' modular).le.trans vol.ge
  · filter_upwards [h.map_eq_top] with J hJ
    rw [meet, plus, ratVolume_of, ratVolume_of, meetSub, ratVolume_meetSub d (l.word J) (l'.word J) _ hJ, sub_div, add_div]

theorem mv_mono (g : ℕ → GG Name) {l l' : RealTag A σ} (h : l ≤ l') : mv g l ≤ mv g l' := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k, hk, e.mono fun J hJ => ⟨?_, ?_⟩⟩
  · exact ((A.act.hom (g J)).app_map _ _).ge.trans ((A.act.hom (g J)).mono hJ.1)
  · refine ((A.act.hom (g J)).mono hJ.2).trans_eq ?_
    rw [PP.Hom.app_comap, PP.Hom.app_bot]
    rfl

theorem mv_sub (g : ℕ → GG Name) {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Word (S J)) :
    (mv g (sub S h) : RealTag A σ) = sub (fun J => (A.act.hom (g J)).app Unit (S J)) fun J => word_act _ (h J) := by
  simp only [mv, sub, of]
  congr
  exact funext fun J => (A.act.hom (g J)).app_map _ _

theorem mv_o (g : ℕ → GG Name) : (mv g o : RealTag A σ) = o := by
  rw [o, mv_sub]
  simp only [PP.Hom.app_top]

end RealTag
end AbcFoundations
