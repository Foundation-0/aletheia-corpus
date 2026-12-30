module

public import AbcConjecture.Foundations.Places.VolumeMonotonicity
public import AbcConjecture.Foundations.Places.Tags
public import AbcConjecture.Foundations.Places.Real.Tags.Scale
import AbcConjecture.Foundations.Places.Real.Tags.Truncations

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard

theorem Npow_pos (u ϑ : ℝ) : 0 < Npow u ϑ := RealTags.npow_pos u ϑ
theorem abs_log_Npow {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (Npow u ϑ) - ϑ * u| ≤ Real.log 2 :=
  RealTags.abs_log_npow hu ϑ

structure RealTag (A : Arith) (σ : RScale) where
  m : ℕ → ℕ
  S : ∀ J, A.M.Sub (Fin (m J))
  t : ∀ J, Matrix Unit (Fin (m J)) ℚ
  word : ∀ J, A.Word (S J)
  rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
  norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), NormLe (t J) (Real.exp (c * σ.u J))

namespace RealTag
open Arith RealTags
variable {A : Arith} {σ : RScale}

def RealTagLe (l' l : RealTag A σ) : Prop := ∃ g : ∀ J, Matrix (Fin (l.m J)) (Fin (l'.m J)) ℚ,
  (∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), NormLe (g J) (Real.exp (ε * σ.u J))) ∧
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l'.S J).map (g J) : A.M.Sub _) ≤ l.S J ∧
    l'.S J ≤ PP.Sub.comap (l'.t J - l.t J * g J) ⊥

private theorem card_isCubeRootBounded (l : RealTag A σ) : RealTags.IsCubeRootBounded σ fun J => Fintype.card (Fin (l.m J)) := by
  simpa only [Fintype.card_fin, RealTags.IsCubeRootBounded] using l.rank
private abbrev sp (l : RealTag A σ) : Sp A σ := ⟨fun J => Fin (l.m J), l.S, l.word, l.card_isCubeRootBounded⟩
private theorem le_iff_bel_zero {l' l : RealTag A σ} : RealTagLe l' l ↔ LeAtRate 0 l'.sp l'.t l.sp l.t := by
  refine exists_congr fun g => and_congr (by simp only [Grow, zero_add]) (eventually_congr (.of_forall fun J => ?_))
  rw [PP.Sub.map_le_iff]
  simp only [PP.Sub.le_iff_mem, PP.Sub.mem_comap, PP.Sub.mem_bot, act_sub, act_mul, sub_eq_zero]
  exact ⟨fun h x hx => ⟨h.1 x hx, h.2 x hx⟩, fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩⟩
private theorem exists_grow (l : RealTag A σ) : ∃ c, Grow σ c l.t := l.norm.imp fun _ => grow_of_norm

theorem RealTagLe.refl (l : RealTag A σ) : RealTagLe l l := le_iff_bel_zero.2 (.refl _ _)
theorem RealTagLe.trans {l₁ l₂ l₃ : RealTag A σ} (h : RealTagLe l₁ l₂) (h' : RealTagLe l₂ l₃) : RealTagLe l₁ l₃ :=
  le_iff_bel_zero.2 ((le_iff_bel_zero.1 h).trans (le_iff_bel_zero.1 h'))
instance : Preorder (RealTag A σ) where
  le := RealTagLe
  le_refl := RealTagLe.refl
  le_trans _ _ _ := RealTagLe.trans

theorem of_norm {ι : ℕ → Type} [∀ J, Fintype (ι J)] {t : ∀ J, Matrix Unit (ι J) ℚ}
    (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), NormLe (t J) (Real.exp (c * σ.u J))) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
      NormLe ((t J).submatrix id (Fintype.equivFin (ι J)).symm) (Real.exp (c * σ.u J)) :=
  h.imp fun _ hc => hc.mono fun _ hJ k _ => hJ k _
def of {ι : ℕ → Type} [∀ J, Fintype (ι J)] (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (word : ∀ J, A.Word (S J))
    (rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card (ι J) : ℝ) ^ 3 ≤ c * σ.u J)
    (norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), NormLe (t J) (Real.exp (c * σ.u J))) : RealTag A σ :=
  ⟨fun J => Fintype.card (ι J), fun J => perm (Fintype.equivFin (ι J)) (S J),
    fun J => (t J).submatrix id (Fintype.equivFin (ι J)).symm, fun J => word_map _ (word J), rank, of_norm norm⟩

theorem unit_rank (σ : RScale) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J := isCubeRootBounded_const σ _
theorem unit_norm (σ : RScale) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    NormLe (1 : Matrix Unit Unit ℚ) (Real.exp (c * σ.u J)) := ⟨0, .of_forall fun _ _ _ => by simp⟩
def sub (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.Word (S J)) : RealTag A σ :=
  of (ι := fun _ => Unit) S (fun _ => 1) h (unit_rank σ) (unit_norm σ)
def o : RealTag A σ := sub (fun _ => ⊤) fun _ => word_top

theorem sh_norm (ϑ : ℝ) (l : RealTag A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    NormLe (Npow (σ.u J) ϑ • l.t J) (Real.exp (c * σ.u J)) :=
  let ⟨_, h⟩ := l.exists_grow
  ⟨_, h.smul (hasScalarGrowth_npow σ ϑ) 1 one_pos⟩
def sh (ϑ : ℝ) (l : RealTag A σ) : RealTag A σ :=
  ⟨l.m, l.S, fun J => Npow (σ.u J) ϑ • l.t J, l.word, l.rank, sh_norm ϑ l⟩
def mv (g : ℕ → GG Name) (l : RealTag A σ) : RealTag A σ :=
  ⟨l.m, fun J => (A.act.hom (g J)).app _ (l.S J), l.t, fun J => word_act _ (l.word J), l.rank, l.norm⟩
def IsBoundedBelowTag (l : RealTag A σ) : Prop := ∃ φ, sh (-φ) o ≤ l

private theorem shift_o_le_floor (φ : ℝ) :
    LeAtRate 0 (sh (-φ) (o : RealTag A σ)).sp (sh (-φ) o).t (Sp.top A σ Unit) (flo σ Unit φ) :=
  .bel_zero_of_selection (fun _ => Fintype.equivFin Unit) fun J x _ => ⟨PP.Sub.mem_top _, by
    rw [act_floor₂]
    exact (act_smul _ _ x).trans (congrArg _ ((act_submatrix _ _ _ x).trans (act_one _)))⟩
private theorem le_sh_o (φ : ℝ) :
    LeAtRate 0 (Sp.top A σ Unit) (flo σ Unit φ) (sh (-φ) (o : RealTag A σ)).sp (sh (-φ) o).t :=
  .bel_zero_of_selection (fun _ => (Fintype.equivFin Unit).symm) fun J x _ =>
    ⟨⟨x, PP.Sub.mem_top _, act_pick (R := ℚ) (Fintype.equivFin Unit).symm _
      (fun k => ite_eq_left (Equiv.apply_symm_apply _ k)) (fun _ _ h => (h rfl).elim) x⟩, by
      rw [act_floor₂]
      refine ((act_smul _ _ _).trans (congrArg _ ((act_submatrix _ _ _ _).trans ?_))).symm
      exact act_one (R := ℚ) x⟩

section Family
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]
open Classical in
def famSub (ρ : Type) [Fintype ρ] (l : κ → RealTag A σ) (J : ℕ) : A.M.Sub ((Σ i, Fin ((l i).m J)) ⊕ ρ) :=
  subDirectSum (⨅ i, ((l i).S J).comap fun (a : Fin ((l i).m J)) (p : Σ i, Fin ((l i).m J)) =>
    if p = ⟨i, a⟩ then (1 : ℚ) else 0) ⊤
open Classical in
def famMat (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → RealTag A σ) (J : ℕ) :
    Matrix ρ ((Σ i, Fin ((l i).m J)) ⊕ ρ) ℚ :=
  Matrix.fromCols (fun j p => v j p.1 * (l p.1).t J () p.2) (Npow (σ.u J) (-φ) • 1)
variable (d : Degree A)
def r (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → RealTag A σ) : ℝ :=
  Fintype.card ρ * φ + ulim σ.𝒰 fun J => d.ratVolume (famSub ρ l J) (famMat φ v l J) / σ.u J
theorem word_famSub (l : κ → RealTag A σ) (J : ℕ) : A.Word (famSub ρ l J) :=
  word_osum_of_word (word_iInf fun i => word_comap _ ((l i).word J)) word_top

private abbrev windowVolume (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → RealTag A σ) : ℕ → ℝ :=
  vol d (windowSpace ρ fun i => (l i).sp) (win φ v fun i => (l i).t)
private theorem ratVolume_eq_windowVolume (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → RealTag A σ) (J : ℕ) :
    d.ratVolume (famSub ρ l J) (famMat φ v l J) = windowVolume d φ v l J := by
  have : famSub ρ l J = (windowSpace ρ fun i => (l i).sp).S J := by
    refine congrArg (subDirectSum · ⊤) (iInf_congr fun i => congrArg (PP.Sub.comap · _) ?_)
    ext a p
    simp [sel]
  rw [this]
  rfl
private theorem tendsto_wvol_div (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → RealTag A σ) :
    Tendsto (fun J => windowVolume d φ v l J / σ.u J) σ.𝒰 (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  choose c hc using fun i => (l i).exists_grow
  obtain ⟨C, hC⟩ := Finite.bddAbove_range c
  simp only [r, add_sub_cancel_left, ratVolume_eq_windowVolume]
  exact tendsto_vol d (bel_floor_window φ v) (bel_window_floor (c := max C (-φ)) v
    (fun i => (hc i).mono ((hC ⟨i, rfl⟩).trans (le_max_left _ _))) (neg_le.1 (le_max_right _ _)))
private theorem r_le {κ' : Type} [Fintype κ'] {a φ φ' : ℝ} {v : Matrix ρ κ ℤ} {l : κ → RealTag A σ}
    {v' : Matrix ρ κ' ℤ} {l' : κ' → RealTag A σ} (h : LeAtRate a (windowSpace ρ fun i => (l' i).sp) (win φ' v' fun i => (l' i).t)
      (windowSpace ρ fun i => (l i).sp) (win φ v fun i => (l i).t)) :
    r d φ' v' l' ≤ r d φ v l + Fintype.card ρ * (φ' - φ + a) := by
  linarith [h.le_of_tendsto d (full_window φ' v') (tendsto_wvol_div d φ' v' l') (tendsto_wvol_div d φ v l)]

theorem tendsto_r (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → RealTag A σ) :
    Tendsto (fun J => d.ratVolume (famSub ρ l J) (famMat φ v l J) / σ.u J) σ.𝒰
      (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  simpa only [ratVolume_eq_windowVolume] using tendsto_wvol_div d φ v l
theorem r_mv (g : ℕ → GG Name) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → RealTag A σ) :
    r d φ v (fun i => mv g (l i)) = r d φ v l := by
  have sub : ∀ J, famSub ρ (fun i => mv g (l i)) J = (A.act.hom (g J)).app _ (famSub ρ l J) := fun J => by
    rw [famSub, famSub, PP.Hom.app_oplus, PP.Hom.app_top, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
    refine congrArg (subDirectSum · ⊤) (((A.act.hom (g J)).app_finsetInf _ _).trans ?_).symm
    exact Finset.inf_congr rfl fun i _ => (A.act.hom (g J)).app_comap _ _
  refine congrArg (_ + ulim σ.𝒰 ·) (funext fun J => congrArg (· / _) ?_)
  rw [sub]
  exact d.ratVolume_act (g J) (word_famSub l J) _
end Family

theorem tendsto_mul_margin_div {m : ℕ → ℕ} (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J) :
    Tendsto (fun J => m J * mg (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine tendsto_of_leUpToLittleO_antisymm (f := fun _ => 0) (fun ε hε => ?_) (IsCubeRootBounded.mul_margin_leUpToLittleO_zero h) (by simp)
  filter_upwards [ev_const_le σ 0 hε] with J hJ using add_nonneg (mul_nonneg (Nat.cast_nonneg _) (margin_nonneg₂ _)) hJ

private theorem bel_sh_self (ϑ : ℝ) (l : RealTag A σ) : LeAtRate ϑ (sh ϑ l).sp (sh ϑ l).t l.sp l.t :=
  .of_smul (X := l.sp) (hasScalarGrowth_npow σ ϑ) fun _ => rfl
private theorem below_shift₂ (ϑ : ℝ) (l : RealTag A σ) : LeAtRate (-ϑ) l.sp l.t (sh ϑ l).sp (sh ϑ l).t :=
  .of_smul (X := l.sp) (hasScalarGrowth_npow_inv σ ϑ) fun _ => (inv_smul_smul₀ (Npow_pos _ _).ne' _).symm

variable (d : Degree A)
theorem sh_mono (ϑ : ℝ) : Monotone (sh ϑ : RealTag A σ → RealTag A σ) :=
  fun _ _ h => le_iff_bel_zero.2 ((le_iff_bel_zero.1 h).smul _)
theorem sh_add (ϑ ϑ' : ℝ) (l : RealTag A σ) : sh ϑ' (sh ϑ l) ≤ sh (ϑ + ϑ') l ∧ sh (ϑ + ϑ') l ≤ sh ϑ' (sh ϑ l) :=
  ⟨le_iff_bel_zero.2 ((((bel_sh_self ϑ' _).trans' (bel_sh_self ϑ l)).trans' (below_shift₂ (ϑ + ϑ') l)).mono (by linarith)),
    le_iff_bel_zero.2 ((((bel_sh_self (ϑ + ϑ') l).trans' (below_shift₂ ϑ l)).trans' (below_shift₂ ϑ' _)).mono (by linarith))⟩
theorem sh_zero (l : RealTag A σ) : sh 0 l ≤ l := le_iff_bel_zero.2 (bel_sh_self 0 l)
theorem le_sh (ϑ : ℝ) (h : 0 ≤ ϑ) (l : RealTag A σ) : l ≤ sh ϑ l := le_iff_bel_zero.2 ((below_shift₂ ϑ l).mono (neg_nonpos.2 h))

private theorem r_eq_zero {φ : ℝ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l : κ → RealTag A σ}
    (h : ∀ i, Grow σ (-φ) (l i).t) : r d φ v l = 0 := by
  have lim := tendsto_wvol_div d φ v l
  have h₁ := (bel_floor_window φ v).le_of_tendsto d (full_floor φ) (tendsto_vol_floor₂ d φ) lim
  have h₂ := (bel_window_floor (X := fun i => (l i).sp) v h (neg_neg φ).le).le_of_tendsto d (full_window φ v) lim
    (tendsto_vol_floor₂ d _)
  linarith
theorem r_empty (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → RealTag A σ) :
    r d φ v l = 0 := r_eq_zero d v isEmptyElim
theorem r_window (φ φ' : ℝ) (h : φ ≤ φ') {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (l : κ → RealTag A σ) : r d φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => sh (-φ) o) =
      r d φ v l + Fintype.card ρ * (φ' - φ) := by
  obtain ⟨h₁, h₂⟩ := bel_window_fromCols (X := fun i => (Sum.elim l (fun _ => sh (-φ) o) i).sp)
    (t := fun i => (Sum.elim l (fun _ => sh (-φ) o) i).t) h v (fun _ => shift_o_le_floor φ) fun _ => le_sh_o φ
  linarith [r_le d (l := l) h₁, r_le d (l' := l) h₂]
theorem r_shift (φ ϑ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → RealTag A σ) :
    r d (φ - ϑ) v (fun i => sh ϑ (l i)) = r d φ v l := by
  classical
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → i = i' :=
    fun h => by_contra fun ne => h (Matrix.one_apply_ne ne)
  have h₁ := r_le d (l := l) (l' := fun i => sh ϑ (l i)) (bel_window_mul (a := ϑ) (φ := φ) (φ' := φ - ϑ) v 1
    (fun i i' h => by obtain rfl := diag h; exact bel_sh_self ϑ (l i)) (by linarith))
  have h₂ := r_le d (l := fun i => sh ϑ (l i)) (l' := l) (bel_window_mul (a := -ϑ) (φ := φ - ϑ) (φ' := φ) v 1
    (fun i i' h => by obtain rfl := diag h; exact below_shift₂ ϑ (l i)) (by linarith))
  rw [Matrix.mul_one] at h₁ h₂
  linarith
theorem r_fromBlocks (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → RealTag A σ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → RealTag A σ) :
    r d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r d φ v l + r d φ v' l' := by
  have add : ∀ J, windowVolume d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') J = windowVolume d φ v l J + windowVolume d φ v' l' J := by
    intro J
    refine (vol_window_fromBlocks d _ φ v 0 v' J).trans (.trans (congrArg (d.ratVolume _) ?_)
      (d.volQ_osum_fromBlocks (Sp.word _ J) (Sp.word _ J) _ _))
    refine congrArg (Matrix.fromBlocks _ · 0 _) ?_
    ext j (p | k)
    exacts [mul_eq_zero_of_left Int.cast_zero _, rfl]
  have lim := tendsto_wvol_div d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l')
  simp only [add, add_div, Fintype.card_sum, Nat.cast_add] at lim
  linarith [tendsto_nhds_unique lim ((tendsto_wvol_div d φ v l).add (tendsto_wvol_div d φ v' l'))]
theorem r_mul_right (φ : ℝ) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) (l : κ → RealTag A σ)
    (q : Matrix κ κ' ℤ) (l' : κ' → RealTag A σ) (h : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) :
    r d φ (v * q) l' ≤ r d φ v l := by
  simpa using r_le d (bel_window_mul (φ := φ) (φ' := φ) v q (fun i i' hq => le_iff_bel_zero.1 (h i i' hq)) (sub_self φ).le)
theorem r_triangular (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → RealTag A σ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → RealTag A σ) :
    r d φ v l + r d φ v' l' ≤ r d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l') := by
  have tri : LeUpToLittleO σ (fun J => windowVolume d φ v l J + windowVolume d φ v' l' J)
      (windowVolume d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')) := by
    rw [windowVolume, windowVolume, windowVolume, funext (vol_window_fromBlocks d _ φ v w v')]
    exact leUpToLittleO_vol_fromBlocks d _ (full_window φ v) (full_window φ v')
  have := tri.le_of_tendsto (by simpa only [add_div] using (tendsto_wvol_div d φ v l).add (tendsto_wvol_div d φ v' l'))
    (tendsto_wvol_div d φ _ _)
  rw [Fintype.card_sum, Nat.cast_add] at this
  linarith
theorem r_mul_left (φ : ℝ) {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ)
    (l : κ → RealTag A σ) : r d φ (p * v) l ≤ r d φ v l := by
  classical
  let none : Empty → RealTag A σ := Empty.elim
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → l i' ≤ l i :=
    fun h => (by_contra fun ne => h (Matrix.one_apply_ne ne) : _ = _) ▸ le_rfl
  have h₁ := r_triangular d φ (0 : Matrix ρ Empty ℤ) none v (p * v) l
  have h₂ := r_mul_right d φ (Matrix.fromRows v (p * v)) l (Matrix.fromCols (0 : Matrix κ Empty ℤ) 1) (Sum.elim none l)
    (by rintro i (⟨⟨⟩⟩ | i') h; exact diag h)
  have h₃ := (ole_vol_window_mul_of_det d φ (p := Matrix.fromBlocks 1 0 p 1) (p' := Matrix.fromBlocks 1 0 (-p) 1)
    (by simp [Matrix.fromBlocks_multiply]) (by simp) (Matrix.fromRows v 0)).le_of_tendsto
    (tendsto_wvol_div d φ _ l) (tendsto_wvol_div d φ _ l)
  have h₄ := r_mul_right d φ (Matrix.fromBlocks v 0 0 (0 : Matrix ρ' Empty ℤ)) (Sum.elim l none)
    (Matrix.fromRows 1 (0 : Matrix Empty κ ℤ)) l (by rintro (i | ⟨⟨⟩⟩) i' h; exact diag h)
  have h₅ := r_fromBlocks d φ v l (0 : Matrix ρ' Empty ℤ) none
  rw [r_empty d φ _ none] at h₁ h₅
  simp only [Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_one,
    Matrix.one_mul, add_zero] at h₂ h₃ h₄
  linarith
theorem r_tendsto_zero (l : RealTag A σ) :
    Tendsto (fun φ => r d φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l) atBot (𝓝 0) := by
  obtain ⟨c, hc⟩ := l.exists_grow
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (-c)] with φ hφ using (r_eq_zero d _ fun _ => hc.mono (le_neg.1 hφ)).symm

def sys (σ : RScale) : TagSys (RealTag A σ) where
  o := o
  sh := sh
  sh_mono := sh_mono
  sh_add := sh_add
  sh_zero := sh_zero
  le_sh := le_sh
  r φ := fun v l => r d φ v l
  r_empty := r_empty d
  r_window := r_window d
  r_shift := r_shift d
  r_fromBlocks := r_fromBlocks d
  r_mul_right := r_mul_right d
  r_mul_left := r_mul_left d
  r_triangular := r_triangular d
  r_tendsto_zero := r_tendsto_zero d

variable {d} (R : (sys d σ).Real)
theorem exists_act : ∃ a : R.C.Act (ℕ → GG Name), ∀ g l, a.app g (R.U l) = R.U (mv g l) := by
  refine R.exists_act mv (fun l => .of_eq ?_) (fun g h l => .of_eq ?_) (fun g => .of_eq ?_) (fun _ _ _ => .rfl)
    fun g φ => r_mv d g φ
  · simp only [mv, Pi.one_apply, A.act.one]
  · simp only [mv, Pi.mul_apply, A.act.mul]
    rfl
  · simp only [sys, mv, o, sub, of]
    congr
    exact funext fun J => ((A.act.hom (g J)).app_map _ _).trans (congrArg _ (A.act.hom (g J)).app_top)
private theorem IsBoundedBelowTag.exists_floor_le {l : RealTag A σ} (h : l.IsBoundedBelowTag) :
    ∃ φ, sh (-φ) o ≤ l ∧ LeAtRate 0 (Sp.top A σ Unit) (flo σ Unit φ) l.sp l.t :=
  h.imp fun φ hφ => ⟨hφ, (le_sh_o φ).trans (le_iff_bel_zero.1 hφ)⟩
theorem IsBoundedBelowTag.map_eq_top {l : RealTag A σ} (h : l.IsBoundedBelowTag) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤ :=
  let ⟨φ, _, hφ⟩ := h.exists_floor_le
  hφ.full (full_floor φ)
theorem IsBoundedBelowTag.U {l : RealTag A σ} (h : l.IsBoundedBelowTag) : R.U l ∈ R.C.L Unit ∧
    (∃ φ, R.C.pw φ R.C.o ≤ R.U l ∧ R.U l ≤ R.C.pw (-φ) R.C.o) ∧
    Tendsto (fun J => d.ratVolume (l.S J) (l.t J) / σ.u J) σ.𝒰 (𝓝 (R.C.toNormSys.vol (R.U l))) := by
  obtain ⟨φ, hφ, floor⟩ := h.exists_floor_le
  obtain ⟨c, hc⟩ := l.exists_grow
  have oC : R.C.o ∈ R.C.C Unit := R.U_o ▸ R.mem _
  have U_floor : ∀ ψ, R.U (sh (-ψ) o) = R.C.pw ψ R.C.o := fun ψ => by
    rw [← R.U_o]
    exact (R.U_sh (-ψ) o).trans (by rw [neg_neg]; rfl)
  have low : R.C.pw φ R.C.o ≤ R.U l := U_floor φ ▸ R.mono hφ
  have high : R.U l ≤ R.C.pw (-c) R.C.o :=
    U_floor (-c) ▸ R.mono (le_iff_bel_zero.2 ((hc.leAtRate_floor_of_grow (X := l.sp)).trans (le_sh_o (-c))))
  have window_eq_shift_o : R.C.win φ (R.U l) = R.U l := by rwa [Closed.win, Closed.pow_unit, sup_eq_left]
  refine ⟨window_eq_shift_o ▸ R.C.window_mem φ _ (R.mem l), ⟨max φ c, (Closed.uniformizerPow_anti (le_max_left _ _) oC).trans low,
    high.trans (Closed.uniformizerPow_anti (neg_le_neg (le_max_right _ _)) oC)⟩, ?_⟩
  let v : Matrix Unit Unit ℤ := 1
  have span : PP.Sub.span v (fun _ => R.U l) = R.U l := by
    rw [PP.Sub.span, Finset.univ_unique, Finset.sup_singleton]
    exact PP.Sub.map_one (R.U l)
  have one : ∀ J, tens (X := l.sp) (v · ()) l.t J = l.t J := fun J => by
    ext
    simp [tens, v]
  have up := (LeAtRate.of_eq fun J => (one J).symm).trans
    (bel_tensor_window (X := fun _ => l.sp) (t := fun _ => l.t) φ v ())
  have down := leAtRate_windowSpace (X := fun _ => l.sp) (t := fun _ => l.t) (v := v) (fun _ => .of_eq one) floor
  rw [← window_eq_shift_o, ← span, R.value]
  exact tendsto_of_leUpToLittleO_antisymm (down.vol_leUpToLittleO_of_leAtRate_zero d (full_window φ v)) (up.vol_leUpToLittleO_of_leAtRate_zero d (floor.full (full_floor φ)))
    (tendsto_wvol_div d φ v fun _ => l)

end RealTag
end AbcFoundations
