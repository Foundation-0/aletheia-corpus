import PCurvature.Hull.Descent.Closure
import PCurvature.Hull.Descent.Field
import PCurvature.Hull.Discs.Sizes
import PCurvature.Hull.Steps.Spans
import GaussianModel.Arakelov.Places.Remainders

noncomputable section

namespace PCurvatureTheory.Hull
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology NumberField GaussianVarieties RankTwoForms.Planes Setting Ground
open GaussianFoundations.Motives (GalQ)
open GaussianVarieties.Pascal (translate)
open GaussianVarieties.Pascal (idem)
open Polynomial Discs

namespace Descent

theorem descent_lemma11 {F : Type} [Field F] (M k l : ℕ) : letI P := (band M k l).map ((↑) : ℤ → F)
    rem M (0 : F) l * P = P ∧ rem M (0 : F) k * P = 0 ∧ rem M (1 : F) (min l M - k) * P = rem M (1 : F) (min l M - k) := by
  have deg j {m : ℕ} (h : min l M ≤ m) : (X ^ k * Discs.power (min l M - k) j : F[X]).degree < m := (degree_lt_iff_coeff_zero ..).2 fun q _ => by
    rw [coeff_X_pow_mul', ite_eq_right_iff]; exact fun _ => (degree_lt_iff_coeff_zero ..).1 (degree_power_lt j) _ (by omega)
  simp only [band_eq, rem_mul_cols fun _ _ => deg _ (min_le_right ..)]
  refine ⟨cols_congr fun _ _ => mod_eq (deg _ (min_le_left ..)) (by simp), cols_congr (g := 0) fun _ _ => mod_eq (by simp) (by simp), ?_⟩
  simp only [rem_eq_cols, X_pow_mul_power, X_pow_mod, add_sub_cancel]

variable [Ground] {M : Width τ} [M.Linear] (𝔉 : Frame matrices M) {k l : τ → ℕ} {s t : ℝ}

local notation "𝐒" => GaussianVarieties.Pascal.step 𝔉.toActs

theorem graph_rem (b : Qbar) (r : M.Ratio k t) : (Entries Adm fun i => rem (M i) b (k i)) ∧ 𝐒 (b, t) = (𝔉.act fun i => rem (M i) b (k i)).ker ∧
    (𝔉.act fun i => rem (M i) b (k i)).graph = idem (𝐒 (none, t)) (𝐒 (b, t)) :=
  and_assoc.1 ⟨GaussianVarieties.Pascal.step_eq_check 𝔉 (some b) r, Arakelov.Places.graph_remainder 𝔉 b r⟩

theorem adm_band : Entries Adm fun i => (band (M i) (k i) (l i)).map (↑) := by
  obtain ⟨⟨c, h⟩, C, short⟩ := And.intro (digits_band (F := ℚ)) (Width.Linear.short (Q := M))
  refine (Steps.Whole.adm (Rat.castHom _) (T := fun i => (band (M i) (k i) (l i)).map (↑)) ⟨|c| * C, short.mono fun i le u v =>
    ⟨by simpa only [one_mul] using (h ..).integral u v, ((h ..).house_le u v).trans ?_⟩⟩).congr (.of_forall fun _ => by ext; simp)
  rw [mul_assoc]; gcongr; exacts [le_abs_self c, mod_cast le]

theorem descent_lemma20 (p : M.Ratio k s) (q : M.Ratio l t) :
    (𝔉.act fun i => (band (M i) (k i) (l i)).map (↑)).graph = idem (𝐒 (none, t) ⊓ 𝐒 (some 0, s)) (𝐒 (some 1, min t 1 - min (min t 1) s)) := by
  have r : M.Ratio (fun i => min (l i) (M i) - k i) _ := ((Tendsto.min q M.ratio_self).sub ((Tendsto.min q M.ratio_self).min p)).congr fun i => by
    beta_reduce; rw [← tsub_min (b := k i), Nat.cast_sub (min_le_left ..)]; simp only [min_div_div_right (M.cast_pos i).le, Nat.cast_min, sub_div]
  have mul b {n t} (r : M.Ratio n t) x := DFunLike.congr_fun (𝔉.act_mul (graph_rem 𝔉 b r).1 (adm_band (k := k) (l := l))).symm x
  have rel {n t} (r : M.Ratio n t) x y := congrArg (·.Rel x y) (graph_rem 𝔉 0 r).2.2
  simp only [Lin.Map.rel_graph, GaussianVarieties.Pascal.rel_idem, Lin.Map.mul_apply] at rel mul
  refine eq_of_le_of_rk_le (fun x m => ?_) ?_
  · rw [Lin.Sub.mem_iff_rel, ← Lin.Map.mem_graph.1 m, GaussianVarieties.Pascal.rel_idem, (graph_rem 𝔉 0 p).2.1, (graph_rem 𝔉 1 r).2.1, Lin.Sub.mem_inf]
    exact ⟨⟨((rel q _ _).mp ((mul 0 q _).trans (by simp only [(descent_lemma11 ..).1]; rfl))).1, by simp [mul 0 p, (descent_lemma11 ..).2.1]⟩, by simp [mul 1 r, (descent_lemma11 ..).2.2]⟩
  have bot : 𝐒 (none, min s t) ⊓ (𝐒 (none, t) ⊓ 𝐒 (some 0, s)) = ⊥ := bot_unique fun x m => by
    simpa using ((rel p 0 x).mpr ⟨GaussianVarieties.Pascal.step_mono 𝔉 (min_le_left ..) m.1, sub_mem (zero_mem _) m.2.2⟩).symm
  have sum := rk_sup_add_inf (𝐒 (none, min s t)) (𝐒 (none, t) ⊓ 𝐒 (some 0, s))
  have le := rk_mono (sup_le (GaussianVarieties.Pascal.step_mono 𝔉 (min_le_right s t)) (inf_le_left (b := 𝐒 (some 0, s))))
  grw [GaussianVarieties.Pascal.idem_eq, rk_map_le, rk_prod, Lin.Map.rk_graph, Nat.card_unique, Nat.cast_one]
  have := M.ratio_nonneg p; have := M.ratio_nonneg q
  simp only [bot, rk_bot, GaussianVarieties.Pascal.rk_step, Option.elim, GaussianVarieties.Pascal.clamp] at sum le ⊢
  clear mul rel r; grind

theorem adm_onLeg {σ : Type} [Fintype σ] [DecidableEq σ] {a : ∀ i, Matrix (Fin (k i)) (Fin (k i)) Qbar} (h : Entries Adm a) (s : σ) :
    Entries Adm fun i => onLeg s (a i) := h.of_entries <| .of_forall fun _ u v => or_iff_not_imp_left.2 fun n =>
  ⟨u s, v s, .symm <| (Fintype.prod_eq_single s fun l ne => by
    simpa [ne, Matrix.one_apply] using Finset.prod_ne_zero_iff.1 n l (Finset.mem_univ _)).trans (by simp)⟩

end Descent

open Descent

variable [Ground] {F : Type} [Field F] [NumberField F] [Algebra F Qbar] {σ κ κ' γ α : Type} [Fintype σ] [DecidableEq σ] (P : Params F γ α)

omit [NumberField F] in
theorem Descends.scalar {x : τ → Qbar} (h : matrices.Size 0 x) : Descends F fun (_ : Board σ) _ => (toMap (number x)).graph := by
  have e (G : Frame matrices (.N τ)) : toMap (number x) = G.act fun i => x i • 1 := by simp [number_eq G h.adm]
  have o (G : Frame matrices (.N τ)) : On G.sites (toMap (number x)).graph := by rw [e G]; exact G.on_act (.scalar h.adm)
  obtain ⟨G, -⟩ := Frame.exists_fresh (.N τ) matrices Set.countable_empty
  obtain ⟨H, d⟩ := Frame.exists_fresh (.N τ) matrices G.finite.countable
  exact const (by rw [e G]; exact Lin.Map.mor_zero_iff.1 (G.mor_act (D := 0) (.scalar h))) (On.mono (On.inter (o G) (o H)) d.inter_eq.le)

omit [NumberField F] in
theorem Descends.op [Finite κ] [Finite κ'] (W : Matrix κ' κ (Word F σ γ α)) : Descends F fun B g => (P.op W B g).graph := .blocks fun k' k => by
  have r (M : Width τ) t : M.Ratio (M.len t) (max t 0) := by
    convert M.ratio_len (le_max_right t 0) using 1
    ext i; obtain l | l := le_total t 0 <;> simp [Width.len, l, Nat.floor_of_nonpos, mul_nonpos_of_nonpos_of_nonneg]
  induction W k' k using FreeRing.induction_on with
  | neg_one => exact (ofMat (-1)).congr fun _ _ => congrArg _ (by ext; simp)
  | add _ _ h k => simpa only [map_add] using h.add k
  | mul _ _ h k => simpa only [map_mul] using! h.comp k
  | of l =>
    simp only [FreeRing.lift_of]
    obtain ⟨s, b, n⟩ | ⟨s, k, l⟩ | a := l
    · exact (((leaf (s, none, _)).comap _).inf ((leaf (s, some b, _)).comap _)).congr fun B g => (graph_rem (B.leg s) _ (r ..)).2.2.symm
    · refine ((((leaf (s, none, max (P.share l) 0)).inf (leaf (s, some 0, max (P.share k) 0))).comap .snd).inf
        ((leaf (s, some 1, min (max (P.share l) 0) 1 - min (min (max (P.share l) 0) 1) (max (P.share k) 0))).comap (.fst - .snd))).congr
          fun B g => .trans ?_ (descent_lemma20 (B.leg s) (r ..) (r ..)).symm
      simp only [Board.leaf, GaussianVarieties.Pascal.conj, Option.map, map_zero, map_one, idem]
    exact scalar (P.slight a)

namespace Params
variable (B : Board σ) {cut : τ → γ → ℕ}

theorem act_eval {φ : F ≃ₐ[ℚ] F} {g : GalQ} (h : ∀ x, g (algebraMap F Qbar x) = algebraMap F Qbar (φ x)) (r : ∀ c, B.M.Ratio (cut · c) (P.share c))
    (W : Word F σ γ α) : letI a i := ((Word.eval ⟨φ, cut i, P.const i⟩ (B.M i) W).map (algebraMap F Qbar)).submatrix (B.equiv i) (B.equiv i)
    Entries Adm a ∧ B.frame.act a = FreeRing.lift (P.letter B g) W := by
  obtain ⟨a, e⟩ : ∃ a : ∀ i, Word F σ γ α →+* Matrix _ _ Qbar,
      ∀ i W, ((Word.eval ⟨φ, cut i, P.const i⟩ (B.M i) W).map (algebraMap F Qbar)).submatrix (B.equiv i) (B.equiv i) = a i W :=
    ⟨fun i => (Matrix.reindexRingEquiv _ (B.equiv i).symm).toRingHom.comp ((algebraMap F Qbar).mapMatrix.comp (Word.eval ⟨φ, cut i, P.const i⟩ _)), fun _ _ => rfl⟩
  simp only [e]
  induction W using FreeRing.induction_on with
  | neg_one =>
    simp only [map_neg, map_one]
    exact ⟨Entries.one.neg, by simpa only [Acts.op_block, B.frame.act_one] using B.frame.op_neg (.block _) (.block _) .one⟩
  | add _ _ x y => simp only [map_add]; exact ⟨x.1.add y.1, by rw [B.frame.act_add x.1 y.1, x.2, y.2]⟩
  | mul _ _ x y => simp only [map_mul]; exact ⟨x.1.mul y.1 (Space.block _).poly, by rw [B.frame.act_mul x.1 y.1, x.2, y.2]⟩
  | of l =>
    have leg s {b : ∀ i, Matrix _ _ F} {c} (k : Entries Adm c) (e : ∀ i, (b i).map (algebraMap F Qbar) = c i) :
        letI a i := ((onLeg s (b i)).map (algebraMap F Qbar)).submatrix (B.equiv i) (B.equiv i); Entries Adm a ∧ B.frame.act a = (B.leg s).act c := by
      have map i : (onLeg s (b i)).map (algebraMap F Qbar) = onLeg s (c i) := Matrix.ext fun _ _ =>
        (map_prod (algebraMap F Qbar) ..).trans (Finset.prod_congr rfl fun _ _ => by split_ifs <;> simp [← e, Matrix.one_apply])
      simp only [map]; exact ⟨(adm_onLeg k s).submatrix _ _, B.act_leg s k⟩
    simp only [← e, Word.eval, FreeRing.lift_of]
    obtain ⟨s, b, n⟩ | ⟨s, k, l⟩ | c := l
    · exact leg s (graph_rem (B.leg s) (g (algebraMap F Qbar b)) (r n)).1 (fun _ => h b ▸ GaussianVarieties.Pascal.map_check _ (some (φ b))) |>.imp_right
        (·.trans (Lin.Map.graph_injective ((graph_rem _ _ (r n)).2.2.trans (graph_rem _ _ (B.M.ratio_len (B.M.ratio_nonneg (r n)))).2.2.symm)))
    · exact leg s (adm_band (k := (cut · k)) (l := (cut · l))) (fun _ => by ext; simp) |>.imp_right (·.trans (Lin.Map.graph_injective ((descent_lemma20 _ (r k) (r l)).trans
        (descent_lemma20 _ (B.M.ratio_len (B.M.ratio_nonneg (r k))) (B.M.ratio_len (B.M.ratio_nonneg (r l)))).symm)))
    simpa [Letter.eval, letter, Matrix.map_smul', Matrix.submatrix_smul, number_eq B.frame (P.slight c).adm, -algebraMap_smul] using Entries.scalar (P.slight c).adm

variable [Fintype κ] [Fintype κ']

theorem adm_mat (φ : F ≃ₐ[ℚ] F) (r : ∀ c, B.M.Ratio (cut · c) (P.share c)) (W : Matrix κ' κ (Word F σ γ α)) :
    Entries Adm fun i => (Env.mat ⟨φ, cut i, P.const i⟩ (B.M i) W).map (algebraMap F Qbar) := fun x m => by
  obtain ⟨p, m⟩ := (Ultrafilter.eventually_exists_iff (P := fun (p : κ' × κ) i => ∃ u v,
    algebraMap F Qbar (Word.eval ⟨φ, cut i, P.const i⟩ (B.M i) (W p.1 p.2) u v) = x i)).1 (m.mono fun _ ⟨u, v, e⟩ => ⟨(u.1, v.1), u.2, v.2, e⟩)
  exact (P.act_eval B (exists_lift φ).choose_spec r (W p.1 p.2)).1 (m.mono fun i => (B.equiv i).surjective.exists₂.1)

theorem op_mat {φ : F ≃ₐ[ℚ] F} {g : GalQ} (h : ∀ x, g (algebraMap F Qbar x) = algebraMap F Qbar (φ x)) (r : ∀ c, B.M.Ratio (cut · c) (P.share c))
    (W : Matrix κ' κ (Word F σ γ α)) : (B.op fun i => Env.mat ⟨φ, cut i, P.const i⟩ (B.M i) W) = P.op W B g := by
  refine (B.frame.op_eq ..).trans (congrArg ofBlocks (funext₂ fun k' k => .trans (congrArg _ ?_) (P.act_eval B h r _).2))
  have e {κ} (k : κ) i u x : (k, u) = (B.space κ).emb i x ↔ (k, B.equiv i u) = x := by simp [Board.space, Prod.ext_iff, Equiv.eq_symm_apply]
  ext i u v
  exact (Fintype.sum_eq_single (k', B.equiv i u) fun _ n => Fintype.sum_eq_zero _ fun _ => ite_eq_right fun h => n ((e ..).1 h.1).symm).trans <|
    (Fintype.sum_eq_single (k, B.equiv i v) fun _ n => ite_eq_right fun h => n ((e ..).1 h.2).symm).trans (ite_eq_left ⟨(e ..).2 rfl, (e ..).2 rfl⟩)

end Params

end PCurvatureTheory.Hull
