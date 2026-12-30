module

public import AbcConjecture.Foundations.Tiling.GeneralizedTiles.UnitTensorProducts
public import AbcConjecture.Foundations.Tiling.EvenCover
public import AbcConjecture.Foundations.Preliminaries.Tiling.Local

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.TileContexts
variable {ρ κ : Type} {E : Finset ℝ} {I I' J : Finset Bit} {j : ℕ} {L : ℝ}

private theorem label_smul_eq_iff (Y : Var Bit) (g : Equiv.Perm (Fin (2 ^ j))) (ω ω' : Words I j) :
    (g • ω).lab Y = (g • ω').lab Y ↔ ω.lab Y = ω'.lab Y := by
  rw [Words.label_smul₂, Words.label_smul₂]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (g i), fun h => by rw [h]⟩

private theorem views_translate (h : I ⊆ J) (h' : I' ⊆ J) (hJ : J ⊆ I ∪ I') (hE : ∀ a ∈ E, 0 < a)
    {x : κ → LeveledPartitionParty Bit} {x' : LeveledPartitionParty Bit} (hx : ∀ i, (x i).IsOn I) (hx' : x'.IsOn I')
    (g g' : Equiv.Perm (Fin (2 ^ j))) (q : Option (κ × E)) (a b : Words J j) :
    tileProductViews (tileViews x I E j) x' I' j q (g • a.res h, g' • a.res h') (g • b.res h, g' • b.res h') ↔
      tileViews (fun i => (x i).add x') J E j q a b := by
  rcases q with _ | ⟨i, t, ht⟩
  · refine ⟨fun ⟨h1, h2⟩ => Words.split_injective h h' hJ (Prod.ext ?_ ?_), fun hab => ?_⟩
    · exact MulAction.injective g h1
    · exact MulAction.injective g' h2
    · rw [show a = b from hab]
  · have h0 := hE t ht
    refine ((label_smul_eq_iff ..).and (label_smul_eq_iff ..)).trans
      ((Words.label_inf_eq_iff h h' ((hx i).pos t h0) (hx'.pos t h0) a b).symm.trans ?_)
    rw [← show (x i).add x' t = x i t ⊓ x' t from ite_eq_right h0.not_ge]
    rfl

private theorem log_cover {k m lo hi A B : ℝ} (hk : 2 ≤ k) (hm : 0 < m) (hhi : 0 < hi) (hA : 0 < A) (hB : 0 < B)
    (h1 : (1 - 1 / k) * m * A ≤ lo * B) (h2 : hi * B ≤ (1 + 1 / k) * m * A) :
    Real.log m + Real.log A - 2 / k ≤ Real.log lo + Real.log B ∧
      Real.log hi + Real.log B ≤ Real.log m + Real.log A + 2 / k := by
  have hu : 0 < 1 / k := by positivity
  have hu' : 1 / k ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk
  have h2k : 2 / k = 2 * (1 / k) := by ring
  have hp : 0 < (1 - 1 / k) * m * A := mul_pos (mul_pos (by linarith) hm) hA
  have hlo : 0 < lo := (mul_pos_iff_of_pos_right hB).1 (hp.trans_le h1)
  have h3 := Real.log_le_log hp h1
  have h4 := Real.log_le_log (mul_pos hhi hB) h2
  rw [Real.log_mul (by positivity) hA.ne', Real.log_mul (by positivity) hm.ne', Real.log_mul hhi.ne' hB.ne'] at h4
  rw [Real.log_mul (left_ne_zero_of_mul hp.ne') hA.ne', Real.log_mul (by linarith) hm.ne',
    Real.log_mul hlo.ne' hB.ne'] at h3
  have h5 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / k by positivity)
  have h6 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - 1 / k by linarith)
  have h7 : (1 - 1 / k)⁻¹ ≤ 1 + 2 * (1 / k) := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  constructor <;> linarith

private theorem latWt_add (hd : Disjoint I I') {n : ℕ} {e : Fin (n + 1) → ℝ} (he : Levels E n e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j, #(I ∪ I') ≤ j → ∀ x x' : LeveledPartitionParty Bit, Local (I ∪ I') E x → Local (I ∪ I') E x' →
      x.IsOn I → x'.IsOn I' → latWt (x.add x') (I ∪ I') j ≤ latWt x I j + latWt x' I' j ∧
        latWt x I j + latWt x' I' j ≤ latWt (x.add x') (I ∪ I') j + K * (wd j * (j + 1)) := by
  obtain ⟨C, hC⟩ := logLabelCount_inf I I' hd
  refine ⟨e (Fin.last n) * |C| / 2, by have := he.nonneg (Fin.last n); positivity, fun j hj x x' hx hx' h h' => ?_⟩
  have hsum {y : LeveledPartitionParty Bit} (hy : Local (I ∪ I') E y) := latWt_eq_sum hy.1.1 e he.mono he.zero (he.image ▸ hy.2.2)
  have hstep (α : Fin n) : 0 ≤ e α.succ - e α.castSucc := sub_nonneg.2 (he.mono.monotone α.castSucc_le_succ)
  have hpos (α : Fin n) : 0 < e α.succ := he.zero ▸ he.mono (Fin.succ_pos α)
  have hlab (α : Fin n) := hC j hj _ _ (h.pos _ (hpos α)) (h'.pos _ (hpos α))
  have hadd (α : Fin n) : x.add x' (e α.succ) = x (e α.succ) ⊓ x' (e α.succ) := ite_eq_right (hpos α).not_ge
  have hw : 0 ≤ wd j / 2 := by have := wd_nonneg j; positivity
  have hK : e (Fin.last n) * |C| / 2 * (wd j * (j + 1)) =
      wd j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (|C| * (j + 1)) := by
    rw [← sum_mul, he.sum_steps]
    ring
  simp only [hsum (local_add hx hx'), hsum hx, hsum hx', hK, hadd, ← mul_add, ← sum_add_distrib]
  refine ⟨mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (hlab α).1 (hstep α)) hw,
    mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ((hlab α).2.trans ?_) (hstep α)) hw⟩
  gcongr
  exact le_abs_self C

theorem stage_context [Fintype ρ] [Fintype κ] (hd : Disjoint I I') {x : κ → LeveledPartitionParty Bit} {x' : LeveledPartitionParty Bit}
    (hx : ∀ i, Local (I ∪ I') E (x i)) (hx' : Local (I ∪ I') E x') (h : ∀ i, (x i).IsOn I) (h' : x'.IsOn I') :
    ∃ K K' : ℝ, ∀ (j : ℕ) (L : ℝ) (C : Ctx ρ κ E) (β : κ → ℝ), #(I ∪ I') + 1 ≤ j → 0 < L → HasPlanarUnitExponentsPrice C.φ j L →
      |(C.Ψ (tileViews (fun i => (x i).add x') (I ∪ I') E j) fun i => β i - latWt ((x i).add x') (I ∪ I') j) -
        C.Ψ (tileViews x I E j) fun i => β i - latWt (x i) I j + L * (Lam (I ∪ I') j - Lam I j)| ≤
      L * (2 / 2 ^ j) + K * (wd j * (j + 1)) + K' / L := by
  classical
  obtain ⟨n, e, he⟩ := exists_levels hx'.2.2.1
  obtain ⟨K, hK, hlat⟩ := latWt_add hd he
  obtain ⟨c, hc⟩ := even_cover (subset_union_left (s₁ := I)) subset_union_right hd subset_rfl
  set Y := e (Fin.last n)
  have hY : 0 ≤ Y := he.nonneg _
  refine ⟨K + Y * c, Y ^ 2 * Real.log (Fintype.card (Cube I')), fun j L C β hj hL hC => ?_⟩
  obtain ⟨m, lo, hi, g, hlo, hm, h1, h2, hcount⟩ := hc j hj
  have hj' : #(I ∪ I') ≤ j := by omega
  have hjI : #I ≤ j := (card_le_card subset_union_left).trans hj'
  have hjI' : #I' ≤ j := (card_le_card subset_union_right).trans hj'
  have := Words.nonempty hj'
  have := Words.nonempty hjI
  have := Words.nonempty hjI'
  have hw := wd_nonneg j
  have hany := hcount (Classical.arbitrary _) (Classical.arbitrary _)
  have hm0 : 0 < m := (hlo.trans_le hany.1).trans_le ((card_filter_le ..).trans_eq (by simp))
  have hhi : 0 < hi := hlo.trans_le (hany.1.trans hany.2)
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have hcard (I : Finset Bit) [Nonempty (Words I j)] : (0 : ℝ) < Fintype.card (Words I j) := by
    exact_mod_cast Fintype.card_pos
  have hk : (2 : ℝ) ≤ 2 ^ j := le_self_pow₀ one_le_two (by omega)
  obtain ⟨hlo', hhi'⟩ := log_cover hk (by exact_mod_cast hm0) (by exact_mod_cast hhi) (hcard _)
    (mul_pos (hcard _) (hcard _)) h1 h2
  rw [Real.log_mul (hcard _).ne' (hcard _).ne', ← Lam, ← Lam, ← Lam] at hlo' hhi'
  have hlogm0 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have hlogm : Real.log m ≤ c * (j + 1) := by
    refine (Real.log_le_log (by exact_mod_cast hm0) (Nat.cast_le.2 hm)).trans ?_
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat]
    have : j * Real.log 2 ≤ j * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    gcongr
    linarith
  have hYm : Y * wd j * Real.log m ≤ Y * c * (wd j * (j + 1)) :=
    (mul_le_mul_of_nonneg_left hlogm (by positivity)).trans_eq (by ring)
  have huniv := mul_le_mul_of_nonneg_right (hC.univ_le he hL) hlogm0
  have hbase := mul_le_mul_of_nonneg_right (hC.base_le he) hlogm0
  have hlo'' := mul_le_mul_of_nonneg_left hlo' hL.le
  have hhi'' := mul_le_mul_of_nonneg_left hhi' hL.le
  have hτ := fun c => views_translate subset_union_left subset_union_right subset_rfl he.pos h h' (g c).1 (g c).2
  have ht' (a b) (hab : tileProductViews (tileViews x I E j) x' I' j none a b) : a = b := Prod.ext hab.1 hab.2
  have hlow := C.Ψ_cover_lo _ hτ ht' hlo (fun p => by convert (hcount p.1 p.2).1)
    fun i => β i - latWt ((x i).add x') (I ∪ I') j - C.φ.g univ * Real.log m
  have hupp := C.Ψ_cover_hi _ hτ (fun _ _ hab => hab) ht' (fun p => by convert (hcount p.1 p.2).2)
    fun i => β i - latWt ((x i).add x') (I ∪ I') j - C.φ.g (ends E) * Real.log m
  obtain ⟨γ, hγ, hγ1, hγ2⟩ := C.psi_tileProductViews (tileViews x I E j) hC he hL hx'.1 hx'.2.2 hjI'
  simp only [sub_add_cancel, hγ, hC.ends_eq he hL] at hlow hupp
  have e1 : 0 ≤ L * (2 / 2 ^ j) := by positivity
  have e2 : 0 ≤ K * (wd j * (j + 1)) := by positivity
  have e3 : 0 ≤ Y * c * (wd j * (j + 1)) := by positivity
  have e4 : 0 ≤ Y ^ 2 * Real.log (Fintype.card (Cube I')) / L :=
    div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)) hL.le
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  refine ⟨hupp.trans (C.Ψ_le_add _ (by linarith) fun i => ?_),
    (C.Ψ_le_add _ (by linarith) fun i => ?_).trans (add_le_add_left hlow _)⟩
  · linarith [(hlat j hj' _ _ (hx i) hx' (h i) h').2]
  · linarith [(hlat j hj' _ _ (hx i) hx' (h i) h').1]

end AbcFoundations.Tiling.TileContexts
