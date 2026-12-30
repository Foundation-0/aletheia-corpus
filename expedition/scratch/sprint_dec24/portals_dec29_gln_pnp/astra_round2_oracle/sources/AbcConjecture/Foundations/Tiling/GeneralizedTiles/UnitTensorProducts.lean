module

public import AbcConjecture.Foundations.Tiling.GeneralizedTiles.UnitTensorValues

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace AbcFoundations.Tiling.TileContexts
variable {ρ κ Ω : Type} {E : Finset ℝ} {I : Finset Bit} {j : ℕ} {L : ℝ}

def tileViews (x : κ → LeveledPartitionParty Bit) (I : Finset Bit) (E : Finset ℝ) (j : ℕ) : Views κ E (Words I j)
  | none => ⊥
  | some q => Setoid.ker (Words.lab (x q.1 q.2))

def tileProductViews (R : Views κ E Ω) (x' : LeveledPartitionParty Bit) (I : Finset Bit) (j : ℕ) : Views κ E (Ω × Words I j) := fun q =>
  (R q).prod (tileViews (fun _ => x') I E j q)

theorem tileProductViews_iff {R : Views κ E Ω} {x' : LeveledPartitionParty Bit} {q} {a b : Ω × Words I j} :
    tileProductViews R x' I j q a b ↔ R q a.1 b.1 ∧ tileViews (fun _ => x') I E j q a.2 b.2 := Iff.rfl

theorem Lam_mul_sq_le (hj : #I ≤ j) : Lam I j * wd j ^ 2 ≤ 2 * Real.log (Fintype.card (Cube I)) := by
  have := Words.nonempty hj
  have h1 : Fintype.card (Words I j) ≤ Fintype.card (Cube I) ^ 2 ^ j :=
    (Fintype.card_le_of_injective (fun ω : Words I j => ω.1) Subtype.val_injective).trans_eq
      (by rw [Fintype.card_fun, Fintype.card_fin])
  have h2 : Lam I j ≤ 2 ^ j * Real.log (Fintype.card (Cube I)) := by
    refine (Real.log_le_log (by exact_mod_cast Fintype.card_pos) (Nat.cast_le.2 h1)).trans_eq ?_
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [wd, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
  field_simp

variable {n : ℕ} {e : Fin (n + 1) → ℝ} {x' : LeveledPartitionParty Bit}

theorem exists_chain_frame_registers (he : Levels E n e) (hx : x'.Chain) (hE : BreaksIn x' E) (hj : #I ≤ j) :
    ∃ (N : Fin (n + 1) → ℕ) (fr : Words I j ≃ ∀ k, Fin (N k)),
      (∀ (q : Option (κ × E)) ω ω', tileViews (fun _ => x') I E j q ω ω' ↔
        ∀ k, viewParty q ∈ upTo E (e k) → fr ω k = fr ω' k) ∧
      ∑ k, e k * wd j / 2 * Real.log (N k) = latWt x' I j := by
  have hmono : Monotone x' := hx.1.elim fun _ h => h.mono
  set Y : Fin (n + 2) → Var Bit := Fin.snoc (α := fun _ => Var Bit) (fun k => x' (e k)) ⊤ with hY
  have hc (k : Fin (n + 1)) : Y k.castSucc = x' (e k) := Fin.snoc_castSucc ..
  have hl : Y (Fin.last _) = ⊤ := Fin.snoc_last ..
  have hYmono : Monotone Y := fun a b hab => by
    cases b using Fin.lastCases with
    | last => exact hl ▸ le_top
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt (Fin.castSucc_lt_last b)).ne
      rw [hc, hc]
      exact hmono (he.mono.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  have h0 : Y 0 ≤ fine I := by
    rw [← Fin.castSucc_zero, hc, he.zero, hx.2 0 le_rfl]
    exact bot_le
  obtain ⟨N, fr, hN, hfr⟩ := exists_frame hj Y hYmono h0 hl
  refine ⟨N, fr, ?_, ?_⟩
  · rintro (_ | ⟨i, a, ha⟩) ω ω'
    · exact ⟨fun h k _ => by rw [show ω = ω' from h],
        fun h => fr.injective (funext fun k => h k (inl_mem_upTo _))⟩
    · obtain ⟨α, rfl⟩ := he.exists_eq ha
      have h1 := hfr α.succ.castSucc ω ω'
      rw [hc] at h1
      refine h1.trans (forall_congr' fun k => imp_congr_left ?_)
      exact (Fin.castSucc_le_castSucc_iff.trans he.mono.le_iff_le.symm).trans (inr_mem_upTo (a := ⟨_, ha⟩)).symm
  · have h1 := he.abel (fun m => logLabelCount (Y m) I j) (by rw [hl, logLabelCount_top])
    rw [latWt_eq_sum hx.1 e he.mono he.zero (he.image ▸ hE)]
    simp only [← hN] at h1
    simp only [hc] at h1
    rw [← h1, mul_sum]
    exact sum_congr rfl fun k _ => by ring

theorem Ctx.psi_tileProductViews (C : Ctx ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Nonempty Ω] (R : Views κ E Ω)
    (hC : HasPlanarUnitExponentsPrice C.φ j L) (he : Levels E n e) (hL : 0 < L) (hx : x'.Chain) (hE : BreaksIn x' E) (hj : #I ≤ j) :
    ∃ γ : ℝ, (∀ β, C.Ψ (tileProductViews R x' I j) β = C.Ψ R fun i => β i + γ) ∧ L * Lam I j + latWt x' I j ≤ γ ∧
      γ ≤ L * Lam I j + latWt x' I j + e (Fin.last n) ^ 2 * Real.log (Fintype.card (Cube I)) / L := by
  have := Words.nonempty hj
  obtain ⟨N, fr, hfr, hA⟩ := exists_chain_frame_registers (κ := κ) he hx hE hj
  have hN (k : Fin (n + 1)) : 0 < N k := (fr (Classical.arbitrary _) k).pos
  have hlog (k : Fin (n + 1)) : 0 ≤ Real.log (N k) := Real.log_natCast_nonneg _
  have hΛ : Lam I j = ∑ k, Real.log (N k) := by
    rw [Lam, Fintype.card_congr fr, Fintype.card_pi, Nat.cast_prod,
      Real.log_prod fun k _ => by simpa using (hN k).ne']
    simp only [Fintype.card_fin]
  refine ⟨∑ k, C.φ.g (upTo E (e k)) * Real.log (N k), fun β => ?_, ?_, ?_⟩
  · let e' := (Equiv.refl Ω).prodCongr fr.symm
    have := fr.symm.nonempty_congr.2 this
    rw [← C.Ψ_congr (R' := fun q => (tileProductViews R x' I j q).comap e') e' (fun _ _ _ => Iff.rfl)]
    refine C.psi_registers_eq_psi_add_sum_log R N hN _ (fun _ => inl_mem_upTo _) (fun q a b => tileProductViews_iff.trans ?_) β
    simp [e', hfr]
  · rw [hΛ, ← hA, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by
      linarith [mul_le_mul_of_nonneg_right (hC.upTo_mem he hL k).1 (hlog k)]
  · have h1 : ∑ k, C.φ.g (upTo E (e k)) * Real.log (N k) ≤
        L * Lam I j + latWt x' I j + (e (Fin.last n) * wd j) ^ 2 / (4 * L) * Lam I j := by
      rw [hΛ, ← hA, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun k _ => by
        linarith [mul_le_mul_of_nonneg_right (hC.upTo_mem he hL k).2 (hlog k)]
    have h2 := mul_le_mul_of_nonneg_left (Lam_mul_sq_le hj)
      (by positivity : 0 ≤ e (Fin.last n) ^ 2 / (4 * L))
    have h3 : 0 ≤ e (Fin.last n) ^ 2 * Real.log (Fintype.card (Cube I)) / L :=
      div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)) hL.le
    have h4 : e (Fin.last n) ^ 2 / (4 * L) * (2 * Real.log (Fintype.card (Cube I))) =
        e (Fin.last n) ^ 2 * Real.log (Fintype.card (Cube I)) / L / 2 := by
      field_simp
      ring
    have h5 : (e (Fin.last n) * wd j) ^ 2 / (4 * L) * Lam I j =
        e (Fin.last n) ^ 2 / (4 * L) * (Lam I j * wd j ^ 2) := by ring
    linarith

end AbcFoundations.Tiling.TileContexts
