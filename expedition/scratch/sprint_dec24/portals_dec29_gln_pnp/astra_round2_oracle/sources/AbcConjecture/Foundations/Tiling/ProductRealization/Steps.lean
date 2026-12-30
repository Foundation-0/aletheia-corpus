module

public import AbcConjecture.Foundations.Tiling.ProductRealization.LengthInvariance
public import AbcConjecture.Foundations.Tiling.ProductRealization.JoinRank
public import AbcConjecture.Foundations.Tiling.ModelAtZeroLaws

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace AbcFoundations.Tiling.ProductColumnRowCalculus
open PP.Sub

variable {r₀ : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)} {I : Finset Bit} (F : SymFactor r₀ I)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def Src (u : F.C) : Prop := u = F.pc LeveledPartitionParty.zero ∨ ∃ x b, ChainPartitionOn I x ∧ 0 < stdDev I x ∧ u = F.su x b
def Tgt (τ : F.R) : Prop := τ = F.pr LeveledPartitionParty.zero ∨ ∃ x b, ChainPartitionOn I x ∧ 0 < stdDev I x ∧ τ = F.sτ x b

theorem unit_rank (μ : Type) [Fintype μ] [DecidableEq μ] :
    (F.r.N (lev 0 fun _ => F.pr LeveledPartitionParty.zero) (lev 0 fun _ => F.pc LeveledPartitionParty.zero) (1 : Matrix μ μ ℚ) : ℝ) =
      Fintype.card μ := by
  have h := F.pureCol (ρ := μ) (Empty.elim : Empty → F.C) 0 0 le_rfl fun i => i.elim
  rw [Real.exp_zero, sub_self, zero_mul, zero_add,
    ← F.r.reindex _ _ _ (Equiv.emptySum Empty μ).symm (Equiv.refl μ)] at h
  exact h

theorem pureCol [DecidableEq μ] {a : ι → F.C} (ha : ∀ i, Src F (a i)) (v : Matrix μ ι ℚ) :
    PureCol F.r (F.pc LeveledPartitionParty.zero) (F.pr LeveledPartitionParty.zero) a v := fun c hc => F.pureCol a v c hc ha

theorem pureRow [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, Tgt F (b k)) (v : Matrix κ μ ℚ) :
    PureRow F.r (F.pc LeveledPartitionParty.zero) (F.pr LeveledPartitionParty.zero) b v := fun c hc => F.pureRow b v c hc hb

structure Emb {C R : Type} (r : HeightedRankFunction C R) (fc : F.C → C) (fr : F.R → R) : Prop where
  shifts : r.Shifts
  N_eq : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag F.R) (a : ι → Tag F.C) (m : Matrix κ ι ℚ),
    r.N (Tag.map fr ∘ b) (Tag.map fc ∘ a) m = F.r.N b a m
  belowC : ∀ u, Src F u → r.BelowC (fc u) (fc (F.pc LeveledPartitionParty.zero))
  belowR : ∀ τ, Tgt F τ → r.BelowR (fr τ) (fr (F.pr LeveledPartitionParty.zero))

variable {F} {C R : Type} {r : HeightedRankFunction C R} {fc : F.C → C} {fr : F.R → R} {ρ : LengthRealization r}

def Realized (fc : F.C → C) (fr : F.R → R) {c₀ : C} {t₀ : R} (W : RealizationSubquotient ρ c₀ t₀) (U : W.N.Sub Unit) : Prop :=
  U = ⊥ ∨ U = ⊤ ∨ ∃ u τ, Src F u ∧ Tgt F τ ∧ U = img W (fc u) ∧ U = ker W (fr τ)

theorem gaussianTail_zero (b : ℝ) : gaussianTail 0 b = 0 ∨ gaussianTail 0 b = 1 := by
  unfold gaussianTail
  by_cases hb : b ≤ 0
  · right; simp [hb]
  · left; simp [hb]

namespace Emb
variable (E : Emb F r fc fr) (W : RealizationSubquotient ρ (fc (F.pc LeveledPartitionParty.zero)) (fr (F.pr LeveledPartitionParty.zero)))
include E

theorem one_eq (b : Tag F.R) (a : Tag F.C) : r.one (b.map fr) (a.map fc) = F.r.one b a :=
  congrArg NNReal.toReal (E.N_eq (fun _ : Unit => b) (fun _ : Unit => a) 1)

theorem length_cols₂ {a : ι → F.C} (ha : ∀ i, Src F (a i)) (q : Matrix μ ι ℚ) :
    FiniteLengthSystem.lg (M := W.N) (cols q fun i => img W (fc (a i))) = F.r.N (lev 0 fun _ => F.pr LeveledPartitionParty.zero) (lev 0 a) q := by
  rw [ProductColumnRowCalculus.subquotient_length_cols (fun i => E.belowC _ (ha i)), ← E.N_eq]
  rfl

theorem length_rows₂ [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, Tgt F (b k)) (p : Matrix κ μ ℚ) :
    FiniteLengthSystem.lg (M := W.N) (rows p fun k => ker W (fr (b k))) =
      Fintype.card μ - F.r.N (lev 0 b) (lev 0 fun _ => F.pc LeveledPartitionParty.zero) p := by
  rw [ProductColumnRowCalculus.subquotient_length_rows (fun k => E.belowR _ (hb k)), ← unit_rank F μ, ← E.N_eq, ← E.N_eq]
  rfl

theorem length_top_eq_one : FiniteLengthSystem.lg (⊤ : W.N.Sub Unit) = 1 := by
  have h := E.length_rows₂ W (μ := Unit) (b := (Empty.elim : Empty → F.R)) (fun k => k.elim) 0
  simpa [rows_isEmpty, F.r.zero] using h

theorem inFrame (h : Level0 r₀) {x : LeveledPartitionParty Bit} (hx : ChainPartitionOn I x) :
    InFrame r (fun (_ : Bool) y => fc (F.pc (partitionRay x y))) (fun _ y => fr (F.pr (partitionRay x y)))
      fun _ _ => LeveledPartitionParty.entropyInner I x x := by
  obtain ⟨q, ξ, r', hf, hG, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.oneChain
  refine ⟨q, ξ, r', hf, hG, fun b a m => ?_⟩
  rw [← hN, ← F.agree _ _ _ (fun _ => hx.chainPartyOn_partitionRay _) fun _ => hx.chainPartyOn_partitionRay _, ← E.N_eq]
  rfl

theorem realized_cut (h : Level0 r₀) {x : LeveledPartitionParty Bit} (hx : ChainPartitionOn I x) (b : ℝ) :
    Realized fc fr W (W.read Unit (ρ.cut ⟨fr (F.pr LeveledPartitionParty.zero), 0⟩ (fun y => fc (F.pc (partitionRay x y))) 0 b)) := by
  have h0 : partitionRay x 0 = LeveledPartitionParty.zero := ite_eq_left le_rfl
  have hF := E.inFrame h hx
  have hc : ∀ _ : Bool, fc (F.pc (partitionRay x 0)) = fc (F.pc LeveledPartitionParty.zero) := fun _ => by rw [h0]
  have hr : ∀ _ : Bool, fr (F.pr (partitionRay x 0)) = fr (F.pr LeveledPartitionParty.zero) := fun _ => by rw [h0]
  rcases (Real.sqrt_nonneg (LeveledPartitionParty.entropyInner I x x)).eq_or_lt with hσ | hσ
  · have hb := cut_bounds ρ ⟨fr (F.pr LeveledPartitionParty.zero), 0⟩ (fun y => fc (F.pc (partitionRay x y))) 0 b
    rw [h0] at hb
    have hl := length_read_eq_rel_toReal W le_sup_right ((pow_unit _).le.trans hb.1) (hb.2.trans (pow_unit _).ge)
    rw [pow_unit, hF.rel_cut hc hr ρ true, ← hσ, Real.exp_zero, one_mul] at hl
    rcases gaussianTail_zero b with e | e <;> rw [e] at hl
    · exact .inl (FiniteLengthSystem.eq_of_le_of_length_le₂ bot_le (by simp [hl, FiniteLengthSystem.length_bot₂])).symm
    · exact .inr (.inl (FiniteLengthSystem.eq_of_le_of_length_le₂ le_top (by simp [hl, E.length_top_eq_one W])))
  · have hu : Src F (F.su x b) := .inr ⟨x, b, hx, hσ, rfl⟩
    have hτ : Tgt F (F.sτ x b) := .inr ⟨x, b, hx, hσ, rfl⟩
    have hs := F.source x b hx hσ
    have ht := F.target x b hx hσ
    refine .inr (.inr ⟨_, _, hu, hτ, congrArg _ (Eq.symm ?_), congrArg _ (Eq.symm ?_)⟩)
    · exact hF.cut_eq_source hc hr ρ E.shifts true (Real.sqrt_pos.1 hσ)
        ⟨E.belowC _ hu, fun y hy => (E.one_eq ⟨_, 0⟩ ⟨_, 0⟩).trans_le (hs.kill y hy),
          hs.mass.trans_eq (E.one_eq ⟨_, 0⟩ ⟨_, 0⟩).symm⟩ 0
    · exact hF.cut_eq_target hc hr ρ E.shifts true (Real.sqrt_pos.1 hσ)
        ⟨E.belowR _ hτ, fun y hy => (E.one_eq ⟨_, 0⟩ ⟨_, 0⟩).trans_le (ht.kill y hy),
          ht.mass.trans_eq (E.one_eq ⟨_, 0⟩ ⟨_, 0⟩).symm⟩ 0
end Emb

variable {W : RealizationSubquotient ρ (fc (F.pc LeveledPartitionParty.zero)) (fr (F.pr LeveledPartitionParty.zero))}

theorem cols_realized {U : ι → W.N.Sub Unit} (hU : ∀ i, Realized fc fr W (U i)) (q : Matrix μ ι ℚ) :
    ∃ (a : ι → F.C) (q' : Matrix μ ι ℚ), (∀ i, Src F (a i)) ∧ cols q U = cols q' fun i => img W (fc (a i)) := by
  have : ∀ i, ∃ (u : F.C) (v : μ → ℚ), Src F u ∧ col (fun m => q m i) (U i) = col v (img W (fc u)) := fun i => by
    rcases hU i with h | h | ⟨u, τ, hu, -, h, -⟩
    · refine ⟨_, 0, .inl rfl, ?_⟩
      rw [h]
      exact (PP.Sub.map_bot _).trans (le_bot_iff.1 (map_le_iff_le_comap.2 (le_top.trans (comap_zero _).ge))).symm
    · exact ⟨_, _, .inl rfl, by rw [h, img_plain]⟩
    · exact ⟨u, _, hu, by rw [h]⟩
  choose a v ha hv using this
  exact ⟨a, fun m i => v i m, ha, Finset.sup_congr rfl fun i _ => hv i⟩

theorem rows_realized {K : κ → W.N.Sub Unit} (hK : ∀ k, Realized fc fr W (K k)) (p : Matrix κ μ ℚ) :
    ∃ (b : κ → F.R) (p' : Matrix κ μ ℚ), (∀ k, Tgt F (b k)) ∧ rows p K = rows p' fun k => ker W (fr (b k)) := by
  have : ∀ k, ∃ (τ : F.R) (v : μ → ℚ), Tgt F τ ∧
      (K k).comap (fun _ m => p k m) = (ker W (fr τ)).comap fun _ m => v m := fun k => by
    rcases hK k with h | h | ⟨u, τ, -, hτ, -, h⟩
    · exact ⟨_, _, .inl rfl, by rw [h, ker_plain]⟩
    · refine ⟨_, 0, .inl rfl, ?_⟩
      rw [h]
      exact (comap_top _).trans (comap_zero _).symm
    · exact ⟨τ, _, hτ, by rw [h]⟩
  choose b v hb hv using this
  exact ⟨b, v, hb, Finset.inf_congr rfl fun k _ => hv k⟩

end AbcFoundations.Tiling.ProductColumnRowCalculus
