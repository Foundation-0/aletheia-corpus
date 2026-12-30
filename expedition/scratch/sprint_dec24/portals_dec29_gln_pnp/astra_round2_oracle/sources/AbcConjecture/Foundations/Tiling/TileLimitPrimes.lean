module

public import AbcConjecture.Foundations.Tiling.TileLimitDefs
import AbcConjecture.Foundations.Tiling.JointTypes.UniformRows

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
open JointTypes
variable {F : Flat} {I : Finset Bit} {E : Finset ℝ}

private theorem TileFun.exists_isCoupling_isShare (Φ : TileFun F I E) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : Sys Bit ρ κ} (hs : s.Valid (Local I E)) : ∃ sh w, IsCouplingForMatrix s.v sh w ∧ IsShare Φ.q s sh := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 (β : κ → ℝ) : Φ.q (s.withβ β) = 0 :=
      tendsto_nhds_unique (Φ.tendsto_q (valid_withβ hs β)) (by simp only [tileVal_of_isEmpty, tendsto_const_nhds])
    have hs0 : Φ.q s = 0 := h0 s.β
    exact ⟨0, 0, ⟨by simp, by simp, by simp, by simp⟩, fun β => by simp [h0, hs0]⟩
  have h : ∀ᶠ p in stageU, ∃ x : ℕ × (TileParty E → κ ⊕ ρ → ℕ) × (ρ → κ → ℕ),
      IsTop (Φ.Φ p) s I p.2 p.1 x.1 x.2.1 ∧ IsJointType s.v x.2.1 x.2.2 := by
    filter_upwards [stageU_le (eventually_stage (I := I))] with p ⟨hL, hj⟩
    obtain ⟨n, τ, ht, -⟩ := exists_isTop (Φ.Φ p) hs hj (L := p.1) (by linarith) 0
    obtain ⟨π, hπ⟩ := exists_jointType ht.ne
    exact ⟨(n, τ, π), ht, hπ⟩
  obtain ⟨x, hx⟩ := h.choice
  obtain ⟨w, hw, hsh, -⟩ := exists_share F hs Φ.Φ Φ.le Φ.q (fun β => Φ.tendsto_q (valid_withβ hs β)) hx
  exact ⟨_, w, hw, hsh⟩

private theorem valid_sum {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : LeveledPartitionParty Bit → Prop}
    {s : Sys Bit ρ κ} {s' : Sys Bit ρ' κ'} (hs : s.Valid Q) (hs' : s'.Valid Q) : (s.sum s').Valid Q := by
  refine ⟨by rintro (i | i); exacts [hs.1 i, hs'.1 i], ?_⟩
  rintro (r | r)
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [Sys.sum, Sys.block, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [Sys.sum, Sys.block, hi]⟩

private theorem sum_share_inl {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
    {s : Sys Bit ρ κ} {s' : Sys Bit ρ' κ'} {sh w} (h : IsCouplingForMatrix (s.sum s').v sh w) :
    ∑ i, sh (.inl i) = Fintype.card ρ := by
  have h1 (r : ρ') (i : κ) : w (.inr r) (.inl i) = 0 := h.supp _ _ rfl
  have h2 (r : ρ) (i : κ') : w (.inl r) (.inr i) = 0 := h.supp _ _ rfl
  have h3 (r : ρ) : ∑ i, w (.inl r) (.inl i) = 1 := by simpa [h2] using h.row (.inl r)
  simp only [← h.col, Fintype.sum_sum_type, h1, sum_const_zero, add_zero]
  rw [sum_comm]
  simp [h3]

private theorem TileFun.le_q_raise (Φ : TileFun F I E) {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : Sys Bit ρ κ} {s' : Sys Bit ρ' κ'} (c : ℝ)
    (hs : s.Valid (Local I E)) (hs' : s'.Valid (Local I E)) :
    Φ.q (s.sum s') + Fintype.card ρ * c ≤ Φ.q ((s.withβ fun i => s.β i + c).sum s') := by
  obtain ⟨sh, w, hw, hsh⟩ := Φ.exists_isCoupling_isShare (valid_sum hs hs')
  refine le_of_eq_of_le ?_ (hsh (Sum.elim (fun i => s.β i + c) s'.β))
  simp [Sys.sum, Sys.block, ← sum_mul, sum_share_inl hw]

theorem TileFun.q_raise (Φ : TileFun F I E) : LawRaise I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' c hs hs'
  refine le_antisymm ?_ (Φ.le_q_raise c hs hs')
  have h := Φ.le_q_raise (-c) (valid_withβ hs fun i => s.β i + c) hs'
  have e : ((s.withβ fun i => s.β i + c).withβ fun i => (s.withβ fun i => s.β i + c).β i + -c) = s := by
    simp [Sys.withβ]
  rw [e] at h
  linarith

theorem TileFun.q_le (Φ : TileFun F I E) (Z : ZeroModel F) : LawLe I E Φ.q (joinDeg Z.F) := by
  intro ρ κ _ _ _ s hs
  refine le_of_tendsto_of_tendsto (Φ.tendsto_q hs) ((Z.link s I E hs).mono_left stageU_le) ?_
  filter_upwards [stageU_le (eventually_stage (I := I))] with p hp
  exact tileVal_mono hs hp.2 _ (Φ.le p)

variable (C : LiouvilleClass) {ℓ : ℕ} (hℓ : ℓ.Prime)

def cHatStage (E : Finset ℝ) (p : ℕ × ℕ) : IntegralFunctional (TileParty E) :=
  if h : 0 < Flat.V1 (tilePlace E p.2 p.1) then C.leastMemberValueHat hℓ _ h else toIntegralFunctional C.F.toPFun (tilePlace E p.2 p.1)

theorem cHatStage_G (p : ℕ × ℕ) : (cHatStage C hℓ E p).G = Flat.V1 (tilePlace E p.2 p.1) := by
  unfold cHatStage; split_ifs
  · rfl
  · exact C.F.g_eq_V1 _

theorem cHatStage_g (p : ℕ × ℕ) (S : Finset (TileParty E)) :
    (cHatStage C hℓ E p).g S = C.F.g fun v : S => tilePlace E p.2 p.1 v := by
  unfold cHatStage; split_ifs <;> rfl

theorem cHatStage_le (p : ℕ × ℕ) {X : TileParty E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ) (hT : Integral T)
    (h0 : T ≠ 0) : (cHatStage C hℓ E p).val T ≤ C.F.val (at' T (tilePlace E p.2 p.1)) := by
  unfold cHatStage; split_ifs with h
  · exact cHat_le_val hℓ (C.F.g_eq_V1 _).le h (tame C hℓ _ le_rfl h) hT h0
  · exact le_rfl

private theorem V1_pos (F : Flat) (j : ℕ) {L : ℝ} (hL : 0 < L) : 0 < Flat.V1 (tilePlace E j L) := by
  have h1 : F.g ![(0 : E2), !₂[0, L]] ≤ F.g (tilePlace E j L) := F.g_mono <| by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨.inl false, rfl⟩, ⟨.inl true, rfl⟩]
  have h2 : 0 < dist (0 : E2) !₂[0, L] := dist_pos.2 fun h => hL.ne (by simpa using congrArg (· 1) h)
  exact (F.eucl _ _ ▸ h2).trans_le (h1.trans_eq (F.g_eq_V1 _))

private theorem cHatStage_val (p : ℕ × ℕ) (hp : 0 < p.1) {X : TileParty E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) : (cHatStage C hℓ E p).val T =
      decompositionValueHat C.F.toPFun ℓ (Flat.V1 (tilePlace E p.2 p.1)) T (tilePlace E p.2 p.1) := by
  rw [cHatStage, dite_eq_left (V1_pos C.F p.2 (Nat.cast_pos.2 hp))]
  rfl

theorem cHatStage_smul (p : ℕ × ℕ) (hp : 0 < p.1) {X : TileParty E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0) :
    (cHatStage C hℓ E p).val ((ℓ : ℚ) • T) = (cHatStage C hℓ E p).val T - 1 := by
  have h := V1_pos (E := E) C.F p.2 (L := p.1) (Nat.cast_pos.2 hp)
  rw [cHatStage_val C hℓ p hp, cHatStage_val C hℓ p hp]
  exact cHat_smul hℓ (C.F.g_eq_V1 _).le h (tame C hℓ _ le_rfl h) h0

private theorem eventually_deficit (Z : ZeroModel C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Nonempty ρ] {s : Sys Bit ρ κ} (hs : s.Valid (Local I E)) {P : Finset ℕ} (hP : ∀ ℓ ∈ P, ℓ.Prime)
    (ψ : ℕ → ℕ × ℕ → IntegralFunctional (TileParty E)) (hψ : ∀ ℓ (h : ℓ ∈ P), ψ ℓ = cHatStage C (hP ℓ h) E) :
    ∃ K : ℝ, ∀ᶠ p in stages, ∃ x : ℕ × (TileParty E → κ ⊕ ρ → ℕ) × (ρ → κ → ℕ),
      (IsTop (toIntegralFunctional C.F.toPFun (tilePlace E p.2 p.1)) s I p.2 p.1 x.1 x.2.1 ∧ IsJointType s.v x.2.1 x.2.2) ∧
      ∑ ℓ ∈ P, Real.log ℓ * (tileVal (toIntegralFunctional C.F.toPFun (tilePlace E p.2 p.1)) s I p.2 p.1 -
          tileVal (ψ ℓ p) s I p.2 p.1) ≤
        Fintype.card ρ * (couplingLogRatioSumCost s.v (jointTypeLaw x.2.2 x.1) - rowEnt (jointTypeLaw x.2.2 x.1)) + K / p.1 := by
  obtain ⟨K, hK⟩ := exists_deficit C hs (1 - joinDeg Z.F s)
  refine ⟨Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ), ?_⟩
  filter_upwards [eventually_stage (I := I), (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _))]
    with p ⟨hL, hj⟩ hlow
  obtain ⟨n, τ, π, ht, hπ, h⟩ := hK p.2 p.1 hj hL (by linarith)
  refine ⟨(n, τ, π), ⟨ht, hπ⟩, h P (fun ℓ => ψ ℓ p) hP fun ℓ hℓ T => ?_⟩
  rw [hψ ℓ hℓ, cHatStage_val C _ p (Nat.cast_pos.1 (zero_lt_two.trans_le hL))]

theorem cHatStage_bdd (Z : ZeroModel C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys Bit ρ κ)
    (hs : s.Valid (Local I E)) : ∃ K : ℝ, ∀ᶠ p in stages, |tileVal (cHatStage C hℓ E p) s I p.2 p.1| ≤ K := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, by simp [tileVal_of_isEmpty]⟩
  obtain ⟨K, hK⟩ := eventually_deficit C Z hs (P := {ℓ}) (by simpa using hℓ) (fun _ => cHatStage C hℓ E)
    fun ℓ' h => by obtain rfl := mem_singleton.1 h; rfl
  have hlog : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  set B : ℝ := Fintype.card ρ * ∑ r, ∑ i, (abs (Real.log |(s.v r i : ℝ)|) + 1) + |K|
  refine ⟨|joinDeg Z.F s| + 1 + |B / Real.log ℓ|, ?_⟩
  filter_upwards [hK, eventually_stage (I := I), (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _)),
    (Z.link s I E hs).eventually (gt_mem_nhds (lt_add_one _))] with p ⟨x, ⟨ht, hπ⟩, h⟩ ⟨hL, hj⟩ hlow hup
  have h1 := tileVal_mono (ψ := toIntegralFunctional C.F.toPFun (tilePlace E p.2 p.1)) hs hj p.1 (cHatStage_le C hℓ p)
  have h2 := mul_le_mul_of_nonneg_left (hπ.isJoint ht.pos ht.ne).cost_couplingEntropy_sub_rowEntropy_le (Nat.cast_nonneg (Fintype.card ρ))
  have h3 : K / p.1 ≤ |K| :=
    (div_le_div_of_nonneg_right (le_abs_self K) (by linarith)).trans (div_le_self (abs_nonneg K) (by linarith))
  rw [sum_singleton] at h
  have h4 := (le_div_iff₀' hlog).2 (h.trans (add_le_add h2 h3))
  rw [abs_le]
  constructor <;>
    linarith [le_abs_self (B / Real.log ℓ), abs_nonneg (B / Real.log ℓ), le_abs_self (joinDeg Z.F s),
      neg_abs_le (joinDeg Z.F s)]

def cHatTileFun (Z : ZeroModel C.F) (I : Finset Bit) (E : Finset ℝ) : TileFun C.F I E where
  Φ := cHatStage C hℓ E
  G_eq p _ := cHatStage_G C hℓ p
  g_eq := cHatStage_g C hℓ
  le := cHatStage_le C hℓ
  bdd := cHatStage_bdd C hℓ Z

open Classical in
def qPrime (Z : ZeroModel C.F) (I : Finset Bit) (E : Finset ℝ) (ℓ : ℕ) : SysFun Bit :=
  if h : ℓ.Prime then (cHatTileFun C h Z I E).q else fun _ => 0

theorem qPrime_eq (Z : ZeroModel C.F) : @qPrime C Z I E ℓ = @TileFun.q _ _ _ (cHatTileFun C hℓ Z I E) := by
  funext ρ κ s
  simp only [qPrime, hℓ, dite_true]

theorem qPrime_star (Z : ZeroModel C.F) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    LawStar I E (joinDeg Z.F) P (qPrime C Z I E) := by
  classical
  intro ρ κ _ _ _ s hs ε hε
  set ψ : ℕ → ℕ × ℕ → IntegralFunctional (TileParty E) := fun ℓ p =>
    if h : ℓ.Prime then cHatStage C h E p else toIntegralFunctional C.F.toPFun (tilePlace E p.2 p.1)
  have hψ (ℓ : ℕ) (h : ℓ ∈ P) : ψ ℓ = cHatStage C (hP ℓ h) E := funext fun p => dite_eq_left (hP ℓ h)
  have hJ (β : κ → ℝ) := (Z.link _ I E (valid_withβ hs β)).mono_left stageU_le
  have hlim : Tendsto (fun p : ℕ × ℕ => ∑ ℓ ∈ P, Real.log ℓ *
      (tileVal (toIntegralFunctional C.F.toPFun (tilePlace E p.2 p.1)) s I p.2 p.1 - tileVal (ψ ℓ p) s I p.2 p.1)) stageU
      (𝓝 (∑ ℓ ∈ P, Real.log ℓ * (joinDeg Z.F s - qPrime C Z I E ℓ s))) := by
    refine tendsto_finsetSum _ fun ℓ h => ((hJ s.β).sub ?_).const_mul _
    rw [hψ ℓ h, qPrime_eq C (hP ℓ h)]
    exact (cHatTileFun C (hP ℓ h) Z I E).tendsto_q hs
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 (β : κ → ℝ) : joinDeg Z.F (s.withβ β) = 0 :=
      tendsto_nhds_unique (hJ β) (by simp only [tileVal_of_isEmpty, tendsto_const_nhds])
    have hs0 : joinDeg Z.F s = 0 := h0 s.β
    refine ⟨0, 0, fun β => by simp [h0, hs0], ⟨by simp, by simp, by simp, by simp⟩, ?_⟩
    rw [tendsto_nhds_unique hlim (b := 0) (by simp [tileVal_of_isEmpty])]
    simpa [couplingLogRatioSumCost] using hε.le
  obtain ⟨K, hK⟩ := eventually_deficit C Z hs hP ψ hψ
  obtain ⟨x, hx⟩ := (hK.filter_mono stageU_le).choice
  obtain ⟨w, hw, hsh, hcost⟩ := exists_share C.F hs (fun p => toIntegralFunctional C.F.toPFun (tilePlace E p.2 p.1))
    (fun _ _ _ _ _ _ => le_rfl) (joinDeg Z.F) hJ (hx.mono fun _ h => h.1)
  refine ⟨_, w, hsh, hw, ?_⟩
  have h := le_of_tendsto_of_tendsto hlim (hcost.add (tendsto_div_height K)) (hx.mono fun _ h => h.2)
  linarith

end AbcFoundations.Tiling
