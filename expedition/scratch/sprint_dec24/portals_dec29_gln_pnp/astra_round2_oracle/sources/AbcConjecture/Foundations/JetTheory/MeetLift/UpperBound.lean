module

public import AbcConjecture.Foundations.JetTheory.MeetLift.Digits

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MeetLift
open HCone Hadamard

section Seq
variable {Γ : Type} [Fintype Γ]
def UnifSeq (E : ℕ → NameSampleSpace → Γ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ), Unif fun ω α => E (i α) ω
variable {E : ℕ → NameSampleSpace → Γ} (hE : UnifSeq E)
include hE
theorem UnifSeq.pair {a b : ℕ} (h : a ≠ b) : Unif (pair (E a) (E b)) :=
  unif_equiv (hE (Fin 2) ⟨![a, b], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h, h.symm]⟩) (finTwoArrowEquiv Γ)
theorem UnifSeq.exists_iid : ∃ g, IsIidOver (E 0) (fun i => E (i + 1)) g := by
  choose g hg using fun i : ℕ =>
    exists_conj (hE.pair (a := 0) (b := 1) (by simp)) (hE.pair (a := 0) (b := i + 1) (by simp))
  refine ⟨g, fun i => congrArg (Prod.fst ∘ ·) (hg i), fun i => congrArg (Prod.snd ∘ ·) (hg i), fun i => ?_⟩
  refine (indep_rest (E := fun α : Fin (i + 2) => E α) (hE _ Fin.valEmbedding) (Fin.last _)).mono (fun _ _ e => e)
    fun _ _ e => Prod.ext ?_ (funext fun l => ?_)
  · exact congrFun e ⟨0, (Fin.last_pos).ne⟩
  · exact congrFun e ⟨⟨l + 1, by omega⟩, by simp [Fin.ext_iff]; omega⟩
end Seq

section Meet
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
omit [AddCommGroup Γ] in
theorem UnifSeq.tendsto_bar {E : ℕ → NameSampleSpace → Γ} (hE : UnifSeq E) {z : (NameSampleSpace → Γ) → (NameSampleSpace → Γ) → W.M.F}
    (hz : ∀ (g : Ren) L L', Unif (JetTheory.pair L L') → g • z L L' = z (variableMap₂ g L) (variableMap₂ g L')) :
    Tendsto (bar fun i => z (E 0) (E (i + 1))) atTop (𝓝 (prZ (E 0) (z (E 0) (E 1)))) := by
  obtain ⟨g, hg⟩ := hE.exists_iid
  have h01 := hE.pair (a := 0) (b := 1) (by simp)
  have fix : Fix (JetTheory.pair (E 0) (E (0 + 1))) (z (E 0) (E 1)) := fun g e => by
    rw [hz g _ _ h01, show variableMap₂ g (E 0) = E 0 from congrArg (Prod.fst ∘ ·) e,
      show variableMap₂ g (E 1) = E 1 from congrArg (Prod.snd ∘ ·) e]
  have := (mean_var hg fix).2
  simp only [hz _ _ _ h01, hg.keep] at this
  exact this.congr fun N => bar_congr fun i _ => congrArg _ (hg.move i)
def uPt (c : ℝ≥0) (y : (NameSampleSpace → Γ) → W.M.F) (L L' : NameSampleSpace → Γ) : W.M.F := y L' ⊞₂ c • FZ W fun ω => L ω + L' ω
theorem g_uPt {y : (NameSampleSpace → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) (g : Ren) (L L' : NameSampleSpace → Γ) (h : Unif (pair L L')) :
    g • uPt c y L L' = uPt c y (variableMap₂ g L) (variableMap₂ g L') := by
  rw [uPt, g_box, smul_comm, hy g _ (unif_snd h), smul_varFiltration g (unif_snd (unif_add h)).1]
  rfl
theorem UnifSeq.tendsto_meet {E : ℕ → NameSampleSpace → Γ} (hE : UnifSeq E) {y : (NameSampleSpace → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) :
    Tendsto (bar fun i => uPt c y (E 0) (E (i + 1))) atTop (𝓝 (meet W c y (E 0))) := by
  rw [meet_eq hy c (hE.pair (a := 0) (b := 1) (by simp))]
  exact hE.tendsto_bar (g_uPt hy c)
end Meet

variable {p : ℕ} [Fact p.Prime] {W : ResData p} {n : ℕ}
theorem digit_zero_zero : dig p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by simp [dig]
theorem digit_zero_one : dig p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow n.succ_ne_zero (Fact.out : p.Prime).one_lt⟩
  simp [dig, ZMod.val_one]
def yPt (D : Digits W) (c : ℝ≥0) (β : ℕ → ℝ → ℝ≥0) (L L' : NameSampleSpace → ZMod (p ^ n)) : W.M.F :=
  DigitVectorSum D β (digitEquiv p n ∘ L') ⊞₂ DigitVectorSum D (fun _ _ => c) fun ω => digitEquiv p n (L ω) + digitEquiv p n (L' ω)

variable [W.IsDense] (D : Digits W) (c : ℝ≥0) {β : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, IsBoundedBorelProfile p (β i))
omit [W.IsDense] in
theorem unif_digits {L L' : NameSampleSpace → ZMod (p ^ n)} (h : Unif (pair L L')) :
    Unif (pair (digitEquiv p n ∘ L) (digitEquiv p n ∘ L')) := unif_equiv h ((digitEquiv p n).prodCongr (digitEquiv p n))
omit [W.IsDense] in
theorem digitVectorSum_digitEquiv (β : ℕ → ℝ → ℝ≥0) (L : NameSampleSpace → ZMod (p ^ n)) : DigitVectorSum D β (digitEquiv p n ∘ L) = digitSum D n β L := by
  rw [DigitVectorSum, ← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]
omit [W.IsDense] in
theorem yPt_eq (β : ℕ → ℝ → ℝ≥0) (L L' : NameSampleSpace → ZMod (p ^ n)) : yPt D c β L L' =
    finsetBoxSum (Finset.range n) (fun i => D.band (β i) (dig p i ∘ L')) ⊞₂
      finsetBoxSum (Finset.range n) fun i => D.band (fun _ => c) fun ω => dig p i (L ω) + dig p i (L' ω) := by
  rw [yPt, digitVectorSum_digitEquiv]
  exact congrArg _ (digitVectorSum_eq_boxF D fun _ => rfl)
include hβ
theorem g_yPt (g : Ren) (L L' : NameSampleSpace → ZMod (p ^ n)) (h : Unif (pair L L')) :
    g • yPt D c β L L' = yPt D c β (variableMap₂ g L) (variableMap₂ g L') := by
  rw [yPt, g_box]
  exact congrArg₂ _ ((isNormalPoint_digitVectorSum D hβ).eqv g _ (unif_snd (unif_digits h)))
    ((isNormalPoint_digitVectorSum D fun _ => IsBoundedBorelProfile.const c).eqv g _ (unif_snd (unif_add (unif_digits h))))
theorem proj_yPt_eq_digitSum {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hϱ : ∀ i μ, β i μ ≤ ϱ) {L L' : NameSampleSpace → ZMod (p ^ n)} (h : Unif (pair L L')) :
    prZ L (yPt D c β L L') = digitSum D n ((fun _ _ => c) ⊓ β) L := by
  rw [← digitVectorSum_digitEquiv, ← proj_digitVectorSum_box_eq_inf D hβ (fun _ => IsBoundedBorelProfile.const c) h0 hϱ (unif_digits h)]
  exact proj_congr_of_funOf (fun _ _ e => (digitEquiv p n).injective e) (fun _ _ e => congrArg (digitEquiv p n) e) _

theorem near_uPt (hp : 3 ≤ p) {x : UniformVariablePoint W (n + 1)} (hx : Eqv x)
    (near : ∀ L, Unif L → Near (ResidueFiltrationSum W (n + 1) L) (x L) (digitSum D (n + 1) β L)) {L L' : NameSampleSpace → ZMod (p ^ (n + 1))}
    (h : Unif (pair L L')) : Near (XiV W (n + 1) ![L, L']) (uPt c x L L') (yPt D c β L L') := by
  have hE : Unif fun ω α => ![L, L'] α ω := by
    convert unif_equiv h (finTwoArrowEquiv _).symm using 1
    funext ω α
    fin_cases α <;> rfl
  have hS := unif_snd (unif_add h)
  have e₀ : lin (!![0, 1; 1, 1] 0) ![L, L'] = L' := by funext ω; simp [lin]
  have e₁ : lin (!![0, 1; 1, 1] 1) ![L, L'] = fun ω => L ω + L' ω := by funext ω; simp [lin]
  have := chart (D := D) hE !![0, 1; 1, 1] (by simp [Matrix.isUnit_iff_isUnit_det]) ![β, fun _ _ => c]
    (Fin.forall_fin_two.2 ⟨hβ, fun _ => IsBoundedBorelProfile.const c⟩) ![x L', c • FZ W fun ω => L ω + L' ω]
    (Fin.forall_fin_two.2 ⟨e₀.symm ▸ hx.fix (unif_snd h), e₁.symm ▸ (cone_fix _).1.smul c _ (fix_varFiltration hS.1)⟩)
    (Fin.forall_fin_two.2 ⟨e₀.symm ▸ near L' (unif_snd h), e₁.symm ▸ near_of_eq (t := 0) ?_⟩) hp
  · rw [finsetBoxSum_two, finsetBoxSum_two] at this
    have d₀ : ∀ i, digitOfLinearForm i (!![0, 1; 1, 1] 0) ![L, L'] = dig p i ∘ L' := fun i => by
      funext ω
      simp [digitOfLinearForm, lin, digit_zero_zero, digit_zero_one]
    have d₁ : ∀ i, digitOfLinearForm i (!![0, 1; 1, 1] 1) ![L, L'] = fun ω => dig p i (L ω) + dig p i (L' ω) := fun i => by
      funext ω
      simp [digitOfLinearForm, lin, digit_zero_one]
    simp only [d₀, d₁] at this
    rw [yPt_eq]
    exact this
  · have const : (fun _ _ => c : ℕ → ℝ → ℝ≥0) = c • fun _ => 1 := by
      funext i μ
      simp
    change (c • FZ W _) ⊞₂ _ = digitSum D _ (fun _ _ => c) _ ⊞₂ _
    rw [const, (digitSum_add (γ := fun _ => 1) (fun _ => IsBoundedBorelProfile.const 1) hβ c hS).2.1, digitSum_one hS]

omit [W.IsDense] in
theorem keeps_yPt {Ξ Ξ' : W.M.F} (opp : Fil.Opp Ξ Ξ') {L L' : NameSampleSpace → ZMod (p ^ n)} (h : Unif (pair L L'))
    (keeps : ∀ i < n, ∀ y, Fix (pair (dig p i ∘ L) (dig p i ∘ L')) y → Fil.Keeps Ξ Ξ' y) :
    Fil.Keeps Ξ Ξ' (yPt D c β L L') := by
  have cone := (fibCone_keeps W.mass opp).cone
  have unif : ∀ i < n, Unif (pair (dig p i ∘ L) (dig p i ∘ L')) := fun i hi => unif_pair_iff.2
    ⟨(unif_fst h).comp (balanced_digit hi), (unif_snd h).comp (balanced_digit hi),
      (indep_of_unif h).mono (fun _ _ e => congrArg (dig p i) e) fun _ _ e => congrArg (dig p i) e⟩
  rw [yPt_eq]
  refine cone.box _ (cone.finsetBoxSum₂ fun i hi => ?_) _ (cone.finsetBoxSum₂ fun i hi => ?_) <;> rw [Finset.mem_range] at hi
  · exact keeps i hi _ (((D.eqv _ (hβ i)).fix (unif_snd (unif i hi))).mono fun _ _ e => congrArg Prod.snd e)
  · exact keeps i hi _ (((D.eqv _ (IsBoundedBorelProfile.const c)).fix (unif_snd (unif_add (unif i hi)))).mono
      fun _ _ e => congrArg (fun z : ZMod p × ZMod p => z.1 + z.2) e)

omit hβ in
include D in
theorem dRay_eq_dRay_residueFiltrationSum {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → NameSampleSpace → ZMod (p ^ n)} (hE : Unif fun ω α => E α ω)
    (a : σ) {x y : W.M.F} (hx : Fix (E a) x) (hy : Fix (E a) y) :
    dRay (XiV W n E) x y = dRay (ResidueFiltrationSum W n (E a)) x y := by
  obtain ⟨unif, ind⟩ := unif_pi_iff.1 hE
  have basic : ∀ α, InInvariantPolarCone (ResidueFiltrationSum W n (E α)) ∧ Fix (E α) (ResidueFiltrationSum W n (E α)) := fun α => by
    obtain ⟨Z, -, hZ⟩ := exists_indep Unit (unif α).1
    obtain ⟨B, hB, -⟩ := (unif α).exists_blk hZ.symm
    exact (xi_opp (D := D) (unif α) hB).2.1
  obtain ⟨𝒦, flat, mem, inN⟩ := N_flat ind basic
  rw [XiV, ← Finset.insert_erase (Finset.mem_univ a), finsetBoxSum_insert flat (Finset.notMem_erase a _) fun α _ => mem α]
  refine dRay_cancel (indep_rest hE a).symm (inN _ ((isCone_of_flat flat).finsetBoxSum₂ fun α _ => mem α))
    ((cone_fix _).1.finsetBoxSum₂ fun α hα => (basic α).2.mono fun _ _ e => ?_) (basic a).2 hx hy
  exact congrFun e ⟨α, (Finset.mem_erase.1 hα).1⟩

theorem upper (hp : 3 ≤ p) {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hϱ : ∀ i μ, β i μ ≤ ϱ) {x : UniformVariablePoint W (n + 1)} (hx : Eqv x)
    (near : ∀ L, Unif L → Near (ResidueFiltrationSum W (n + 1) L) (x L) (digitSum D (n + 1) β L))
    {E : ℕ → NameSampleSpace → ZMod (p ^ (n + 1))} (hE : UnifSeq E) :
    nrm (meet W c x (E 0)) ^ 2 +
      dRay (ResidueFiltrationSum W (n + 1) (E 0)) (meet W c x (E 0)) (digitSum D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 ≤
        nrm (digitSum D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 := by
  have h01 := hE.pair (a := 0) (b := 1) (by simp)
  have lim := hE.tendsto_bar (g_yPt D c hβ)
  rw [proj_yPt_eq_digitSum D c hβ h0 hϱ h01] at lim
  refine ray_bound_lim (hE.tendsto_meet hx c) lim fun N => ?_
  have hN : Unif fun ω (α : Fin (N + 2)) => E α ω := hE _ Fin.valEmbedding
  obtain ⟨Z, -, hZ⟩ := exists_indep Unit hN.1
  obtain ⟨B, hB, -⟩ := hN.exists_blk hZ.symm
  obtain ⟨Ξ', opp, -, -, -, keeps⟩ := exists_residueRay_opposite (W := W) (E := fun α : Fin (N + 2) => E α) hN hB
  refine ⟨_, Ξ', opp, fun i hi => ⟨?_, ?_⟩, (dRay_eq_dRay_residueFiltrationSum D hN 0 ((meet_eqv hx c).fix (unif_fst h01))
    ((isNormalPoint_digitSum fun i => (IsBoundedBorelProfile.const c).min (hβ i).1).eqv.fix (unif_fst h01))).ge⟩
  · exact keeps_yPt D c hβ opp (hE.pair (by simp)) fun m hm y hy => keeps m hm y
      (hy.mono fun _ _ e => Prod.ext (congrFun e 0) (congrFun e ⟨i + 1, by omega⟩))
  · have h := hE.pair (a := 0) (b := i + 1) (by simp)
    let ι : Fin 2 ↪ Fin (N + 2) := ⟨![0, ⟨i + 1, by omega⟩], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff]⟩
    have fix : ∀ z : (NameSampleSpace → ZMod (p ^ (n + 1))) → (NameSampleSpace → ZMod (p ^ (n + 1))) → W.M.F,
        (∀ (g : Ren) L L', Unif (pair L L') → g • z L L' = z (variableMap₂ g L) (variableMap₂ g L')) →
        Fix (fun ω b => E (ι b) ω) (z (E 0) (E (i + 1))) := fun z hz g e => by
      rw [hz g _ _ h, show variableMap₂ g (E 0) = E 0 from congrArg (fun f ω => f ω 0) e,
        show variableMap₂ g (E (i + 1)) = E (i + 1) from congrArg (fun f ω => f ω 1) e]
    refine (near_sub (E := fun α : Fin (N + 2) => E α) hN ι (fix _ (g_uPt hx c)) (fix _ (g_yPt D c hβ))).2 ?_
    convert near_uPt D c hβ hp hx near h using 2
    funext b
    fin_cases b <;> rfl

end AbcFoundations.JetTheory.MeetLift
