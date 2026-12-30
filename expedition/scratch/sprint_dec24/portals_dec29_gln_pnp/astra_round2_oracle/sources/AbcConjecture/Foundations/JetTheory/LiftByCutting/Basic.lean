module

public import AbcConjecture.Foundations.JetTheory.Order

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.CutLift
open HCone Hadamard

section Cone
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {σ : Type}

theorem finsetBox_congr₂ {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : finsetBoxSum s u = finsetBoxSum s v := by
  rw [finsetBoxSum, finsetBoxSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

theorem finsetBox_pair [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → X) : finsetBoxSum {a, b} u = u a ⊞₂ u b := by
  have perm : ({a, b} : Finset σ).toList.Perm [a, b] := by
    simpa using Finset.toList_insert (s := {b}) (a := a) (by simpa using h)
  rcases List.perm_pair.1 perm with e | e <;> simp [finsetBoxSum, e, box_comm (u b)]

theorem finsetBox_fin_two (u : Fin 2 → X) : finsetBoxSum Finset.univ u = u 0 ⊞₂ u 1 :=
  finsetBox_pair (a := (0 : Fin 2)) (b := 1) (by simp) u

theorem finsetBox_zero {s : Finset σ} {u : σ → X} (h : ∀ i ∈ s, u i = 0) : finsetBoxSum s u = 0 :=
  IsCone.finsetBoxSum₂ (𝒦 := {0}) ⟨rfl, by simp, by simp⟩ h

theorem finsetBox_single {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X} (hu : ∀ i ∈ s, i ≠ a → u i = 0) :
    finsetBoxSum s u = u a := by
  classical
  have flat : FlatCone (Set.range fun c : ℝ≥0 => c • u a) := by
    refine ⟨⟨0, HCone.zero_smul _⟩, ?_, ?_, ?_⟩
    · rintro c _ ⟨b, rfl⟩; exact ⟨c * b, mul_smul _ _ _⟩
    · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩; exact ⟨b + c, (smul_box_smul _ _ _).symm⟩
    · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ z -
      rw [smul_box_smul, coneInner_smul_right, coneInner_smul_right, coneInner_smul_right, NNReal.coe_add, add_mul]
  rw [← Finset.insert_erase ha, finsetBoxSum_insert flat (Finset.notMem_erase a s),
    finsetBox_zero fun i hi => hu i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi), box_zero]
  intro i hi
  rcases eq_or_ne i a with rfl | hne
  · exact ⟨1, one_smul _ _⟩
  · rw [hu i (by rwa [Finset.insert_erase ha] at hi) hne]; exact flat.zero

theorem FlatCone.shuffle {𝒦 : Set X} (h : FlatCone 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦)
    (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.assoc ha hb (h.box _ hc _ hd), ← h.assoc hb hc hd, box_comm b c, h.assoc hc hb hd,
    ← h.assoc ha hc (h.box _ hb _ hd)]

theorem finsetBox_box {𝒦 : Set X} (h : FlatCone 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (hv : ∀ i ∈ s, v i ∈ 𝒦) : finsetBoxSum s u ⊞₂ finsetBoxSum s v = finsetBoxSum s fun i => u i ⊞₂ v i := by
  classical
  have cone : IsCone 𝒦 := ⟨h.zero, h.smul, h.box⟩
  induction s using Finset.induction_on with
  | empty => simp [finsetBoxSum]
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' := fun i hi => hv i (Finset.mem_insert_of_mem hi)
    rw [finsetBoxSum_insert h ha hu, finsetBoxSum_insert h ha hv, finsetBoxSum_insert h ha fun i hi => h.box _ (hu i hi) _ (hv i hi),
      ← ih hu' hv', FlatCone.shuffle h (hu a (by simp)) (cone.finsetBoxSum₂ hu') (hv a (by simp)) (cone.finsetBoxSum₂ hv')]

theorem inner_box_self (ξ x : X) : ip ξ (x ⊞₂ ξ) = ip ξ x + nrm ξ ^ 2 := by
  have h₁ := dist_box_self x ξ
  have h₂ := dist_box_self ξ x
  rw [box_comm ξ x] at h₂
  rw [ip, h₂, nrm_box_sq, coneInner_comm x]
  ring

theorem perp_box {n n' x y : X} (h : n ⊞₂ n' = 0) (hx : ip x n = 0 ∧ ip x n' = 0) (hy : ip y n = 0 ∧ ip y n' = 0) :
    ip (x ⊞₂ y) n = 0 ∧ ip (x ⊞₂ y) n' = 0 := by
  have h₁ := coneInner_box_superadditive n x y
  have h₂ := coneInner_box_superadditive n' x y
  have h₃ := ip_add_ip_nonpos_of_box_eq_zero h (x ⊞₂ y)
  simp only [coneInner_comm n, coneInner_comm n', hx.1, hx.2, hy.1, hy.2] at h₁ h₂
  constructor <;> linarith

theorem nrm_bar_le (u : ℕ → X) (N : ℕ) : (N + 1) * nrm (bar u N) ≤ nrm (boxSum u (N + 1)) := by
  have pos : (0 : ℝ) < N + 1 := by positivity
  have h₁ := (ip_barycenter_variance₂ (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u (fun _ _ => by positivity)
    (by simp; field_simp)).2
  rw [← Finset.mul_sum] at h₁
  change _ * ∑ i ∈ _, ip (u i) (bar u N) = nrm (bar u N) ^ 2 at h₁
  simp only [coneInner_comm _ (bar u N)] at h₁
  have h₂ := (sum_inner_le_inner_boxSum (bar u N) u (N + 1)).trans (le_abs_self _ |>.trans (abs_coneInner_le _ _))
  rcases (nrm_nonneg (bar u N)).eq_or_lt with e | lt
  · rw [← e, mul_zero]; exact nrm_nonneg _
  · refine le_of_mul_le_mul_left ?_ lt
    have : ∑ i ∈ Finset.range (N + 1), ip (bar u N) (u i) = (N + 1) * nrm (bar u N) ^ 2 := by
      rw [← h₁]; field_simp
    nlinarith

theorem bar_neg {ξ : X} {P N : ℕ → X} (opp : ∀ i, N i ⊞₂ P i = 0) (hξ : ∀ i, ip ξ (N i) = 0 ∧ ip ξ (P i) = 0)
    (hN : ∀ i i', i' ≠ i → ip (N i') (N i) = 0 ∧ ip (N i') (P i) = 0) {C : ℝ} (hC : ∀ i, nrm (N i) ^ 2 = C)
    (n : ℕ) : nrm (bar (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ nrm ξ ^ 2 + C / (n + 1) ∧
      dist (bar (fun i => ξ ⊞₂ N i) n) ξ ^ 2 ≤ C / (n + 1) := by
  have par : ∀ {i x}, ip x (N i) = 0 ∧ ip x (P i) = 0 → HCone.Par (N i) (P i) x := fun hx => by
    rw [HCone.Par, hx.1, hx.2, add_zero]
  have sum : ∀ m, (∀ i ≥ m, ip (boxSum (fun i => ξ ⊞₂ N i) m) (N i) = 0 ∧
      ip (boxSum (fun i => ξ ⊞₂ N i) m) (P i) = 0) ∧ ip ξ (boxSum (fun i => ξ ⊞₂ N i) m) = m * nrm ξ ^ 2 ∧
      nrm (boxSum (fun i => ξ ⊞₂ N i) m) ^ 2 = m ^ 2 * nrm ξ ^ 2 + m * C := by
    intro m
    induction m with
    | zero => simp [boxSum]
    | succ m ih =>
      obtain ⟨i₁, i₂, i₃⟩ := ih
      have p₁ := perp_box (opp m) (i₁ m le_rfl) (hξ m)
      refine ⟨fun i hi => perp_box (opp i) (i₁ i (by omega)) (perp_box (opp i) (hξ i) (hN i m (by omega))), ?_⟩
      rw [boxSum, ← HCone.Par.assoc (opp m) (par (i₁ m le_rfl)) (par (hξ m)),
        HCone.Par.inner_box_of_parallel (opp m) (par p₁) (par (hξ m)), inner_box_self, nrm_box_sq, nrm_box_sq, p₁.1, (hξ m).1,
        coneInner_comm _ ξ, i₂, i₃, hC]
      push_cast
      constructor <;> ring
  have pos : (0 : ℝ) < n + 1 := by positivity
  have h₁ : nrm (bar (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ nrm ξ ^ 2 + C / (n + 1) := by
    have := pow_le_pow_left₀ (mul_nonneg pos.le (nrm_nonneg _)) (nrm_bar_le (fun i => ξ ⊞₂ N i) n) 2
    rw [(sum _).2.2, mul_pow] at this
    push_cast at this
    refine le_of_mul_le_mul_left (this.trans_eq ?_) (pow_pos pos 2)
    field_simp
  have h₂ := (bar_spec (fun i => ξ ⊞₂ N i) n).1 ξ
  simp only [coneInner_comm _ ξ, box_comm ξ, inner_box_self, (hξ _).1, zero_add, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h₂
  simp only [box_comm _ ξ] at h₂
  push_cast at h₂
  rw [mul_div_cancel_left₀ _ pos.ne'] at h₂
  exact ⟨h₁, by rw [dist_sq_eq, coneInner_comm]; linarith⟩

theorem bar_congr {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : bar u N = bar v N := by
  refine dist_le_zero.1 (((bar_spec u N).2.2.1 v).trans_eq ?_)
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), dist_self], zero_div]
end Cone

section Ray
variable {K : Type} [Field K] {M M' : FiniteLengthSystem.{0} K}

theorem par_of_keeps {a a' x : M.F} (h : Fil.Opp a a') (hx : Fil.Keeps a a' x) : HCone.Par a a' x :=
  (h.keeps_iff x).1 hx
theorem opp_symm {a a' : M.F} (h : Fil.Opp a a') : Fil.Opp a' a := (box_comm a' a).trans h
theorem isCone_keeps {a a' : M.F} (h : Fil.Opp a a') : IsCone {x | Fil.Keeps a a' x} where
  zero := (h.keeps_iff _).2 (par_zero a a')
  smul c _ hx := (h.keeps_iff _).2 ((par_of_keeps h hx).smul c)
  box _ hx _ hy := (h.keeps_iff _).2 (HCone.Par.box h (par_of_keeps h hx) (par_of_keeps h hy))

theorem near_refl (Ξ x : M.F) : Near Ξ x x := near_of_eq (t := 0) rfl
theorem near_symm {Ξ x y : M.F} (h : Near Ξ x y) : Near Ξ y x := (dRay_comm Ξ y x).trans h
theorem near_trans {Ξ x y z : M.F} (h : Near Ξ x y) (h' : Near Ξ y z) : Near Ξ x z :=
  le_antisymm ((dRay_triangle Ξ x y z).trans_eq (by rw [h, h', add_zero])) (dRay_nonneg Ξ x z)
theorem near_smul {Ξ x y : M.F} (h : Near Ξ x y) (c : ℝ≥0) : Near Ξ (c • x) (c • y) := by
  rw [Near, dRay_smul, h, mul_zero]
theorem dRay_mono {Ξ x y : M.F} {Ξ' x' y' : M'.F}
    (h : ∀ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) ≤ dist (x' ⊞₂ t • Ξ') (y' ⊞₂ t • Ξ')) :
    dRay Ξ x y ≤ dRay Ξ' x' y' := ciInf_mono ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ h
end Ray

section Model
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {Γ Δ Θ : Type}

theorem block_names_on_iff_livesOn {I : Finset Name} {y : W.M.F} : (Blk.names I).LivesOnBlock y ↔ LivesOn I y := by
  rw [Blk.LivesOnBlock, Blk.names, inv_one, one_smul]
theorem block_names_off_iff_livesOff {I : Finset Name} {y : W.M.F} : (Blk.names I).Off W y ↔ LivesOff W I y := by
  rw [Blk.Off, Blk.names, inv_one, one_smul]
theorem block_names_neg_eq_negT (I : Finset Name) : (Blk.names I).neg W = negCoordinateFiltration W I := one_smul _ _
theorem split_union (g : Ren) {I J : Finset Name} (h : Disjoint I J) :
    (Blk.mk g (I ∪ J)).Split ⟨g, I⟩ ⟨g, J⟩ := ⟨g, I, J, h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fixed_of_on {X : Type} [MulAction Ren X] {B : Blk} {y : X} (hy : B.LivesOnBlock y) {γ : Ren}
    (h₁ : ∀ ω, B.var (γ.1 ω) ω) (h₂ : ∀ a b, B.cov a b → B.cov (γ.1 a) (γ.1 b)) : γ • y = y := by
  obtain ⟨J, hJ⟩ := (B.g⁻¹ * γ * B.g).2
  have ren : Renaming (B.g⁻¹ * γ * B.g).1 (J \ B.I) := by
    refine ⟨fun ω => funext fun n => ?_, fun ω ω' e => funext fun n => ?_⟩
    · by_cases hn : n.1 ∈ B.I
      · simpa using congrFun (h₁ (B.g.1 ω)) ⟨n.1, hn⟩
      · exact congrFun (hJ.1 ω) ⟨n.1, fun hJ => n.2 (Finset.mem_sdiff.2 ⟨hJ, hn⟩)⟩
    · obtain ⟨hnJ, hnI⟩ := Finset.mem_sdiff.1 n.2
      let ω₁ : NameSampleSpace := fun m => if m ∈ B.I then ω' m else ω m
      have e₁ := congrFun (h₂ (B.g.1 ω) (B.g.1 ω₁) (funext fun m => by simp [ω₁, m.2])) ⟨n.1, hnI⟩
      have e₂ := congrFun (hJ.2 ω₁ ω' (funext fun m => by
        by_cases hm : m.1 ∈ B.I
        · simp [ω₁, hm]
        · simpa [ω₁, hm] using congrFun e ⟨m.1, Finset.mem_sdiff.2 ⟨m.2, hm⟩⟩)) ⟨n.1, hnJ⟩
      exact e₁.trans e₂
  have := hy _ _ ren Finset.disjoint_sdiff
  rw [mul_smul, mul_smul, smul_inv_smul] at this
  exact smul_left_cancel _ this

variable [W.IsDense]
theorem par_top {B : Blk} {y : W.M.F} (h : B.LivesOnBlock y) : HCone.Par (B.top W) (B.neg W) y :=
  par_of_keeps B.opp (Blk.keeps_on h)
omit [W.IsDense] in
theorem neg_top (B : Blk) : B.neg W ⊞₂ B.top W = 0 := opp_symm B.opp

theorem inner_box_eq_of_indep_of_inN {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : InInvariantPolarCone x) (hx : Fix Z x)
    (hy : Fix Z' y) (hu : Fix Z' u) : ip (x ⊞₂ y) u = ip y u := by
  simpa using (N_prod_var h hN (x' := 0) (fun p _ => (coneInner_zero_left p).le) (by simpa using hN) hx
    (cone_fix Z).1.zero hy hu).2.1

theorem dRay_rest {I J : Finset Name} (hd : Disjoint J I) {Ξ Ξ₂ x y : W.M.F} (hN : InInvariantPolarCone Ξ₂) (h₂ : LivesOn J Ξ₂)
    (hΞ : LivesOn I Ξ) (hx : LivesOn I x) (hy : LivesOn I y) : dRay (Ξ ⊞₂ Ξ₂) x y = dRay Ξ x y := by
  refine iInf_congr fun t => ?_
  have on : (Blk.names J).LivesOnBlock (t • Ξ₂) := block_names_on_iff_livesOn.2 ((cone_livesOn J).1.smul t _ h₂)
  have off : ∀ {z : W.M.F}, LivesOn I z → (Blk.names J).Off W z := fun hz => block_names_off_iff_livesOff.2 (hz.off hd)
  have hΞ' := (cone_livesOn I).1.smul t _ hΞ
  have e : ∀ {z : W.M.F}, LivesOn I z → z ⊞₂ t • (Ξ ⊞₂ Ξ₂) = t • Ξ₂ ⊞₂ (z ⊞₂ t • Ξ) := fun {z} hz => by
    rw [box_comm z (t • Ξ), (N_cancel (hN.smul t) on (off hΞ') (off hz)).2, smul_box, box_comm (t • Ξ), box_comm z]
  rw [e hx, e hy]
  exact (N_cancel (hN.smul t) on (off ((cone_livesOn I).1.box _ hx _ hΞ'))
    (off ((cone_livesOn I).1.box _ hy _ hΞ'))).1
end Model

end AbcFoundations.JetTheory.CutLift
