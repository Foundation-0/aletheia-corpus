module

public import AbcConjecture.Foundations.JetTheory.BlockGradings
public import AbcConjecture.Foundations.JetTheory.Rigidity
import AbcConjecture.Foundations.JetTheory.OrthogonalCopies.Independence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {Γ Δ Θ : Type}

theorem InInvariantPolarCone.mean {x : W.M.F} (h : InInvariantPolarCone x) : x.mean = 0 := mean_eq_zero_of_inInvariantPolarCone h
theorem party_inN_F_of_plus {x : LeveledPartitionParty Name} (h : x.Plus) : InInvariantPolarCone (W.F x) := inInvariantPolarCone_of_plus h
theorem inInvariantPolarCone_variableFiltration {Z : NameSampleSpace → Γ} (h : Loc Z) : InInvariantPolarCone (FZ W Z) := party_inN_F_of_plus (plus_F h)
theorem Blk.inN (B : Blk) : InInvariantPolarCone (B.top W) ∧ InInvariantPolarCone (B.neg W) := by
  refine ⟨party_inN_F_of_plus ?_, (party_inN_F_of_plus ⟨B.I, LeveledPartitionParty.isOn_variablePartition le_top⟩).g B.g⟩
  rw [Blk.var, ← LeveledPartitionParty.move_F]
  exact LeveledPartitionParty.Plus.move ⟨B.I, LeveledPartitionParty.isOn_F le_rfl⟩ B.g.2
set_option linter.unusedVariables false in
theorem inInvariantPolarCone_smul_box_smul {x x' : W.M.F} (h : InInvariantPolarCone x) (h' : InInvariantPolarCone x') (h'' : InInvariantPolarCone (x ⊞₂ x'))
    (h0 : ∀ p : W.M.F, IsRenamingInvariant p → ip x p = 0 ∧ ip x' p = 0) (a b : ℝ≥0) : InInvariantPolarCone (a • x ⊞₂ b • x') := fun p hp => by
  have := h'' p hp
  rw [coneInner_comm] at this ⊢
  exact (inner_smul_box_smul_eq_zero ((coneInner_comm _ _).trans (h0 p hp).1) ((coneInner_comm _ _).trans (h0 p hp).2) this a b).le

private theorem par_of_keeps {a a' x : W.M.F} (h : Fil.Opp a a') (hx : Fil.Keeps a a' x) : Par a a' x :=
  (h.keeps_iff x).1 hx
private theorem inner_box_smul_grading_end {a a' x p : W.M.F} (h : Fil.Opp a a') (hx : Par a a' x) (hp : Par a a' p) (c : ℝ≥0) :
    ip (x ⊞₂ c • a) p = ip x p + c * ip a p := by
  rw [coneInner_comm, Par.inner_box_of_parallel (opp_smul h c) (hx.smul_left c) (hp.smul_left c), coneInner_smul_right, coneInner_comm p, coneInner_comm p]
theorem Near.inN {Ξ Ξ' x y : W.M.F} (hΞ : Fil.Opp Ξ Ξ') (hy : Fil.Keeps Ξ Ξ' y) (h : Near Ξ x y) (hN : InInvariantPolarCone y)
    (hk : ∀ p : W.M.F, IsRenamingInvariant p → Fil.Keeps Ξ Ξ' p ∧ ip Ξ p = 0) (t : ℝ≥0) : InInvariantPolarCone (x ⊞₂ t • Ξ) := fun p hp => by
  have py := par_of_keeps hΞ hy
  have kept : Fil.Keeps Ξ Ξ' (y ⊞₂ t • Ξ) := (hΞ.keeps_iff _).2 (Par.box hΞ py ((par_self hΞ).smul t))
  have near : dRay Ξ (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) = 0 := by
    have lim := (tendsto_dRay Ξ x y).comp (tendsto_atTop_mono (fun s => le_add_self (a := s) (b := t)) tendsto_id)
    rw [h] at lim
    refine tendsto_nhds_unique (tendsto_dRay Ξ _ _) ?_
    simpa only [box_smul_smul, Function.comp_def] using lim
  have := inner_le_inner_add_dRay_mul_norm (x := x ⊞₂ t • Ξ) hΞ kept (hk p hp).1
  rw [near, zero_mul, add_zero, inner_box_smul_grading_end hΞ py (par_of_keeps hΞ (hk p hp).1), (hk p hp).2, mul_zero,
    add_zero] at this
  exact this.trans (hN p hp)

variable [W.IsDense]
theorem ind {I : Finset Name} {U : W.M.Sub Unit} (hU : U ∈ stepsOn LeveledPartitionParty.Plus W.F I) {ι : Type} [Fintype ι]
    {S : W.M.Sub ι} (hS : SubOff W I S) :
    FiniteLengthSystem.lg (M := W.M) (S ⊓ PP.Sub.pow ι U) = FiniteLengthSystem.lg S * FiniteLengthSystem.lg U := length_inf_pow_of_subOff hU hS
theorem inner_eq_zero_of_on_of_off {B : Blk} {x y : W.M.F} (hN : InInvariantPolarCone x) (hx : B.LivesOnBlock x) (hy : B.Off W y) : ip x y = 0 := by
  rw [← inner_smul_invariant B.g⁻¹, inner_eq_zero_of_livesOn_livesOff (hN.g _) hx hy]
theorem inner_eq_zero_of_inN_of_livesOn {I I' : Finset Name} (hd : Disjoint I I') {x y : W.M.F} (hN : InInvariantPolarCone x) (hx : LivesOn I x)
    (hy : LivesOn I' y) : ip x y = 0 := inner_eq_zero_of_livesOn_livesOff hN hx (hy.off hd)
theorem N_var {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : InInvariantPolarCone x) (hx : Fix Z x)
    (hy : Fix Z' y) : ip x y = 0 :=
  let ⟨_, hB, hB'⟩ := h.exists_blk
  inner_eq_zero_of_on_of_off hN (hx.on hB) (hy.off hB')
omit [W.IsDense] in
private theorem IsRenamingInvariant.livesOn {p : W.M.F} (hp : IsRenamingInvariant p) : LivesOn ∅ p := fun g _ _ _ => hp g
private theorem IsRenamingInvariant.off {p : W.M.F} (hp : IsRenamingInvariant p) (B : Blk) : B.Off W p := by
  rw [Blk.Off, hp]
  exact hp.livesOn.off (Finset.disjoint_empty_right _)
theorem InInvariantPolarCone.inner_eq_zero_of_invariant {x p : W.M.F} (hN : InInvariantPolarCone x) (hx : OnFin x) (hp : IsRenamingInvariant p) : ip x p = 0 :=
  let ⟨I, hI⟩ := hx
  inner_eq_zero_of_inN_of_livesOn (Finset.disjoint_empty_right I) hN hI hp.livesOn
omit [W.IsDense] in
private theorem isCone_ray (x : W.M.F) : IsCone (Set.range fun c : ℝ≥0 => c • x) where
  zero := ⟨0, HCone.zero_smul x⟩
  smul := by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩
  box := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (smul_box_smul a b x).symm⟩
private theorem prod_ray {B : Blk} {x y y' : W.M.F} (hN : InInvariantPolarCone x) (hx : B.LivesOnBlock x) (hy : B.Off W y) (hy' : B.Off W y')
    (a b : ℝ≥0) : dist (a • x ⊞₂ y) (b • x ⊞₂ y') ^ 2 = dist (a • x) (b • x) ^ 2 + dist y y' ^ 2 ∧
    ip (a • x ⊞₂ y) (b • x ⊞₂ y') = ip (a • x) (b • x) + ip y y' ∧
    (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a • x ⊞₂ b • x) ⊞₂ (y ⊞₂ y') :=
  prod_cones (isCone_ray x) B.cone_off.1
    (by rintro _ ⟨c, rfl⟩ z hz; rw [coneInner_smul_left, inner_eq_zero_of_on_of_off hN hx hz, mul_zero]) ⟨a, rfl⟩ ⟨b, rfl⟩ hy hy'
private theorem inner_box_eq_of_on_of_off {B : Blk} {x y u : W.M.F} (hN : InInvariantPolarCone x) (hx : B.LivesOnBlock x) (hy : B.Off W y) (hu : B.Off W u) :
    ip (x ⊞₂ y) u = ip y u := by simpa using (prod_ray hN hx hy hu 1 0).2.1
theorem N_cancel {B : Blk} {x y y' : W.M.F} (hN : InInvariantPolarCone x) (hx : B.LivesOnBlock x) (hy : B.Off W y) (hy' : B.Off W y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  ⟨(sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by simpa using (prod_ray hN hx hy hy' 1 1).1),
    by simpa using (prod_ray hN hx hy hy' 1 0).2.2.symm⟩
theorem N_cancel_var {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Indep Z Z') {x y y' : W.M.F} (hN : InInvariantPolarCone x) (hx : Fix Z x)
    (hy : Fix Z' y) (hy' : Fix Z' y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  let ⟨_, hB, hB'⟩ := h.exists_blk
  N_cancel hN (hx.on hB) (hy.off hB') (hy'.off hB')
theorem N_box {B : Blk} {x y : W.M.F} (hN : InInvariantPolarCone x) (hx : B.LivesOnBlock x) (hy : B.Off W y) (hN' : InInvariantPolarCone y) :
    InInvariantPolarCone (x ⊞₂ y) := fun p hp => (inner_box_eq_of_on_of_off hN hx hy (hp.off B)).trans_le (hN' p hp)
theorem N_box_var {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : InInvariantPolarCone x) (hx : Fix Z x)
    (hy : Fix Z' y) : pr0 (x ⊞₂ y) = pr0 y ∧ (InInvariantPolarCone y → InInvariantPolarCone (x ⊞₂ y)) :=
  let ⟨B, hB, hB'⟩ := h.exists_blk
  ⟨proj_congr isCone_isRenamingInvariant.1 isCone_isRenamingInvariant.2 fun _ hp => inner_box_eq_of_on_of_off hN (hx.on hB) (hy.off hB') (IsRenamingInvariant.off hp B),
    N_box hN (hx.on hB) (hy.off hB')⟩
theorem N_prod {B : Blk} {𝒦 : Set W.M.F} (h𝒦 : IsCone 𝒦) (hN : ∀ x ∈ 𝒦, InInvariantPolarCone x ∧ B.LivesOnBlock x) {x x' y y' : W.M.F}
    (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : B.Off W y) (hy' : B.Off W y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    ip (x ⊞₂ y) (x' ⊞₂ y') = ip x x' + ip y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  prod_cones h𝒦 B.cone_off.1 (fun x hx _ hy => inner_eq_zero_of_on_of_off (hN x hx).1 (hN x hx).2 hy) hx hx' hy hy'
theorem N_prod_var {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Indep Z Z') {x x' y y' : W.M.F} (hN : InInvariantPolarCone x) (hN' : InInvariantPolarCone x')
    (hN'' : InInvariantPolarCone (x ⊞₂ x')) (hx : Fix Z x) (hx' : Fix Z x') (hy : Fix Z' y) (hy' : Fix Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    ip (x ⊞₂ y) (x' ⊞₂ y') = ip x x' + ip y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  obtain ⟨B, hB, hB'⟩ := h.exists_blk
  have flat := flat_pair x x'
  refine N_prod (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ ⟨1, 0, by simp⟩ ⟨0, 1, by simp⟩ (hy.off hB')
    (hy'.off hB')
  rintro _ ⟨a, b, rfl⟩
  exact ⟨inInvariantPolarCone_smul_box_smul hN hN' hN'' (fun p hp => ⟨hN.inner_eq_zero_of_invariant (hx.onFin h.1) hp, hN'.inner_eq_zero_of_invariant (hx'.onFin h.1) hp⟩) a b,
    (cone_on B).1.box _ ((cone_on B).1.smul a _ (hx.on hB)) _ ((cone_on B).1.smul b _ (hx'.on hB))⟩

omit [W.IsDense] in
private theorem exists_blocks_of_indep {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, NameSampleSpace → Γ α} (h : IndepF Z) :
    ∃ B : σ → Blk, ∀ α, (∀ x : W.M.F, Fix (Z α) x → (B α).LivesOnBlock x) ∧
      ∀ β ≠ α, ∀ x : W.M.F, Fix (Z β) x → ∃ J, Disjoint (B α).I J ∧ LivesOn J ((B α).g⁻¹ • x) := by
  obtain ⟨g, I, hI, dep⟩ := h.exists_conj_dependsOn_disjoint_family
  have on : ∀ α (x : W.M.F), Fix (Z α) x → LivesOn (I α) (g⁻¹⁻¹ • x) := fun α x hx => by
    rw [inv_inv]; exact (hx.smul g).livesOn (dep α)
  exact ⟨fun α => ⟨g⁻¹, I α⟩, fun α => ⟨on α, fun β hβ x hx => ⟨I β, hI hβ.symm, on β x hx⟩⟩⟩

private def boxList {σ : Type} (l : List σ) (u : σ → W.M.F) : W.M.F := (l.map u).foldr (· ⊞₂ ·) 0

omit [W.IsDense] in
private theorem smul_boxList {σ : Type} (l : List σ) (u : σ → W.M.F) (c : ℝ≥0) :
    c • boxList l u = boxList l fun α => c • u α := by
  induction l with
  | nil => exact HCone.smul_zero c
  | cons a l ih => exact (smul_box c (u a) (boxList l u)).trans (congrArg _ ih)

omit [W.IsDense] in
private theorem boxList_mem {σ : Type} {𝒦 : Set W.M.F} (h : IsCone 𝒦) {l : List σ} {u : σ → W.M.F}
    (hu : ∀ α ∈ l, u α ∈ 𝒦) : boxList l u ∈ 𝒦 := by
  induction l with
  | nil => exact h.zero
  | cons a l ih => exact h.box _ (hu a List.mem_cons_self) _ (ih fun α hα => hu α (List.mem_cons_of_mem a hα))

omit [W.IsDense] in
private theorem boxList_single {σ : Type} {l : List σ} (hl : l.Nodup) {u : σ → W.M.F} {a : σ}
    (hu : ∀ β ≠ a, u β = 0) : (a ∈ l → boxList l u = u a) ∧ (a ∉ l → boxList l u = 0) := by
  induction l with
  | nil => exact ⟨by simp, fun _ => rfl⟩
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
    have e : boxList (b :: l) u = u b ⊞₂ boxList l u := rfl
    rcases eq_or_ne b a with rfl | hne
    · exact ⟨fun _ => by rw [e, (ih hl).2 hb, box_zero], by simp⟩
    · simpa [e, hu b hne, hne.symm] using ih hl

private theorem prod_list {σ : Type} {B : σ → Blk} {𝒦 : σ → Set W.M.F} (h𝒦 : ∀ α, IsCone (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, InInvariantPolarCone x ∧ (B α).LivesOnBlock x) (off : ∀ α β, β ≠ α → ∀ x ∈ 𝒦 β, (B α).Off W x)
    {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) {l : List σ} (hl : l.Nodup) :
    InInvariantPolarCone (boxList l x) ∧ dist (boxList l x) (boxList l x') ^ 2 = (l.map fun α => dist (x α) (x' α) ^ 2).sum ∧
      ip (boxList l x) (boxList l x') = (l.map fun α => ip (x α) (x' α)).sum ∧
      boxList l x ⊞₂ boxList l x' = boxList l fun α => x α ⊞₂ x' α := by
  induction l with
  | nil => exact ⟨fun p _ => (coneInner_zero_left p).le, by simp [boxList], coneInner_zero_left _, box_zero _⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨i₁, i₂, i₃, i₄⟩ := ih hl
    have rest : ∀ u : σ → W.M.F, (∀ α, u α ∈ 𝒦 α) → (B a).Off W (boxList l u) := fun u hu =>
      boxList_mem (B a).cone_off.1 fun β hβ => off a β (fun e => ha (e ▸ hβ)) _ (hu β)
    obtain ⟨p₁, p₂, p₃⟩ := N_prod (h𝒦 a) (hN a) (hx a) (hx' a) (rest x hx) (rest x' hx')
    rw [i₂] at p₁
    rw [i₃] at p₂
    rw [i₄] at p₃
    exact ⟨N_box (hN a _ (hx a)).1 (hN a _ (hx a)).2 (rest x hx) i₁, p₁, p₂, p₃⟩

private theorem prod_univ {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, NameSampleSpace → Γ α} (h : IndepF Z)
    {𝒦 : σ → Set W.M.F} (h𝒦 : ∀ α, IsCone (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, InInvariantPolarCone x ∧ Fix (Z α) x)
    {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) :
    InInvariantPolarCone (finsetBoxSum Finset.univ x) ∧ dist (finsetBoxSum Finset.univ x) (finsetBoxSum Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      ip (finsetBoxSum Finset.univ x) (finsetBoxSum Finset.univ x') = ∑ α, ip (x α) (x' α) ∧
      finsetBoxSum Finset.univ x ⊞₂ finsetBoxSum Finset.univ x' = finsetBoxSum Finset.univ fun α => x α ⊞₂ x' α := by
  obtain ⟨B, hB⟩ := exists_blocks_of_indep (W := W) h
  simp only [← Finset.sum_map_toList]
  exact prod_list h𝒦 (fun α y hy => ⟨(hN α y hy).1, (hB α).1 y (hN α y hy).2⟩)
    (fun α β hβ y hy => let ⟨_, hd, hJ⟩ := (hB α).2 β hβ y (hN β y hy).2; hJ.off hd) hx hx'
    (Finset.nodup_toList _)

private theorem isCone_boxSum_univ {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, NameSampleSpace → Γ α} (h : IndepF Z)
    {𝒦 : σ → Set W.M.F} (h𝒦 : ∀ α, IsCone (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, InInvariantPolarCone x ∧ Fix (Z α) x) :
    IsCone {y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = finsetBoxSum Finset.univ x} := by
  have smul : ∀ (c : ℝ≥0) (x : σ → W.M.F), c • finsetBoxSum Finset.univ x = finsetBoxSum Finset.univ fun α => c • x α :=
    fun c x => smul_boxList _ x c
  refine ⟨⟨fun _ => 0, fun α => (h𝒦 α).zero, by simpa using smul 0 fun _ => 0⟩, ?_, ?_⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (h𝒦 α).smul c _ (hx α), smul c x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (h𝒦 α).box _ (hx α) _ (hx' α), (prod_univ h h𝒦 hN hx hx').2.2.2⟩

theorem N_prodF {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, NameSampleSpace → Γ α} {Z' : NameSampleSpace → Δ} (h : IndepF Z)
    (h' : Indep (fun ω α => Z α ω) Z') {𝒦 : σ → Set W.M.F} (h𝒦 : ∀ α, IsCone (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, InInvariantPolarCone x ∧ Fix (Z α) x) {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α)
    {y y' : W.M.F} (hy : Fix Z' y) (hy' : Fix Z' y') :
    InInvariantPolarCone (finsetBoxSum Finset.univ x) ∧
    dist (finsetBoxSum Finset.univ x ⊞₂ y) (finsetBoxSum Finset.univ x' ⊞₂ y') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 + dist y y' ^ 2 ∧
    ip (finsetBoxSum Finset.univ x ⊞₂ y) (finsetBoxSum Finset.univ x' ⊞₂ y') = ∑ α, ip (x α) (x' α) + ip y y' ∧
    finsetBoxSum Finset.univ x ⊞₂ finsetBoxSum Finset.univ x' = finsetBoxSum Finset.univ fun α => x α ⊞₂ x' α := by
  obtain ⟨B, hB, hB'⟩ := h'.exists_blk
  obtain ⟨i₁, i₂, i₃, i₄⟩ := prod_univ h h𝒦 hN hx hx'
  have on : ∀ z ∈ {y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = finsetBoxSum Finset.univ x}, InInvariantPolarCone z ∧ B.LivesOnBlock z := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(prod_univ h h𝒦 hN hu hu).1, (cone_on B).1.finsetBoxSum₂ fun α _ =>
      ((hN α _ (hu α)).2.mono (Z' := fun ω α => Z α ω) fun _ _ e => congrFun e α).on hB⟩
  obtain ⟨p₁, p₂, -⟩ := N_prod (isCone_boxSum_univ h h𝒦 hN) on ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩ (hy.off hB') (hy'.off hB')
  exact ⟨i₁, i₂ ▸ p₁, i₃ ▸ p₂, i₄⟩
theorem N_flat {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, NameSampleSpace → Γ α} (h : IndepF Z) {x : σ → W.M.F}
    (hx : ∀ α, InInvariantPolarCone (x α) ∧ Fix (Z α) (x α)) : ∃ 𝒦 : Set W.M.F, FlatCone 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ y ∈ 𝒦, InInvariantPolarCone y := by
  classical
  have hN : ∀ α, ∀ y ∈ Set.range fun c : ℝ≥0 => c • x α, InInvariantPolarCone y ∧ Fix (Z α) y := by
    rintro α _ ⟨c, rfl⟩
    exact ⟨(hx α).1.smul c, (cone_fix (Z α)).1.smul c _ (hx α).2⟩
  have ray := fun α => isCone_ray (x α)
  have cone := isCone_boxSum_univ h ray hN
  refine ⟨_, ⟨cone.zero, cone.smul, cone.box, ?_⟩, fun α => ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [(prod_univ h ray hN hu hv).2.2.2, (prod_univ h ray hN hw fun α => (ray α).box _ (hu α) _ (hv α)).2.2.1,
      (prod_univ h ray hN hw hu).2.2.1, (prod_univ h ray hN hw hv).2.2.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    obtain ⟨a, ha⟩ := hu α
    obtain ⟨b, hb⟩ := hv α
    rw [← ha, ← hb, smul_box_smul, coneInner_smul_right, coneInner_smul_right, coneInner_smul_right, NNReal.coe_add, add_mul]
  · refine ⟨fun β => if β = α then x β else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs
      exacts [⟨1, one_smul _ _⟩, (ray β).zero]
    · exact (((boxList_single (Finset.nodup_toList _) fun β hβ => ite_eq_right hβ).1 (by simp)).trans
        (ite_eq_left rfl)).symm
  · rintro _ ⟨u, hu, rfl⟩
    exact (prod_univ h ray hN hu hu).1
theorem N'_keeps {B : Blk} {a a' y : W.M.F} (h : Fil.Opp a a') (ha : InInvariantPolarCone a ∧ B.LivesOnBlock a) (ha' : InInvariantPolarCone a' ∧ B.LivesOnBlock a')
    (hy : B.Off W y) : Fil.Keeps a a' y ∧ ip a y = 0 ∧ ip a' y = 0 := by
  have e := inner_eq_zero_of_on_of_off ha.1 ha.2 hy
  have e' := inner_eq_zero_of_on_of_off ha'.1 ha'.2 hy
  exact ⟨(h.keeps_iff y).2 (by rw [coneInner_comm y, coneInner_comm y, e, e', add_zero]), e, e'⟩
theorem N'_inv {a a' p : W.M.F} (h : Fil.Opp a a') (ha : InInvariantPolarCone a ∧ OnFin a) (ha' : InInvariantPolarCone a' ∧ OnFin a')
    (hp : IsRenamingInvariant p) : Fil.Keeps a a' p ∧ ip a p = 0 ∧ ip a' p = 0 := by
  have e := ha.1.inner_eq_zero_of_invariant ha.2 hp
  have e' := ha'.1.inner_eq_zero_of_invariant ha'.2 hp
  exact ⟨(h.keeps_iff p).2 (by rw [coneInner_comm p, coneInner_comm p, e, e', add_zero]), e, e'⟩
theorem N'_shift {a a' x : W.M.F} (h : Fil.Opp a a') (ha : InInvariantPolarCone a ∧ OnFin a) (ha' : InInvariantPolarCone a' ∧ OnFin a')
    (hx : InInvariantPolarCone x) (hk : Fil.Keeps a a' x) (c : ℝ≥0) : InInvariantPolarCone (x ⊞₂ c • a) ∧ InInvariantPolarCone (x ⊞₂ c • a') := by
  have h' : Fil.Opp a' a := (box_comm a' a).trans h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> obtain ⟨k, e, e'⟩ := N'_inv h ha ha' hp
  · rw [inner_box_smul_grading_end h (par_of_keeps h hk) (par_of_keeps h k), e, mul_zero, add_zero]
    exact hx p hp
  · rw [inner_box_smul_grading_end h' (par_of_keeps h hk).symm (par_of_keeps h k).symm, e', mul_zero, add_zero]
    exact hx p hp
theorem cmp {B : Blk} {x xc : W.M.F} (hx : InInvariantPolarCone x ∧ B.LivesOnBlock x) (hxc : InInvariantPolarCone xc ∧ B.LivesOnBlock xc) (h : x ⊞₂ xc = B.top W) :
    Fil.Opp x (xc ⊞₂ B.neg W) ∧ InInvariantPolarCone (xc ⊞₂ B.neg W) ∧ B.LivesOnBlock (xc ⊞₂ B.neg W) ∧
    ∀ u, B.LivesOnBlock u → (Fil.Keeps x (xc ⊞₂ B.neg W) u ↔ ip u (B.top W) ≤ ip u x + ip u xc) := by
  have opp : B.neg W ⊞₂ B.top W = 0 := (box_comm _ _).trans B.opp
  have par : ∀ u : W.M.F, B.LivesOnBlock u → Par (B.neg W) (B.top W) u := fun u hu =>
    (par_of_keeps B.opp (Blk.keeps_on hu)).symm
  have opp' : Fil.Opp x (xc ⊞₂ B.neg W) := by
    rw [Fil.Opp, ← Par.assoc opp (par x hx.2) (par xc hxc.2), h]
    exact B.opp
  refine ⟨opp', ?_, (cone_on B).1.box _ hxc.2 _ B.on_top.2, fun u hu => ?_⟩
  · simpa using (N'_shift B.opp ⟨B.inN.1, B.on_top.1.onFin⟩ ⟨B.inN.2, B.on_top.2.onFin⟩ hxc.1
      (Blk.keeps_on hxc.2) 1).2
  · have h₁ := coneInner_box_superadditive u x xc
    have h₂ : ip u (B.neg W) + ip u (B.top W) = 0 := par u hu
    rw [h] at h₁
    rw [opp'.keeps_iff, Par.inner_box_of_parallel opp (par xc hxc.2) (par u hu)]
    constructor <;> intro <;> linarith

theorem inInvariantPolarCone_of_mean_eq_zero (h : ProductLaw LeveledPartitionParty.Plus W.F) {x : W.M.F} (hx : x.mean = 0) : InInvariantPolarCone x := fun p hp => by
  have dense : ∀ S : W.M.Sub Unit, S ∈ W.M.WordClosure W.steps Unit := fun S =>
    LeveledPartitionPartyModel.IsDense.dense (W := W) Unit ▸ Set.mem_univ S
  have e : p = p.ctr.addConst p.mean := by rw [Fil.ctr, Fil.addConst_addConst, neg_add_cancel, Fil.addConst_zero]
  rw [e, W.fixed_eq_zero h dense p hp, Fil.inner_addConst_right, hx, coneInner_zero_right, mul_zero, add_zero]

end AbcFoundations.JetTheory
