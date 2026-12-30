module

public import AbcConjecture.Foundations.JetTheory.LiftByCutting.Basic

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.CutLift
open HCone Hadamard
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {Γ Δ Θ : Type}

theorem unif_bij [Fintype Γ] [Fintype Δ] {E : NameSampleSpace → Γ} (h : Unif E) {f : Γ → Δ} (hf : Function.Bijective f) :
    Unif (f ∘ E) := h.comp (balanced_equiv (Equiv.ofBijective f hf))
theorem funOf_comp (Z : NameSampleSpace → Γ) (f : Γ → Δ) : FunOf (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem funOf_fst (Z : NameSampleSpace → Γ) (Z' : NameSampleSpace → Δ) : FunOf Z (pair Z Z') := fun _ _ e => congrArg Prod.fst e
theorem funOf_snd (Z : NameSampleSpace → Γ) (Z' : NameSampleSpace → Δ) : FunOf Z' (pair Z Z') := fun _ _ e => congrArg Prod.snd e
theorem is_inj {B : Blk} {Z : NameSampleSpace → Γ} (h : B.GeneratesBlock Z) {f : Γ → Δ} (hf : Function.Injective f) : B.GeneratesBlock (f ∘ Z) := by
  rw [Blk.GeneratesBlock, ← h]
  exact Setoid.ext fun _ _ => hf.eq_iff
theorem varOn_of_is {B : Blk} {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : B.GeneratesBlock Z) (h' : FunOf Z' Z) : B.VarOn Z' := by
  rw [Blk.VarOn, ← h]
  exact fun a b e => h' a b e
theorem on_of_is {B : Blk} {Z : NameSampleSpace → Γ} (h : B.GeneratesBlock Z) {y : W.M.F} (hy : Fix Z y) : B.LivesOnBlock y :=
  hy.on (varOn_of_is h fun _ _ e => e)

structure Gen [Fintype Γ] (I : Finset Name) (e : NameSampleSpace → Γ) : Prop where
  unif : Unif e
  is : (Blk.names I).GeneratesBlock e

namespace Gen
variable [Fintype Γ] [Fintype Δ] {I J : Finset Name} {e : NameSampleSpace → Γ} {w : NameSampleSpace → Δ}
theorem dep (h : Gen I e) : DependsOn e (I : Set Name) := dependsOn_iff_on.2 h.is.ge
theorem indep (h : Gen I e) (h' : Gen J w) (hd : Disjoint I J) : Indep e w := indep_of_disjoint h.dep h'.dep hd
theorem pair (h : Gen I e) (h' : Gen J w) (hd : Disjoint I J) : Gen (I ∪ J) (pair e w) :=
  ⟨unif_pair_iff.2 ⟨h.unif, h'.unif, h.indep h' hd⟩, by
    rw [Blk.GeneratesBlock, ker_pair, h.is, h'.is]; exact (fine_union I J).symm⟩
theorem bij (h : Gen I e) {f : Γ → Δ} (hf : Function.Bijective f) : Gen I (f ∘ e) :=
  ⟨unif_bij h.unif hf, is_inj h.is hf.1⟩
theorem livesOn (h : Gen I e) {y : W.M.F} (hy : Fix e y) : LivesOn I y := hy.livesOn h.dep
theorem negRestriction_eq_box_union (h' : Gen J w) (hd : Disjoint I J) : negCoordinateFiltration W I = FZ W w ⊞₂ negCoordinateFiltration W (I ∪ J) := by
  have := (split_union 1 hd).ends (W := W) |>.2.2
  rwa [← Blk.names, ← Blk.names, ← Blk.names, block_names_neg_eq_negT, block_names_neg_eq_negT, h'.is.top] at this
end Gen

variable [W.IsDense]
theorem variableFiltration_box_box_neg {B : Blk} {z : NameSampleSpace → Γ} {z' : NameSampleSpace → Δ} (h : Indep z z') (hz : B.VarOn z) (hz' : B.VarOn z') :
    FZ W z ⊞₂ (FZ W z' ⊞₂ B.neg W) = FZ W (pair z z') ⊞₂ B.neg W := by
  rw [(varFiltration_pair h).1, HCone.Par.assoc (neg_top B) (par_top ((fix_varFiltration h.1).on hz)).symm
    (par_top ((fix_varFiltration h.2.1).on hz')).symm]

theorem box_smul_neg {B : Blk} {x y : W.M.F} (hx : B.LivesOnBlock x) (hy : B.LivesOnBlock y) (θ : ℝ≥0) :
    x ⊞₂ θ • (y ⊞₂ B.neg W) = (x ⊞₂ θ • y) ⊞₂ θ • B.neg W := by
  rw [smul_box, HCone.Par.assoc (opp_smul (neg_top B) θ) ((par_top hx).symm.smul_left θ)
    ((par_top ((cone_on B).1.smul θ _ hy)).symm.smul_left θ)]

variable [Fintype Γ] [AddCommGroup Γ]
structure NegData (θ : ℝ≥0) (M P : (NameSampleSpace → Γ) → W.M.F) : Prop where
  nM : IsNormalPoint M
  nP : IsNormalPoint P
  sum : ∀ e, Unif e → P e ⊞₂ M e = θ • FZ W e
  le : ShiftLe M fun e => θ • FZ W e
  neg : ∀ e, Unif e → M (fun ω => -e ω) = M e

def negLev (W : LeveledPartitionPartyModel K) (I : Finset Name) (e w : NameSampleSpace → Γ) : W.M.F :=
  FZ W (fun ω => e ω + w ω) ⊞₂ negCoordinateFiltration W I

variable {θ : ℝ≥0} {M P : (NameSampleSpace → Γ) → W.M.F} {I J J' : Finset Name} {e w w' : NameSampleSpace → Γ}

omit [W.IsDense] in
theorem exists_blk_negLev (he : Gen I e) (hw : Gen J w) (hd : Disjoint I J) :
    (∃ B : Blk, B.GeneratesBlock e ∧ B.neg W = negLev W (I ∪ J) e w) ∧ ∃ B : Blk, B.GeneratesBlock w ∧ B.neg W = negLev W (I ∪ J) e w := by
  have g₁ := (he.pair hw hd).bij (f := fun x => (x.1, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext h₁ (add_left_cancel (h₂.trans (congrArg (· + y.2) h₁.symm))))
  have g₂ := (he.pair hw hd).bij (f := fun x => (x.2, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext (add_right_cancel (h₂.trans (congrArg _ h₁.symm))) h₁)
  obtain ⟨B₁, B₂, s, b₁, b₂⟩ := Blk.exists_split (E := e) (E' := fun ω => e ω + w ω) g₁.is g₁.unif
  obtain ⟨B₃, B₄, s', b₃, b₄⟩ := Blk.exists_split (E := w) (E' := fun ω => e ω + w ω) g₂.is g₂.unif
  exact ⟨⟨B₁, b₁, by rw [s.ends.2.2, b₂.top, block_names_neg_eq_negT, negLev]⟩, B₃, b₃, by
    rw [s'.ends.2.2, b₄.top, block_names_neg_eq_negT, negLev]⟩

omit [W.IsDense] in
theorem livesOn_negLev (he : Gen I e) (hw : Gen J w) (hd : Disjoint I J) :
    LivesOn (I ∪ J) (negLev W (I ∪ J) e w) := by
  have g := he.pair hw hd
  have f : FunOf (fun ω => e ω + w ω) (pair e w) := funOf_comp (pair e w) fun x => x.1 + x.2
  refine (cone_livesOn _).1.box _ (g.livesOn ((fix_varFiltration (g.unif.1.funOf f)).mono f)) _ ?_
  rw [← block_names_neg_eq_negT]
  exact block_names_on_iff_livesOn.1 (Blk.on_top _).2

theorem NegData.swap (h : NegData θ M P) (he : Gen I e) (hw : Gen J w) (hd : Disjoint I J) :
    M e ⊞₂ θ • negLev W (I ∪ J) e w = M w ⊞₂ θ • negLev W (I ∪ J) e w := by
  have g := he.pair hw hd
  have f : FunOf (fun ω => e ω + w ω) (pair e w) := funOf_comp (pair e w) fun x => x.1 + x.2
  have u := unif_pair_iff.1 (unif_bij g.unif (f := fun x => (-x.2, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      have h₁ : x.2 = y.2 := neg_injective h₁
      exact Prod.ext (add_right_cancel (h₂.trans (congrArg _ h₁.symm))) h₁) :
    Unif (pair (fun ω => -w ω) fun ω => e ω + w ω))
  have ti := shift_box_eq h.nM.eqv h.le u.1 u.2.2 id
  have on := on_of_is g.is ((fix_varFiltration (W := W) u.2.1.1).mono f)
  simp only [id, neg_add_cancel_comm_assoc] at ti
  rw [negLev, ← block_names_neg_eq_negT, box_smul_neg (on_of_is g.is ((h.nM.eqv.fix he.unif).mono (funOf_fst e w))) on,
    box_smul_neg (on_of_is g.is ((h.nM.eqv.fix hw.unif).mono (funOf_snd e w))) on, ← h.neg w hw.unif, ← ti]

theorem NegData.opp (h : NegData θ M P) (hw : Unif w) {B : Blk} (hB : B.GeneratesBlock w) :
    (M w ⊞₂ θ • B.neg W) ⊞₂ P w = 0 ∧ InInvariantPolarCone (M w ⊞₂ θ • B.neg W) ∧ B.LivesOnBlock (M w ⊞₂ θ • B.neg W) := by
  have oM := on_of_is hB (h.nM.eqv.fix hw)
  have oP := on_of_is hB (h.nP.eqv.fix hw)
  refine ⟨?_, (N'_shift B.opp ⟨B.inN.1, B.on_top.1.onFin⟩ ⟨B.inN.2, B.on_top.2.onFin⟩ (h.nM.inN w hw)
    (Blk.keeps_on oM) θ).2, (cone_on B).1.box _ oM _ ((cone_on B).1.smul θ _ B.on_top.2)⟩
  rw [box_comm, ← HCone.Par.assoc (opp_smul (neg_top B) θ) ((par_top oP).symm.smul_left θ)
    ((par_top oM).symm.smul_left θ), h.sum w hw, ← hB.top]
  exact opp_smul B.opp θ

theorem NegData.orth (h : NegData θ M P) (he : Gen I e) (hw : Gen J w) (hw' : Gen J' w') (hd : Disjoint I J)
    (hd' : Disjoint I J') (hJ : Disjoint J J') :
    ip (M e ⊞₂ θ • negLev W (I ∪ J') e w') (M e ⊞₂ θ • negLev W (I ∪ J) e w) = 0 ∧
      ip (M e ⊞₂ θ • negLev W (I ∪ J') e w') (P w) = 0 := by
  have d₃ : Disjoint (I ∪ J) J' := Finset.disjoint_union_left.2 ⟨hd', hJ⟩
  have d₃' : Disjoint (I ∪ J') J := Finset.disjoint_union_left.2 ⟨hd, hJ.symm⟩
  constructor
  · let x : NameSampleSpace → Γ := fun ω => e ω + w ω + w' ω
    have g : Gen (I ∪ J ∪ J') (pair w (pair w' x)) := ((he.pair hw hd).pair hw' d₃).bij
      (f := fun y => (y.1.2, y.2, y.1.1 + y.1.2 + y.2)) (Function.bijective_iff_has_inverse.2
        ⟨fun y => ((y.2.2 - y.2.1 - y.1, y.1), y.2.1), fun y => by simp, fun y => by simp⟩)
    obtain ⟨uw, ux, iw⟩ := unif_pair_iff.1 g.unif
    obtain ⟨B₁, B₂, s, b₁, b₂⟩ := Blk.exists_split g.is g.unif
    obtain ⟨B₃, B₄, s', b₃, b₄⟩ := Blk.exists_split b₂ ux
    have fw := funOf_fst w (pair w' x)
    have fw' : FunOf w' (pair w (pair w' x)) := funOf_comp (pair w (pair w' x)) fun y => y.2.1
    have fx : FunOf x (pair w (pair w' x)) := funOf_comp (pair w (pair w' x)) fun y => y.2.2
    have lev : ∀ {J J' : Finset Name} {w w' : NameSampleSpace → Γ}, Gen J w → Gen J' w' → Disjoint I J → Disjoint (I ∪ J) J' →
        negLev W (I ∪ J) e w = FZ W (pair (fun ω => e ω + w ω + w' ω) w') ⊞₂ negCoordinateFiltration W (I ∪ J ∪ J') := by
      intro J J' w w' hw hw' hd d₃
      have g := (he.pair hw hd).pair hw' d₃
      have f : FunOf (fun ω => e ω + w ω) (pair e w) := funOf_comp (pair e w) fun x => x.1 + x.2
      rw [negLev, hw'.negRestriction_eq_box_union d₃, ← block_names_neg_eq_negT, variableFiltration_box_box_neg (((he.pair hw hd).indep hw' d₃).mono f fun _ _ e => e)
        (varOn_of_is g.is fun a b e => f a b (funOf_fst _ _ a b e)) (varOn_of_is g.is (funOf_snd _ _))]
      congr 1
      refine varFiltration_congr (fun a b h => ?_) fun a b h => ?_ <;> obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      · exact Prod.ext (add_right_cancel (h₁.trans (congrArg _ h₂.symm))) h₂
      · exact Prod.ext (congrArg₂ (· + ·) h₁ h₂) h₂
    have n₁ : B₁.neg W = negLev W (I ∪ J) e w := by
      rw [s.ends.2.2, b₂.top, block_names_neg_eq_negT, lev hw hw' hd d₃]
      congr 1
      exact varFiltration_congr (funOf_comp _ Prod.swap) (funOf_comp _ Prod.swap)
    have n₃ : B₃.neg W = negLev W (I ∪ J') e w' := by
      rw [s'.ends.2.2, b₄.top, s.symm.ends.2.2, b₁.top,
        variableFiltration_box_box_neg (iw.symm.mono (funOf_snd w' x) fun _ _ e => e) (varOn_of_is g.is fx) (varOn_of_is g.is fw),
        lev hw' hw hd' d₃', block_names_neg_eq_negT, Finset.union_right_comm]
      simp only [x, add_right_comm]
    rw [h.swap he hw hd, h.swap he hw' hd', ← n₁, ← n₃, coneInner_comm]
    exact inner_eq_zero_of_on_of_off (h.opp uw b₁).2.1 (h.opp uw b₁).2.2 (s.off_of_on (s'.on (h.opp hw'.unif b₃).2.2))
  · rw [coneInner_comm]
    exact inner_eq_zero_of_inN_of_livesOn d₃'.symm (h.nP.inN w hw.unif) (hw.livesOn (h.nP.eqv.fix hw.unif))
      ((cone_livesOn _).1.box _ ((he.livesOn (h.nM.eqv.fix he.unif)).mono Finset.subset_union_left) _
        ((cone_livesOn _).1.smul θ _ (livesOn_negLev he hw' hd')))

theorem NegData.bar (h : NegData θ M P) (he : Gen I e) {J : ℕ → Finset Name} {w : ℕ → NameSampleSpace → Γ}
    (hw : ∀ i, Gen (J i) (w i)) (hd : ∀ i, Disjoint I (J i)) (hJ : ∀ i i', i ≠ i' → Disjoint (J i) (J i'))
    {ξ : W.M.F} (hξ : Fix e ξ) (hip : θ * ip ξ (FZ W e) ≤ ip ξ (M e)) (n : ℕ) :
    nrm (bar (fun i => (ξ ⊞₂ M e) ⊞₂ θ • negLev W (I ∪ J i) e (w i)) n) ^ 2 ≤ nrm ξ ^ 2 + nrm (P e) ^ 2 / (n + 1) ∧
      dist (bar (fun i => (ξ ⊞₂ M e) ⊞₂ θ • negLev W (I ∪ J i) e (w i)) n) ξ ^ 2 ≤ nrm (P e) ^ 2 / (n + 1) := by
  have par : ∀ i {y : W.M.F}, Fix e y → HCone.Par (negLev W (I ∪ J i) e (w i)) (FZ W e) y ∧
      negLev W (I ∪ J i) e (w i) ⊞₂ FZ W e = 0 := fun i y hy => by
    obtain ⟨B, hB, n⟩ := (exists_blk_negLev (W := W) he (hw i) (hd i)).1
    rw [← n, ← hB.top]
    exact ⟨(par_top (on_of_is hB hy)).symm, neg_top B⟩
  have opp : ∀ i, (M e ⊞₂ θ • negLev W (I ∪ J i) e (w i)) ⊞₂ P (w i) = 0 := fun i => by
    obtain ⟨B, hB, n⟩ := (exists_blk_negLev (W := W) he (hw i) (hd i)).2
    rw [h.swap he (hw i) (hd i), ← n]
    exact (h.opp (hw i).unif hB).1
  have assoc : ∀ i, (ξ ⊞₂ M e) ⊞₂ θ • negLev W (I ∪ J i) e (w i) = ξ ⊞₂ (M e ⊞₂ θ • negLev W (I ∪ J i) e (w i)) :=
    fun i => HCone.Par.assoc (opp_smul (par i hξ).2 θ) ((par i hξ).1.smul_left θ)
      ((par i (h.nM.eqv.fix he.unif)).1.smul_left θ)
  simp only [assoc]
  refine bar_neg opp (fun i => ?_) (fun i i' hi => h.orth he (hw i) (hw i') (hd i) (hd i') (hJ i i' hi.symm))
    (fun i => ?_) n
  · have h₁ : ip ξ (P (w i)) = 0 := by
      rw [coneInner_comm]
      exact N_var ((hw i).indep he (hd i).symm) (h.nP.inN _ (hw i).unif) (h.nP.eqv.fix (hw i).unif) hξ
    have h₂ := ip_add_ip_nonpos_of_box_eq_zero (opp i) ξ
    have h₃ := coneInner_box_superadditive ξ (M e) (θ • negLev W (I ∪ J i) e (w i))
    have h₄ : _ + _ = _ := (par i hξ).1
    rw [coneInner_smul_right] at h₃
    exact ⟨le_antisymm (by linarith) (by nlinarith), h₁⟩
  · obtain ⟨g, hg⟩ := conj' he.unif.1 (hw i).unif.1 fun c => (he.unif.2 c).trans ((hw i).unif.2 c).symm
    rw [← (opp_nrm (opp i)).1, ← hg, ← h.nP.eqv g e he.unif, ← coneInner_self, inner_smul_invariant, coneInner_self]

end AbcFoundations.JetTheory.CutLift
