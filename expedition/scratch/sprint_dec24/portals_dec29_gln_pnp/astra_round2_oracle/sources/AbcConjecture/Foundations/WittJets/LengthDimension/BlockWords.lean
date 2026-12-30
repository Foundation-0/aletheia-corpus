module

public import AbcConjecture.Foundations.WittJets.LengthDimension.JointLaws
public import AbcConjecture.Foundations.WittJets.LengthDimension.BlockMonomialAction
public import AbcConjecture.Foundations.WittJets.Definitions.Word

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary
open FiniteLengthSystem PP
open HCone AbcFoundations.JetTheory
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ} {ζ : Heights.Comb W n} {κ : ℝ}

private def varOf (n : ℕ) : Blk n → WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n)
  | none => WittJets.WittPolynomials.vO n
  | some q => WittJets.WittPolynomials.towerCoordinate q

private theorem varOf_val (β : Blk n) : (varOf n β).1 = (β.l, β.j) := by cases β <;> rfl

private theorem varOf_bijective (n : ℕ) : Function.Bijective (varOf n) := by
  constructor
  · intro β β' h
    have h' : (β.l, β.j) = (β'.l, β'.j) := by rw [← varOf_val, ← varOf_val, h]
    obtain ⟨hl, hj⟩ := Prod.mk.inj h'
    rcases β with _ | ⟨l, j⟩ <;> rcases β' with _ | ⟨l', j'⟩
    · rfl
    · exact absurd hl.symm (Fin.castSucc_lt_last l').ne
    · exact absurd hl (Fin.castSucc_lt_last l).ne
    · exact congrArg some (Prod.ext (Fin.castSucc_injective _ hl) (Fin.ext hj))
  · rintro ⟨⟨l, j⟩, hj⟩
    induction l using Fin.lastCases with
    | last =>
      have : j = 0 := by simpa [WittJets.WittPolynomials.sevenTowerDepth] using hj
      subst this
      exact ⟨none, rfl⟩
    | cast l =>
      have hl : l.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last l).ne
      exact ⟨some (l, ⟨j, by simpa [WittJets.WittPolynomials.sevenTowerDepth, hl] using hj⟩), rfl⟩

theorem exists_eqv (n : ℕ) : ∃ e : WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n) ≃ Blk n, ∀ β, (e β).l = β.1.1 ∧ (e β).j = β.1.2 := by
  refine ⟨(Equiv.ofBijective _ (varOf_bijective n)).symm, fun β => ?_⟩
  obtain ⟨β, rfl⟩ := (varOf_bijective n).2 β
  rw [Equiv.ofBijective_symm_apply_apply, varOf_val]
  exact ⟨rfl, rfl⟩
def eqv (n : ℕ) : WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n) ≃ Blk n := (exists_eqv n).choose
theorem eqv_l (β : WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n)) : (eqv n β).l = β.1.1 := ((exists_eqv n).choose_spec β).1
theorem eqv_j (β : WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n)) : (eqv n β).j = β.1.2 := ((exists_eqv n).choose_spec β).2
def nmV (E : BlockName₂ n → NameSampleSpace → ZMod (p ^ n)) : WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n) × Bool → NameSampleSpace → ZMod (p ^ n) :=
  fun q => E (eqv n q.1, q.2)
private def nameIndexEquiv (n : ℕ) : WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n) × Bool ≃ BlockName₂ n := (eqv n).prodCongr (Equiv.refl Bool)
omit [Fact p.Prime] in
private theorem unif_reindex {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (i : τ ≃ σ)
    {E : σ → NameSampleSpace → ZMod (p ^ n)} (h : Unif fun ω α => E α ω) : Unif fun ω α => E (i α) ω :=
  h.comp (balanced_equiv (i.symm.arrowCongr (Equiv.refl _)))
theorem unif_nmV {E : BlockName₂ n → NameSampleSpace → ZMod (p ^ n)} (h : Unif fun ω α => E α ω) : Unif fun ω α => nmV E α ω :=
  unif_reindex (nameIndexEquiv n) h
theorem jv_lt_of_pos (hn : 0 < n) (β : WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n)) : blockOrder₂ _ β < n := by
  refine β.2.trans_le ?_
  unfold WittJets.WittPolynomials.sevenTowerDepth
  split_ifs
  exacts [hn, le_rfl]
theorem exists_block (hn : 0 < n) (l : Fin 7) : ∃ β : WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n), β.1.1 = l := by
  refine ⟨⟨(l, 0), ?_⟩, rfl⟩
  unfold WittJets.WittPolynomials.sevenTowerDepth
  split_ifs
  exacts [one_pos, hn]
theorem above_nonempty (hn : 0 < n) {T : Finset (Fin 7)} (h : T.Nonempty) : (above (WittJets.WittPolynomials.sevenTowerDepth n) T).Nonempty := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨β, rfl⟩ := exists_block hn l
  exact ⟨β, Finset.mem_filter.2 ⟨Finset.mem_univ β, hl⟩⟩
private theorem nb_eq_card_above (T : Finset (Fin 7)) : nb n T = (above (WittJets.WittPolynomials.sevenTowerDepth n) T).card :=
  (Finset.card_equiv (eqv n) fun β => by simp [above, eqv_l]).symm

section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [RkLat L] (C : CellAlg Ω L) {F : B → Set Ω}

private theorem cell_biInter (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cell_univ
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert, C.cell_inter _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih,
      Finset.inf_insert]

private theorem cell_biUnion (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cell_empty
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert, C.cell_union _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih,
      Finset.sup_insert]

variable [Fintype B]

private theorem le_cell_forall (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_biInter C hF]
  simp

private theorem cell_exists_le (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_biUnion C hF]
  simp
end Finite

section Forms
variable (β : WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n)) (ω : Lv (WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n)))

private theorem single_comp : (Pi.single (eqv n β) 1 : Blk n → ℝ≥0) ∘ eqv n = Pi.single β 1 := by
  ext β'
  simp [Pi.single_apply]

private theorem lin_vol : lin (Pi.single β 1) (Pi.single β 1) ω = vv ω β := by
  simp [lin, vv, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]

private theorem lin_x : lin 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [lin, Pi.single_apply, apply_ite NNReal.toReal]

private theorem lin_sum : lin 0 1 ω = ∑ β, (ω β).2 := by
  simp [lin]
end Forms

variable {E : BlockName₂ n → NameSampleSpace → ZMod (p ^ n)} (d : Dat ζ κ (blockOrder₂ (WittJets.WittPolynomials.sevenTowerDepth n)) (nmV E)) (σ : ℝ)
omit [Fact p.Prime] in
private theorem fr_comp (y : Pt (ZMod (p ^ n))) (E : BlockName₂ n → NameSampleSpace → ZMod (p ^ n)) :
    fr y E ∘ nameIndexEquiv n = frG (fun β => ((y β.1.1).val : ℤ)) (nmV E) := by
  funext ⟨β, b⟩
  cases b
  · simp [nameIndexEquiv, fr, frG, nmV, eqv_l]
  · rfl
include d in
theorem atP_eq (x : Atom (Pt (ZMod (p ^ n))) n) : atP ζ E σ x =
    d.geo.Y (fun β => ((x.y β.1.1).val : ℤ)) (x.s ∘ eqv n) (x.t ∘ eqv n) (x.β * σ) := by
  obtain ⟨κ₁, l, hζ⟩ := d.ex.zeta
  have unif : Unif fun ω α => fr x.y E α ω := by
    have h := unif_reindex (nameIndexEquiv n).symm (d.unif_frG fun β => ((x.y β.1.1).val : ℤ))
    simpa only [← fr_comp, Function.comp_apply, Equiv.apply_symm_apply] using h
  have sub := hζ.sub (fr x.y E) (nameIndexEquiv n).toEmbedding (wt x.s x.t) unif
    fun q hq => absurd ((nameIndexEquiv n).surjective q.1) hq
  have weights : (fun q : (WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n) × Bool) × Fin n => wt x.s x.t (nameIndexEquiv n q.1, q.2)) =
      wtG n (blockOrder₂ _) (x.s ∘ eqv n) (x.t ∘ eqv n) := by
    funext q
    simp [wt, wtG, nameIndexEquiv, eqv_j]
  rw [Equiv.coe_toEmbedding, fr_comp, weights] at sub
  exact congrArg (fun y : W.M.F => y.step (x.β * σ)) sub
private theorem atP_zero_eq_cell (s t : Blk n → ℝ≥0) (c : ℝ) :
    atP ζ E σ ⟨0, s, t, c⟩ = d.geo.C.cell {ω | c * σ ≤ lin (s ∘ eqv n) (t ∘ eqv n) ω} := by
  rw [atP_eq d, ← d.geo.Y_zero]
  simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
  rfl
private theorem atP_vol_eq_cell (β : WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n)) (α : ℝ) :
    atP ζ E σ (Scale.vol n (eqv n β) α) = d.geo.C.cell {ω | α * σ ≤ vv ω β} := by
  simp only [Scale.vol, atP_zero_eq_cell d, single_comp, lin_vol]
private theorem atP_single_eq_cell (β : WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n)) :
    atP ζ E σ ⟨0, 0, Pi.single (eqv n β) 1, 0⟩ = d.geo.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [atP_zero_eq_cell d, single_comp, Pi.zero_comp, lin_x, zero_mul]
private theorem meas_vol (β : WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n)) (a : ℝ) : MeasurableSet {ω : Lv _ | a ≤ vv ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp measurable_levelCoord)
private theorem meas_x (β : WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n)) : MeasurableSet {ω : Lv _ | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)

variable {σ} {s : Scale} {P : Par} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
include hA in
theorem val_M : (s.M n).eval (atP ζ E σ) = d.geo.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := le_cell_forall d.geo.C (S := S) fun β => (meas_vol (n := n) β P.A).inter (meas_x β)
  simp only [d.geo.C.cell_inter _ _ (meas_vol _ _) (meas_x _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  simp only [Scale.M, LatticeWord.le_eval_infs, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const,
    LatticeWord.eval_inf, LatticeWord.eval_atom, le_inf_iff, (eqv n).forall_congr_right.symm, atP_vol_eq_cell d, atP_single_eq_cell d, hA]
  refine and_iff_right_of_imp fun h => ?_
  rw [← (eqv n).apply_symm_apply none, atP_vol_eq_cell d]
  exact (h _).1
include hA hN hΔ
theorem val_O : (s.O n).eval (atP ζ E σ) = d.geo.O P := by
  have measV : MeasurableSet {ω : Lv (WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n)) | ∃ β, P.A + P.Δ ≤ vv ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => meas_vol β _
  have measX : MeasurableSet {ω : Lv (WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n)) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : atP ζ E σ (s.cut n 1 1) = d.geo.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [Scale.cut, atP_zero_eq_cell d, ← lin_sum, one_mul, hN]
    rfl
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [Scale.O, LatticeWord.eval_inf, val_M d hA, Geo.O, Par.LevelRegion, d.geo.C.cell_inter _ _ P.measurableSet_levelRegion₂ (measV.union measX),
    d.geo.C.cell_union _ _ measV measX]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right' (cell_exists_le d.geo.C fun β => meas_vol (n := n) β (P.A + P.Δ)).symm)
  simp only [LatticeWord.eval_sups_le, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, LatticeWord.eval_atom,
    (eqv n).forall_congr_right.symm, atP_vol_eq_cell d, cut, scale]
theorem val_t (z : Pt (ZMod (p ^ n))) (T : Finset (Fin 7)) (θ : ℝ) : (s.S n (.t z T θ)).eval (atP ζ E σ) =
    d.geo.M P ⊓ d.geo.Y (fun β => ((z β.1.1).val : ℤ)) (chi (above _ T)) 0
      ((above (WittJets.WittPolynomials.sevenTowerDepth n) T).card * P.A - θ * P.N) ⊔ d.geo.O P := by
  have weight : (fun β : Blk n => if β.l ∈ T then (1 : ℝ≥0) else 0) ∘ eqv n = chi (above _ T) := by
    funext β
    simp [chi, above, eqv_l]
  have scale : (nb n T * s.A - θ * s.N) * σ = (above (WittJets.WittPolynomials.sevenTowerDepth n) T).card * P.A - θ * P.N := by
    rw [nb_eq_card_above, hA, hN]; ring
  simp only [Scale.S, LatticeWord.eval_sup, LatticeWord.eval_inf, LatticeWord.eval_atom, val_M d hA, val_O d hA hN hΔ, atP_eq d, Scale.near,
    weight, scale, Pi.zero_comp]
theorem val_c (ω : Fin 7 → ℝ≥0) (γ : ℝ) : (s.S n (.c ω γ)).eval (atP ζ E σ) =
    d.geo.M P ⊓ d.geo.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.geo.O P := by
  have weight : (fun β : Blk n => ω β.l) ∘ eqv n = fun β => ω β.1.1 := funext fun β => congrArg ω (eqv_l β)
  simp only [Scale.S, LatticeWord.eval_sup, LatticeWord.eval_inf, LatticeWord.eval_atom, val_M d hA, val_O d hA hN hΔ, Scale.cut, atP_zero_eq_cell d,
    d.geo.Y_zero, weight, Pi.zero_comp, hN, mul_assoc]

end AbcFoundations.WittJets.AutomorphicFormDictionary
