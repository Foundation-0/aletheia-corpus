module

public import AbcConjecture.Foundations.JetTheory.WindowJets.DigitCone
public import AbcConjecture.Foundations.JetTheory.WindowJets.Span

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.WindowJets
open HCone
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

inductive Gen (T : ∀ l : Λ, Window D n η l) (E : NameSampleSpace → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | jet (l : Λ) {j : ℕ} (hj : j ≤ n) : Gen T E ((T l).G j E) (digitSum D n (lowDigitProfile η l j) E)
  | rest : Gen T E (ComplementaryDigitBandSum D n η Λ E) (ComplementaryDigitBandSum D n η Λ E)
  | top : Gen T E (FZ W E) (FZ W E)
def cone (T : ∀ l : Λ, Window D n η l) (E : NameSampleSpace → ZMod (p ^ n)) : Set W.M.F := {x | ∃ y, Span (Gen T E) x y}
structure Wins (p : ℕ) (η : ℝ) (Λ : Finset ℝ) : Prop where
  par : ∀ l ∈ Λ, Par p η l
  disj : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi η l ≤ lo η l'

variable (T : ∀ l : Λ, Window D n η l) (E : NameSampleSpace → ZMod (p ^ n))
theorem jet_mem (l : Λ) {j : ℕ} (hj : j ≤ n) : (T l).G j E ∈ cone T E := ⟨_, .gen (.jet l hj)⟩
theorem top_mem : FZ W E ∈ cone T E := ⟨_, .gen .top⟩
theorem span_comb (a : Λ × Fin n → ℝ≥0) : Span (Gen T E) (comb₁ T a E)
    (finsetBoxSum Finset.univ fun q => a q • digitSum D n (lowDigitProfile η q.1 (q.2 + 1)) E) :=
  Span.finsetBoxSum₃ fun q _ => .smul _ (.gen (.jet q.1 q.2.2))
theorem comb_mem (a : Λ × Fin n → ℝ≥0) : comb₁ T a E ∈ cone T E := ⟨_, span_comb T E a⟩

variable [W.IsDense] {E} (hE : Unif E)
include hE
omit T in
theorem fix_rest : Fix E (ComplementaryDigitBandSum D n η Λ E) := (isNormalPoint_digitSum fun _ => isBoundedBorelProfile_rest).eqv.fix hE
theorem Gen.fix {T : ∀ l : Λ, Window D n η l} {x y : W.M.F} (h : Gen T E x y) : Fix E x := by
  cases h with
  | jet l hj => exact ((T l).GWindowIsNormalPoint _ hj).eqv.fix hE
  | rest => exact fix_rest hE
  | top => exact fix_varFiltration hE.1

theorem inner_jet_nonneg (l : Λ) {j : ℕ} (hj : j ≤ n) {u : W.M.F} (hu : Fix E u) : 0 ≤ ip ((T l).G j E) u :=
  inner_nonneg_of_le_self ((T l).GWindowIsNormalPoint j hj) ((T l).G_le j j le_rfl hj) hE (hu.inPlus hE.1)
theorem mul_wd_le_inner_jet_jet (l : Λ) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    j * wd η ≤ ip ((T l).G j E) ((T l).G j' E) := by
  have hn := hj.trans hj'
  have := norm_sq_sub_le_inner (ϱ := 1) ((T l).GWindowIsNormalPoint j hn) (by simpa using (T l).G_le_F j hn) hE.1 (f := id) hE
    (((T l).GWindowIsNormalPoint j' hj').eqv.fix hE) (leUpToDist_iff_leShift.1 (le_iff.1 ((T l).G_le j j' hj hj')) E hE)
  rwa [zero_mul, sub_zero, Function.id_comp, ((T l).G_mass j hn E hE).2] at this

variable {T} (h : Wins p η Λ)
include h
private theorem ge_jet (l : Λ) {j : ℕ} (hj : j ≤ n) {x y : W.M.F} (hx : Gen T E x y) :
    ip (digitSum D n (lowDigitProfile η l j) E) y ≤ ip ((T l).G j E) x := by
  have fix := hx.fix hE
  cases hx with
  | rest => exact (inner_lowDigitSum_complementaryDigitBandSum hE l.2 hj).trans_le (inner_jet_nonneg T hE l hj fix)
  | top => rw [inner_lowDigitSum_varFiltration hE (h.par l l.2) hj, coneInner_comm, ((T l).G_mass j hj E hE).1]
  | @jet l' j' hj' =>
    rcases eq_or_ne l l' with rfl | e
    · rcases le_total j j' with hjj | hjj
      · exact (inner_digitSum_lowDigitProfile hE (h.par l l.2) hjj hj').trans_le (mul_wd_le_inner_jet_jet T hE l hjj hj')
      · rw [coneInner_comm, coneInner_comm ((T l).G j E)]
        exact (inner_digitSum_lowDigitProfile hE (h.par l l.2) hjj hj).trans_le (mul_wd_le_inner_jet_jet T hE l hjj hj)
    · exact (inner_lowDigitSum_lowDigitSum_of_ne hE h.disj l.2 l'.2 (Subtype.coe_ne_coe.2 e) hj j').trans_le (inner_jet_nonneg T hE l hj fix)

private theorem gen_ge {x y x' y' : W.M.F} (hx : Gen T E x y) (hx' : Gen T E x' y') : ip y y' ≤ ip x x' := by
  cases hx with
  | jet l hj => exact ge_jet hE h l hj hx'
  | rest =>
    cases hx' with
    | jet l hj => rw [coneInner_comm, coneInner_comm (ComplementaryDigitBandSum D n η Λ E)]; exact ge_jet hE h l hj .rest
    | rest => exact le_rfl
    | top => exact le_rfl
  | top =>
    cases hx' with
    | jet l hj => rw [coneInner_comm, coneInner_comm (FZ W E)]; exact ge_jet hE h l hj .top
    | rest => exact le_rfl
    | top => exact le_rfl

variable (T) in
theorem exists_gens : ∃ Ξ', Gens (ResidueFiltrationSum W n E) Ξ' (digitCone D E) (Gen T E) ∧
    ∀ u : W.M.F, IsRenamingInvariant u → Fil.Keeps (ResidueFiltrationSum W n E) Ξ' u ∧ ip (ResidueFiltrationSum W n E) u = 0 := by
  obtain ⟨E', -, ind⟩ := exists_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_blk ind.symm
  obtain ⟨opp, xi, xi', keeps, -⟩ := xi_opp (D := D) hE hB
  refine ⟨XiOpp W n B E, ⟨opp, flat_digitCone hE, ?_, fun x y hx => ?_, fun x y hx => ?_,
    fun _ _ _ _ => gen_ge hE h⟩, fun u hu => ?_⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact keeps γ hγ
  · cases hx with
    | jet l hj => exact ⟨_, isBoundedBorelProfile_low l _, rfl⟩
    | rest => exact ⟨_, fun _ => isBoundedBorelProfile_rest, rfl⟩
    | top => exact ⟨_, fun _ => isBoundedBorelProfile_one, (digitSum_one hE).symm⟩
  · cases hx with
    | jet l hj => exact (T l).G_near _ hj E hE
    | rest => exact Near.refl _ _
    | top => exact Near.refl _ _
  · have := N'_inv opp ⟨xi.1, xi.2.onFin hE.1⟩ ⟨xi'.1, xi'.2.onFin⟩ hu
    exact ⟨this.1, this.2.1⟩

variable (T) in
theorem flat_cone : FlatCone (cone T E) :=
  let ⟨_, G, _⟩ := exists_gens T hE h
  G.flatCone_span

theorem cone_sub {x : W.M.F} (hx : x ∈ cone T E) : InInvariantPolarCone x ∧ Fix E x := by
  obtain ⟨y, hx⟩ := hx
  obtain ⟨_, G, inv⟩ := exists_gens T hE h
  refine ⟨?_, hx.mem_cone (cone_fix E).1 fun _ _ hS => hS.fix hE⟩
  obtain ⟨γ, hγ, rfl⟩ := G.span_mem hx
  simpa using (G.span_near hx).inN G.opp (G.keeps _ (G.span_mem hx)) ((isNormalPoint_digitSum hγ).inN E hE) inv 0

variable (T)
theorem inner_jet_jet (l l' : Λ) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) :
    ip ((T l).G j E) ((T l').G j' E) = if l = l' then (min j j' : ℕ) * wd η else 0 := by
  obtain ⟨_, G, -⟩ := exists_gens T hE h
  rw [G.inner_eq_of_span (.gen (.jet l hj)) (.gen (.jet l' hj'))]
  split_ifs with e
  · subst e
    rcases le_total j j' with hjj | hjj
    · rw [inner_digitSum_lowDigitProfile hE (h.par l l.2) hjj hj', min_eq_left hjj]
    · rw [coneInner_comm, inner_digitSum_lowDigitProfile hE (h.par l l.2) hjj hj, min_eq_right hjj]
  · exact inner_lowDigitSum_lowDigitSum_of_ne hE h.disj l.2 l'.2 (Subtype.coe_ne_coe.2 e) hj j'
theorem jets_box_rest : finsetBoxSum Finset.univ (fun l => (T l).G n E) ⊞₂ ComplementaryDigitBandSum D n η Λ E = FZ W E := by
  obtain ⟨_, G, -⟩ := exists_gens T hE h
  refine G.span_unique ?_ (.gen .top)
  rw [← low_box_rest (D := D) hE h.disj]
  exact .box (Span.finsetBoxSum₃ fun l _ => .gen (.jet l le_rfl)) (.gen .rest)

theorem near_comb (a : Λ × Fin n → ℝ≥0) : Near (ResidueFiltrationSum W n E) (comb₁ T a E)
    (digitSum D n (fun i => ∑ q : Λ × Fin n, if i ≤ (q.2 : ℕ) then a q • windowIndicator η q.1 else 0) E) := by
  obtain ⟨_, G, -⟩ := exists_gens T hE h
  have := G.span_near (span_comb T E a)
  simp only [← digitSum_smul hE (isBoundedBorelProfile_low _ _)] at this
  rw [finsetBoxSum_digitSum hE _ (γ := fun q : Λ × Fin n => a q • lowDigitProfile η q.1 (q.2 + 1)) fun q i =>
    (isBoundedBorelProfile_low _ _ i).smul (a q)] at this
  convert this using 3 with i
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Pi.smul_apply, lowDigitProfile, Nat.lt_succ_iff, smul_ite, _root_.smul_zero]

private theorem term_mem (a : Λ × Fin n → ℝ≥0) (q : Λ × Fin n) : a q • (T q.1).G (q.2 + 1) E ∈ cone T E :=
  (flat_cone T hE h).smul _ _ (jet_mem T E q.1 q.2.2)
theorem comb_add (a b : Λ × Fin n → ℝ≥0) : comb₁ T (a + b) E = comb₁ T a E ⊞₂ comb₁ T b E := by
  rw [comb₁, comb₁, comb₁,
    ← (flat_cone T hE h).finsetBoxSum_box₂ (fun q _ => term_mem T hE h a q) fun q _ => term_mem T hE h b q]
  exact finsetBoxSum_congr₃ fun q _ => (smul_box_smul _ _ _).symm
theorem comb_single {a : Λ × Fin n → ℝ≥0} (q : Λ × Fin n) (ha : ∀ q' ≠ q, a q' = 0) :
    comb₁ T a E = a q • (T q.1).G (q.2 + 1) E :=
  (flat_cone T hE h).finsetBoxSum_single₂ (Finset.mem_univ q) (term_mem T hE h a q) fun q' _ e => by
    rw [ha q' e, HCone.zero_smul]
theorem inner_jetCombination {z : W.M.F} (hz : z ∈ cone T E) (a : Λ × Fin n → ℝ≥0) :
    ip z (comb₁ T a E) = ∑ l, ∑ j, a (l, j) * ip z ((T l).G (j + 1) E) := by
  rw [comb₁, (flat_cone T hE h).inner_finsetBoxSum hz fun q _ => term_mem T hE h a q, Fintype.sum_prod_type]
  simp only [coneInner_smul_right]
theorem gram_comb (a b : Λ × Fin n → ℝ≥0) : ip (comb₁ T a E) (comb₁ T b E) =
    ∑ l, ∑ j, ∑ j', (a (l, j) * b (l, j') : ℝ) * (min (j : ℕ) j' + 1) * wd η := by
  rw [coneInner_comm, inner_jetCombination T hE h (comb_mem T E b)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [coneInner_comm, inner_jetCombination T hE h (jet_mem T E l j.2), Finset.sum_eq_single l (fun l' _ e => Finset.sum_eq_zero
    fun j' _ => by rw [inner_jet_jet T hE h l l' j.2 j'.2, ite_eq_right e.symm, mul_zero]) (by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [inner_jet_jet T hE h l l j.2 j'.2, ite_eq_left rfl, Nat.succ_min_succ]
  push_cast
  ring
theorem mass_comb (a : Λ × Fin n → ℝ≥0) :
    ip (comb₁ T a E) (FZ W E) = ∑ l, ∑ j, (a (l, j) : ℝ) * (j + 1) * wd η := by
  rw [coneInner_comm, inner_jetCombination T hE h (top_mem T E)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [((T l).G_mass _ j.2 E hE).1]
  push_cast
  ring

omit hE in
theorem isNormalPoint_jet_comb (a : Λ × Fin n → ℝ≥0) : IsNormalPoint (comb₁ T a) where
  eqv g E hE := by
    rw [comb₁, renaming_smul_finsetBoxSum]
    exact finsetBoxSum_congr₃ fun q _ => by rw [smul_comm, ((T q.1).GWindowIsNormalPoint _ q.2.2).eqv g E hE]
  inN E hE := (cone_sub hE h (comb_mem T E a)).1

omit [W.IsDense] hE h
theorem comb_zero (E : NameSampleSpace → ZMod (p ^ n)) : comb₁ T 0 E = 0 := finsetBoxSum_eq_zero fun _ _ => HCone.zero_smul _
theorem comb_smul (t : ℝ≥0) (a : Λ × Fin n → ℝ≥0) (E : NameSampleSpace → ZMod (p ^ n)) : comb₁ T (t • a) E = t • comb₁ T a E := by
  rw [comb₁, comb₁, smul_finsetBoxSum]
  exact finsetBoxSum_congr₃ fun q _ => mul_smul _ _ _
theorem comb_unit (a : Λ × Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : Unif E) :
    comb₁ T a (fun ω => β * E ω) = comb₁ T a E :=
  finsetBoxSum_congr₃ fun q _ => by rw [(T q.1).G_unit _ q.2.2 β E hE]
theorem comb_mod (a : Λ × Fin n → ℝ≥0) {E E' : NameSampleSpace → ZMod (p ^ n)}
    (e : ∀ l (j : Fin n), a (l, j) ≠ 0 → ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E ω - E' ω) :
    comb₁ T a E = comb₁ T a E' :=
  finsetBoxSum_congr₃ fun q _ => by
    rcases eq_or_ne (a q) 0 with h0 | h0
    · rw [h0, HCone.zero_smul, HCone.zero_smul]
    · rw [(T q.1).G_mod _ q.2.2 E E' (e q.1 q.2 h0)]

end AbcFoundations.JetTheory.WindowJets
