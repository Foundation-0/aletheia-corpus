import AbcConjecture.NumberFields.Effective.Homogenization.StatementLaws
import AbcConjecture.NumberFields.Effective.Homogenization.DatumHypotheses
import AbcConjecture.NumberFields.Calculus.StageInduction

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial BlockC BlockC.Claim

namespace RelationTransfer
variable {ι κ φ : Type} {m s k : ℕ} {τ : ι → ℝ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem normedDegree_mul_pow {L : Type} (v : Var fun _ : L => m + 1) : dv p v * (p : ℝ) ^ m = (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [dv]
  field_simp
  ring

theorem deg_omega_mul_pow_eq_natWeight (a : Mon fun _ : Tw' ι φ s => m + 1) :
    deg p (omH (m + 1) k τ) a * (p : ℝ) ^ m = wtN p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [deg, wtN]
  | add a b ha hb => rw [deg_add, add_mul, ha, hb, wtN, wtN, wtN, map_add, Nat.cast_add]
  | single v c =>
    have e : omH (m + 1) k τ v.1.1 = omN (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [omH, omN]
    rw [PowerLocus.deg_single, wtN, Finsupp.weight_single, mul_assoc, mul_assoc, normedDegree_mul_pow, e, smul_eq_mul]
    push_cast
    rfl

theorem mem_wLe {N : ℕ} {F : O K fun _ : Tw' ι φ s => m + 1} :
    F ∈ weightLeSubmodule p K (m + 1) k τ N ↔ F ∈ weightedDegreeLE p _ K (omH (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  show wtN p (m + 1) k τ a ≤ N ↔ deg p _ a ≤ _
  rw [le_div_iff₀ hp, deg_omega_mul_pow_eq_natWeight, Nat.cast_le]

theorem dehom_mem {N : ℕ} {T : O K fun _ : Tw' ι φ s => m + 1} (h : T ∈ wEq p K (m + 1) k τ N) :
    dehom K (m + 1) m.succ_pos T ∈ weightLeSubmodule p K (m + 1) k τ N := by
  classical
  have key := (WittJetsTheory.filLe K fun v : Var (fun _ : Tw' ι φ s => m + 1) =>
      ((omN (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).aeval_eq (WittJetsTheory.C_mem_filLe _)
    (fun v => ((omN (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
    (fun v => dehom K (m + 1) m.succ_pos (X v)) N T (fun v _ => by
      rw [dehom, aeval_X]
      split_ifs
      · exact WittJetsTheory.filLe_mono _ (Int.natCast_nonneg _) (WittJetsTheory.Fil.one _)
      · exact WittJetsTheory.X_mem_filLe _ v)
    fun a ha => by rw [WittJetsTheory.weight_cast]; exact congrArg _ (h ha)
  intro a ha
  have e : aeval (fun v => dehom K (m + 1) m.succ_pos (X v)) T = dehom K (m + 1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := WittJetsTheory.mem_filLe.1 (e ▸ key) a ha
  rw [WittJetsTheory.weight_cast] at this
  exact Int.ofNat_le.1 this

variable [Fintype κ] [DecidableEq κ]

def second (κ : Type) [Fintype κ] : Finset (κ ⊕ κ) := Finset.univ.map Function.Embedding.inr

theorem ev_mul_mem {x : ℝ} {B : O K fun _ : κ => m + 1} (h : B ∈ weightedDegreeGE p _ K 1 1 ⊓ weightedDegreeLE p _ K 1 x) :
    ev K _ (fun i => uni p (fun _ : κ ⊕ κ => m + 1) K (.inl i) * uni p (fun _ : κ ⊕ κ => m + 1) K (.inr i)) B ∈
      weightedDegreeGE p _ K (towerIndicator (second κ)) 1 ⊓ weightedDegreeLE p _ K 1 ((2 : ℕ) * x) := by
  refine ⟨Claim.map_mem _ fun a ha => ?_, PowerLocus.ev_dLe (fun _ => le_rfl) (fun i => ?_) h.2⟩
  · have hi : ∀ y : κ ⊕ κ, WittJetsTheory.ComponentsInFiltration (indFil (fun _ : κ ⊕ κ => m + 1) K (m + 1) (second κ) (0 : Pt p _ K))
        (if y ∈ second κ then -1 else 0) m (uni p (fun _ : κ ⊕ κ => m + 1) K y) := fun y => by
      have := uni_sub_isobaric_indFil (dep := fun _ : κ ⊕ κ => m + 1) (K := K) (n := m + 1) (second κ) (0 : Pt p _ K) y
        (Nat.lt_succ_self m)
      simpa [Pt.map] using this
    have h1 := PowerLocus.ev_monomial_dGe (dep := fun _ : κ ⊕ κ => m + 1) (fun _ => le_rfl)
      (fun i => ((hi (.inl i)).mul (hi (.inr i))).of_eq (by simp [second])) a
    rw [tr_zero, AlgHom.id_apply] at h1
    exact mem_dGe.2 fun b hb => (mem_dGe.1 h.1 a ha).trans (mem_dGe.1 h1 b hb)
  · exact ((uni_isobaric_degFil (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inl i) m).mul
      (uni_isobaric_degFil (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inr i) m)).of_eq (by simp)

theorem exists_factor {b : Pt p κ (O K fun _ : Tw' ι φ s => m + 1)}
    {r : Pt p (Rl' κ φ s) (O K fun _ : Tw' ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ} (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ weightLeSubmodule p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : Mon (fun _ : Tw' ι φ s => m + 1) | ∀ v, a v ≠ 0 → v.1.1 = tT ∧ 0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ wEq p K (m + 1) k τ (e i * p ^ j))
    (a : Mon fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : O K fun _ : Tw' ι φ s => m + 1) (a' : Mon fun _ : Rl' κ φ s => m + 1),
      ev K _ (Sum.elim b fun i => WittVector.map (dehom K (m + 1) m.succ_pos).toRingHom (r (.inl i))) (monomial a 1) =
        dehom K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ wEq p K (m + 1) k τ N ∧ deg p 1 a' = deg p (towerIndicator (second κ)) a ∧
      (N : ℝ) ≤ c * deg p 1 a * (p : ℝ) ^ m ∧
      β ∈ weightedDegreeLE p _ K (omH (m + 1) k τ) (m * deg p 1 a) ∧ β ∈ weightedDegreeLE p _ K 1 (m * deg p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : Tw' ι φ s → ℝ) {x : ℝ}, 0 ≤ x → (1 : O K fun _ : Tw' ι φ s => m + 1) ∈ weightedDegreeLE p _ K ω x :=
    fun ω x hx => weightedDegreeLE_mono hx (by simpa using dLe_pow (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0)
  have one' : ev K (fun _ : Rl' κ φ s => m + 1) r (monomial 0 1) ∈ wEq p K (m + 1) k τ 0 := fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure (Set.range fun v => (Finsupp.single v 1 : Mon fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [deg], by simp [deg], one _ (by simp [deg]), one _ (by simp [deg])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, e3, e4, e5, e6⟩ := hx
    obtain ⟨N', β', a'', f1, f2, f3, f4, f5, f6⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ), (monomial (u + v) 1 : MvPolynomial σ K) = monomial u 1 * monomial v 1 :=
      fun u v => by rw [MvPolynomial.monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, hv, rfl⟩ := support_mul_add hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 hv))
    · rw [deg_add, deg_add, e3, f3]
    · rw [deg_add, Nat.cast_add]
      linarith
    · rw [deg_add, mul_add]
      exact dLe_mul e5 f5
    · rw [deg_add, mul_add]
      exact dLe_mul e6 f6
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := normedDegree_mul_pow (p := p) v
    have h0 := (varDegree_pos (p := p) v).le
    simp only [PowerLocus.deg_single v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : O K fun _ : κ ⊕ κ => m + 1) = X v from rfl, ev_X]
    generalize hv : dv p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := mem_wLe.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [deg, towerIndicator, second],
        by rw [Nat.cast_zero]; positivity, h1,
        mem_dLe.2 fun z hz => le_trans (le_of_eq ?_) (mem_dLe.1 h1 z hz)⟩
      simp only [deg, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : Var fun _ : Rl' κ φ s => m + 1, w.1 = (.inl i, j) := ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have ew : ev K (fun _ : Rl' κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) = (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : O K fun _ : Rl' κ φ s => m + 1) = X w from rfl, ev_X, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [ew, mul_one]; rfl, ew ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [PowerLocus.deg_single, ← hv]
        simp [towerIndicator, second, dv, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)
end RelationTransfer
open RelationTransfer

theorem relTransfer_of_laws (hH : HomLaws) (hΦ : PhiLaws) (hB : InverseSeriesLaws) (hP : RelPhi) (hR : RelHomog) : RelTransfer := by
  classical
  intro ι κ φ _ _ _ n s k hn c4 τ ρ u p _ hτ hρ
  rintro _ ⟨B, hBm, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι φ (m + 1) s k hn τ p (JetTheory.Kb p)
  have κle := fun l => HomogenisedDatumHypotheses.kap_le (m + 1) k τ l (hτ l).2
  obtain ⟨dA, dA'⟩ := (hΦ ι φ (m + 1) s k hn τ p (JetTheory.Kb p) A).2.2.1 k (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (mem_dLe.2 fun a ha => (deg_mono (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (κle l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mem_dLe.1 hA a ha) (Nat.cast_nonneg _))
        simp only [deg, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := exists_factor (r := rNew (s := s) p (m + 1) k τ ρ u) (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (HomogenisedDatumHypotheses.maxWeight_le_totalDegree_mul _ (ρ i) _ κle).trans (Nat.mul_le_mul_right _ (hρ i)))
    (fun i => hB ι φ (m + 1) s k τ p (JetTheory.Kb p) (MaxSupportWeight (kap (m + 1) k τ) (ρ i))) (hR ι κ φ (m + 1) s k τ ρ u p)
  have phi := hP ι κ φ (m + 1) s k hn τ ρ u p
  have room : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤ LargeWeight (m + 1) k := by
    have pw : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := pw 4 (by norm_num)
    have h3 := pw 3 (by norm_num)
    have h4 := pw 1 (by norm_num)
    rw [LargeWeight, homogenizationDegree]
    nlinarith
  have big : 2 * k ≤ kH k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [kH]
    omega
  generalize homogenisingSubst (s := s) (φ := φ) p (JetTheory.Kb p) (m + 1) k τ = Φ at dA dA' phi ⊢
  generalize hz : (Sum.elim (fun i => bK (ι := ι) (φ := φ) (s := s) p (JetTheory.Kb p) (m + 1)
    (MaxSupportWeight (kap (m + 1) k τ) (ρ i))) fun i => WittVector.map (dehom (JetTheory.Kb p) (m + 1) m.succ_pos).toRingHom
      (rNew (s := s) p (m + 1) k τ ρ u (.inl i))) = z at fac
  have e : Φ (ev (JetTheory.Kb p) _ (wittRelations p (m + 1) ρ) B) = ev (JetTheory.Kb p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (JetTheory.Kb p) _ (fun i => uni p (fun _ : κ ⊕ κ => m + 1) (JetTheory.Kb p) (.inl i) *
        uni p (fun _ : κ ⊕ κ => m + 1) (JetTheory.Kb p) (.inr i)) B) := by
    rw [map_ev, map_ev]
    refine DFunLike.congr_fun (ev_congr fun i => ?_) B
    have t := fun y => truncate_map_uni (K := JetTheory.Kb p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := WittJetsTheory.truncate_eq_iff.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (aeval (ptNu p (JetTheory.Kb p) (m + 1)) (hom (s := s) (kap (m + 1) k τ) (MaxSupportWeight (kap (m + 1) k τ) (ρ i)) (ρ i))) :=
      WittJetsTheory.truncate_eq_iff.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [Pt.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, hZ⟩ : ∃ Z : Submodule (JetTheory.Kb p) (O (JetTheory.Kb p) fun _ : Tw' ι φ s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ weightedDegreeLE p _ _ (omH (m + 1) k τ) (LargeWeight (m + 1) k) ∧ HomogenizeAtWeight p _ (m + 1) k hn τ (LargeWeight (m + 1) k) (X * Φ A) ∈
        null₀ p _ (m + 1) (kH k) (rNew (s := s) p (m + 1) k τ ρ u) * weightedDegreeLE p _ _ 1 (2 * (LargeWeight (m + 1) k : ℝ)) :=
    ⟨(weightedDegreeLE p _ _ (omH (m + 1) k τ) (LargeWeight (m + 1) k) ⊓ (null₀ p _ (m + 1) (kH k) (rNew (s := s) p (m + 1) k τ ρ u) *
      weightedDegreeLE p _ _ 1 (2 * (LargeWeight (m + 1) k : ℝ))).comap ({
        toFun := HomogenizeAtWeight p _ (m + 1) k hn τ (LargeWeight (m + 1) k)
        map_add' := fun F G => (law _ 0 F G).2.2.1
        map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[JetTheory.Kb p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← hZ, e]
  refine Claim.map_mem _ fun a ha => ?_
  have lo := mem_dGe.1 (ev_mul_mem hBm).1 a ha
  have hi := mem_dLe.1 (ev_mul_mem hBm).2 a ha
  obtain ⟨N, β, a', e1, e2, e3, e4, e5, e6⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 e4).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have n2 := mul_le_mul_of_nonneg_left hi m0
  have room' := (Nat.cast_le (α := ℝ)).2 room
  have q1 : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have q2 : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 n2 room' dA dA' hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * LargeWeight (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ LargeWeight (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have n3 : (N' : ℝ) / (p : ℝ) ^ m = LargeWeight (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have w1 := dehom_mem e2
  have w2 : β * Φ A ∈ weightedDegreeLE p _ _ (omH (m + 1) k τ) (N' / (p : ℝ) ^ m) := weightedDegreeLE_mono (by linarith) (dLe_mul e5 dA)
  rw [hZ, e1, mul_assoc]
  refine ⟨weightedDegreeLE_mono (by linarith) (dLe_mul (mem_wLe.1 w1) w2), ?_⟩
  rw [HomogenizeAtWeight, Nat.add_sub_cancel, hN', (law N N' _ _).1 w1 (mem_wLe.2 w2), (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨mem_dGe.2 fun x hx => ?_, mem_dLe.2 fun x hx => ?_⟩, rfl⟩
    (weightedDegreeLE_mono ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (dLe_mul e6 dA')))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), e3]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), e3]
    refine ((deg_mono (fun l => ?_) a).trans hi).trans (by exact_mod_cast big)
    unfold towerIndicator
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith

theorem relTransferOf : RelTransferOf := fun hH hΦ hB _ hP hR => relTransfer_of_laws hH hΦ hB hP hR

end AbcNumberFields.E.Homog
