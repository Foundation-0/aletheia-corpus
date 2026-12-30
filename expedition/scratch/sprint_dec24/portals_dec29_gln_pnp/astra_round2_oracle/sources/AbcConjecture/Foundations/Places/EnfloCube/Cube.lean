module

public import AbcConjecture.Foundations.Places.Folner.Defs
public import AbcConjecture.Foundations.Places.EnfloCube.RealAnalysis
import AbcConjecture.Foundations.Preliminaries.Probability.Quadrant

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace AbcFoundations.EnfloCube
open HCone Hadamard
set_option warn.classDefReducibility false

section Pairs
variable {N : Type} [Alphabet N] {Q : LeveledPartitionParty N → Prop} {f : SysFun N} {x x' : LeveledPartitionParty N}

theorem valid_pair (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (Sys.pair x x' ϑ).Valid Q :=
  ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩

theorem pair_swap (h : Laws Q f) (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    f (Sys.pair x x' ϑ) = ϑ + f (Sys.pair x' x (-ϑ)) := by
  have le : ∀ {x x' : LeveledPartitionParty N}, Q x → Q x' → ∀ ϑ, f (Sys.pair x x' ϑ) ≤ ϑ + f (Sys.pair x' x (-ϑ)) :=
    fun {x x'} hx hx' ϑ => by
      have hv := valid_pair hx' hx (-ϑ)
      have raise := h.raise _ ϑ hv
      rw [Fintype.card_unit, Nat.cast_one, one_mul, add_comm] at raise
      rw [← raise]
      refine h.mono _ _ 1 1 (Matrix.of fun b b' => if b = b' then 0 else 1) ⟨hv.1, hv.2⟩ (valid_pair hx hx' ϑ)
        (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ ?_
      · ext _ b
        rw [Matrix.one_mul, Matrix.mul_apply]
        cases b <;> simp [Sys.pair, Sys.withβ]
      · rintro (_ | _) (_ | _) <;> simp [Sys.pair, Sys.withβ]
  have back := le hx' hx (-ϑ)
  rw [neg_neg] at back
  linarith [le hx hx' ϑ]

variable (f x x') in
def gap (ϑ : ℝ) : ℝ := (f (Sys.pair x x' ϑ) - ϑ) + (f (Sys.pair x' x ϑ) - ϑ)

theorem gap_comm : gap f x x' = gap f x' x := funext fun _ => add_comm _ _

theorem gap_move (h : Laws Q f) (hx : Q x) (hx' : Q x') {g : Equiv.Perm (Omega N)} (hg : IsRenaming g) :
    gap f (x.move g) (x'.move g) = gap f x x' := by
  have e : ∀ {x x' : LeveledPartitionParty N}, Q x → Q x' → ∀ ϑ, f (Sys.pair (x.move g) (x'.move g) ϑ) = f (Sys.pair x x' ϑ) :=
    fun hx hx' ϑ => by
      rw [← h.move _ g (valid_pair hx hx' ϑ) hg]
      simp only [Sys.pair, Sys.mapLeveledPartitionParty, apply_ite (LeveledPartitionParty.move g)]
  funext ϑ
  rw [gap, e hx hx', e hx' hx, gap]

theorem gap_add (h : Laws Q f) (hx : Q x) (hx' : Q x') {I I' : Finset N} (hI : x.IsOn I) (hI' : x'.IsOn I)
    {w : LeveledPartitionParty N} (hw : Q w) (hw' : w.IsOn I') (hd : Disjoint I I') : gap f (x.add w) (x'.add w) = gap f x x' := by
  have e : ∀ {x x' : LeveledPartitionParty N}, Q x → Q x' → x.IsOn I → x'.IsOn I → ∀ ϑ,
      f (Sys.pair (x.add w) (x'.add w) ϑ) = f (Sys.pair x x' ϑ) := fun hx hx' hI hI' ϑ => by
    rw [← h.context _ I I' w (valid_pair hx hx' ϑ) (fun b => by cases b; exacts [hI, hI']) hw hw' hd]
    simp only [Sys.pair, Sys.mapLeveledPartitionParty, apply_ite fun y : LeveledPartitionParty N => y.add w]
  funext ϑ
  rw [gap, e hx hx' hI hI', e hx' hx hI' hI, gap]

variable [DecidableEq N]

theorem ell_eq (R : VolumeRealization Q f) (h : Laws Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X} (hn : n.pt.1 = R.U x)
    (hn' : n'.pt.1 = R.U x') (ϑ : ℝ) : Chain.ell n n' ϑ = f (Sys.pair x x' ϑ) - ϑ := by
  have shift : (ShiftLat.shift ϑ n'.pt).1 = R.T.pw (-ϑ) n'.pt.1 := by
    rw [R.T.power_eq_shift, neg_neg]
    rfl
  have idx := Closed.idx_eq_vol n.pt.2 (n.pt ⊓ ShiftLat.shift ϑ n'.pt).2
  rw [Closed.idx, Sublattice.coe_inf, R.T.rel_inf, R.T.rel_of_le inf_le_left, ENNReal.toReal_zero, sub_zero] at idx
  rw [← R.rel_U hx hx' h, ← hn, ← hn', ← shift, idx]
  rfl

theorem gap_eq_ell (R : VolumeRealization Q f) (h : Laws Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X} (hn : n.pt.1 = R.U x)
    (hn' : n'.pt.1 = R.U x') : gap f x x' = fun ϑ => Chain.ell n n' ϑ + Chain.ell n' n ϑ :=
  funext fun ϑ => by rw [ell_eq R h hx hx' hn hn', ell_eq R h hx' hx hn' hn, gap]
end Pairs

section Chains
variable {L : Type*} [Lattice L] [ShiftLat L] (F G : Chain L)
theorem ell_nonneg (r : ℝ) : 0 ≤ Chain.ell F G r := ValLat.rel_nonneg _ _
theorem antitone_ell : Antitone (Chain.ell F G) := fun _ _ h => ValLat.rel_anti_right _ (G.shift_mono h)
theorem chain_dist_sq : dist F G ^ 2 = 2 * ∫ r in Ioi (0 : ℝ), (Chain.ell F G r + Chain.ell G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg (ell_nonneg F G r) (ell_nonneg G F r)))
end Chains

section Cube
variable {q : ℕ} {I : Finset Name} {x : Bool → LeveledPartitionParty Name}

variable (x) in
def cube (A : Finset (Fin q)) (s : Fin q → Bool) : LeveledPartitionParty Name := LeveledPartitionParty.sum A fun i => (x (s i)).copy i

variable (I) in
def blocks (A : Finset (Fin q)) : Finset Name := A.biUnion fun i => I.image (Name.emb i)

private theorem disjoint_block {i j : Fin q} (h : i ≠ j) : Disjoint (I.image (Name.emb i)) (I.image (Name.emb j)) := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
  exact h (Fin.ext (Name.emb_inj e).1).symm

theorem disjoint_blocks {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) :
    Disjoint (I.image (Name.emb i)) (blocks I A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun _ hj => disjoint_block fun e => h (e ▸ hj)

theorem cube_insert (A : Finset (Fin q)) (i : Fin q) (s : Fin q → Bool) :
    cube x (insert i A) s = ((x (s i)).copy i).add (cube x A s) := LeveledPartitionParty.sum_insert A i _

theorem cube_update {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) (s : Fin q → Bool) (b : Bool) :
    cube x A (Function.update s i b) = cube x A s := by
  have e : ∀ t, ∀ j ∈ A, (x (Function.update s i b j)).copy j t = (x (s j)).copy j t := fun t j hj => by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj h)]
  funext t
  simp only [cube, LeveledPartitionParty.sum, Finset.sup_congr rfl (e t), Finset.inf_congr rfl (e t)]

variable (hx : ∀ b, (x b).IsOn I)
include hx

theorem isOn_cube (A : Finset (Fin q)) (s : Fin q → Bool) : (cube x A s).IsOn (blocks I A) :=
  LeveledPartitionParty.isOn_sum A _ _ (fun _ _ => (hx _).copy _) fun _ _ _ _ => disjoint_block

variable {f : SysFun Name} (h : Laws LeveledPartitionParty.Plus f)
include h

theorem gap_copy (c : ℕ) (b : Bool) : gap f ((x b).copy c) ((x !b).copy c) = gap f (x true) (x false) := by
  obtain ⟨g, -, -, hg⟩ := exists_renaming_copy c I
  rw [hg _ (hx _), hg _ (hx _), gap_move h ⟨I, hx _⟩ ⟨I, hx _⟩ g.2]
  cases b
  exacts [gap_comm, rfl]

theorem gap_edge (s : Fin q → Bool) (i : Fin q) :
    gap f (cube x Finset.univ s) (cube x Finset.univ (Function.update s i !s i)) = gap f (x true) (x false) := by
  have out := Finset.notMem_erase i Finset.univ
  rw [← Finset.insert_erase (Finset.mem_univ i), cube_insert, cube_insert, cube_update out, Function.update_self,
    gap_add h ⟨_, (hx _).copy _⟩ ⟨_, (hx _).copy _⟩ ((hx _).copy _) ((hx _).copy _) ⟨_, isOn_cube hx _ s⟩
      (isOn_cube hx _ s) (disjoint_blocks out), gap_copy hx h]
end Cube

section Zero
variable (Z : Full) {x x' : LeveledPartitionParty Name}

theorem J_pair (hx : x.Plus) (hx' : x'.Plus) (ϑ : ℝ) :
    Z.J (Sys.pair x x' ϑ) = ϑ + normalExcess (dist (Z.F x) (Z.F x')) ϑ := by
  obtain ⟨p, q, r, h⟩ := Z.normal x x' hx hx'
  have law : Fil.law2 (Z.F x) (Z.F x') = normalPair p q r :=
    Fil.jointLaw_unique _ _ fun a b => (normalPair_quadrant p q r a b).trans (h a b).symm
  rw [Z.rep.pair_eq isLeveledPartitionPartyClass_plus Z.model hx hx', law, integral_excess_normalPair]
  rw [Fil.dist_sq, law, integral_sub_sq_normalPair]

theorem gap_J (hx : x.Plus) (hx' : x'.Plus) :
    gap Z.J x x' = fun ϑ => 2 * normalExcess (dist (Z.F x) (Z.F x')) ϑ := by
  funext ϑ
  rw [gap, J_pair Z hx hx', J_pair Z hx' hx, dist_comm (Z.F x')]
  ring

theorem dist_add_sq {I I' : Finset Name} {y y' : LeveledPartitionParty Name} (hx : x.IsOn I) (hx' : x'.IsOn I) (hy : y.IsOn I')
    (hy' : y'.IsOn I') (hd : Disjoint I I') : dist (Z.F (x.add y)) (Z.F (x'.add y')) ^ 2 =
      dist (Z.F x) (Z.F x') ^ 2 + dist (Z.F y) (Z.F y') ^ 2 := by
  have step : ∀ {A : Finset Name} {z : LeveledPartitionParty Name}, z.IsOn A → ∀ a,
      PP.Word (stepsOn LeveledPartitionParty.Plus Z.F A) Unit ((Z.F z).step a) := fun hz a => .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [Z.add _ _ _ _ hx hy hd, Z.add _ _ _ _ hx' hy' hd]
  exact FiniteLengthSystem.Indep.dist_box_sq (Z.prod.indep hd) (PP.closed_word _) (PP.closed_word _) Z.rep.mass (step hx) (step hy)
    (step hx') (step hy') ((Z.rep.mean_eq isLeveledPartitionPartyClass_plus Z.model ⟨I, hx⟩).1.trans
      (Z.rep.mean_eq isLeveledPartitionPartyClass_plus Z.model ⟨I, hx'⟩).1.symm)

theorem dist_sq_eq_gap (hx : x.Plus) (hx' : x'.Plus) : IntegrableOn (gap Z.J x x') (Ioi 0) ∧
    dist (Z.F x) (Z.F x') ^ 2 = 2 * ∫ ϑ in Ioi 0, gap Z.J x x' ϑ := Z.rep.dist_sq_eq isLeveledPartitionPartyClass_plus Z.model hx hx'

theorem dist_cube_sq {q : ℕ} {I : Finset Name} {x : Bool → LeveledPartitionParty Name} (hx : ∀ b, (x b).IsOn I) (A : Finset (Fin q))
    (s : Fin q → Bool) : dist (Z.F (cube x A s)) (Z.F (cube x A fun i => !s i)) ^ 2 =
      A.card * dist (Z.F (x true)) (Z.F (x false)) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp [cube, LeveledPartitionParty.sum_empty]
  | insert i A hi ih =>
    rw [cube_insert, cube_insert, dist_add_sq Z ((hx _).copy _) ((hx _).copy _) (isOn_cube hx _ _) (isOn_cube hx _ _)
      (disjoint_blocks hi), ih, (dist_sq_eq_gap Z ⟨_, (hx _).copy _⟩ ⟨_, (hx _).copy _⟩).2,
      gap_copy hx Z.model.laws, ← (dist_sq_eq_gap Z ⟨_, hx _⟩ ⟨_, hx _⟩).2, Finset.card_insert_of_notMem hi]
    push_cast
    ring
end Zero

section Prime
variable (Z : Full) {ℓ : ℕ} (hℓ : ℓ.Prime) {x x' : LeveledPartitionParty Name}
include hℓ

theorem log_mul_sub_le {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : Sys Name ρ κ}
    (hs : s.Valid LeveledPartitionParty.Plus) {C : ℝ} (hC : ∀ sh w, IsCouplingForMatrix s.v sh w → couplingLogRatioSumCost s.v w ≤ C) :
    Real.log ℓ * (Z.J s - Z.Δ ℓ s) ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨sh, w, -, hw, le⟩ := Z.model.towers.star s hs {ℓ} (by simpa using hℓ) ε hε
  rw [Finset.sum_singleton] at le
  exact le.trans (add_le_add (hC sh w hw) le_rfl)

theorem gap_sub_le (hx : x.Plus) (hx' : x'.Plus) (ϑ : ℝ) : gap Z.J x x' ϑ - 2 ≤ gap (Z.Δ ℓ) x x' ϑ := by
  have one : ∀ {x x' : LeveledPartitionParty Name}, x.Plus → x'.Plus → Z.J (Sys.pair x x' ϑ) - Z.Δ ℓ (Sys.pair x x' ϑ) ≤ 1 :=
    fun hx hx' => by
      have two : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
      refine le_of_mul_le_mul_left ?_ (Real.log_pos (one_lt_two.trans_le two))
      rw [mul_one]
      exact (log_mul_sub_le Z hℓ (valid_pair hx hx' ϑ) fun _ _ => couplingLogRatioSumCost_pair).trans (Real.log_le_log two_pos two)
  rw [gap, gap]
  linarith [one hx hx', one hx' hx]

variable (R : VolumeRealization LeveledPartitionParty.Plus (Z.Δ ℓ))
include R

theorem exists_points : ∃ n : {x : LeveledPartitionParty Name // x.Plus} → R.T.X, ∀ x x', IntegrableOn (gap (Z.Δ ℓ) x.1 x'.1) (Ioi 0) ∧
    Antitone (gap (Z.Δ ℓ) x.1 x'.1) ∧ (∀ ϑ, 0 ≤ gap (Z.Δ ℓ) x.1 x'.1 ϑ) ∧
      dist (n x) (n x') ^ 2 = 2 * ∫ ϑ in Ioi 0, gap (Z.Δ ℓ) x.1 x'.1 ϑ := by
  have hf := Z.model.under_prime hℓ
  choose n hn _ using fun x : {x : LeveledPartitionParty Name // x.Plus} => R.exists_pt isLeveledPartitionPartyClass_plus Z.model hf x.2
  refine ⟨n, fun x x' => ?_⟩
  rw [gap_eq_ell R hf.laws x.2 x'.2 (hn x) (hn x')]
  exact ⟨(Chain.integrableOn_ell _ _).add (Chain.integrableOn_ell _ _), (antitone_ell _ _).add (antitone_ell _ _),
    fun _ => add_nonneg (ell_nonneg _ _ _) (ell_nonneg _ _ _), chain_dist_sq _ _⟩

theorem integral_gap_le {I : Finset Name} {x : Bool → LeveledPartitionParty Name} (hx : ∀ b, (x b).IsOn I) :
    ∫ ϑ in Ioi 0, gap Z.J (x true) (x false) ϑ ≤ ∫ ϑ in Ioi 0, gap (Z.Δ ℓ) (x true) (x false) ϑ := by
  obtain ⟨n, hn⟩ := exists_points Z hℓ R
  have plus : ∀ b, (x b).Plus := fun b => ⟨I, hx b⟩
  refine integral_le_of_scaled (dist_sq_eq_gap Z (plus _) (plus _)).1 fun k hk ξ hξ => ?_
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  let y : (Fin (k ^ 2) → Bool) → {x : LeveledPartitionParty Name // x.Plus} :=
    fun s => ⟨cube x Finset.univ s, _, isOn_cube hx _ s⟩
  have diag : ∀ s, 2 * ((k : ℝ) ^ 2 * (∫ t in (0 : ℝ)..ξ, gap Z.J (x true) (x false) t) - 2 * k * ξ) ≤
      dist (n (y s)) (n (y fun i => !s i)) ^ 2 := fun s => by
    obtain ⟨int, -, nonneg, e⟩ := hn (y s) (y fun i => !s i)
    have dist : dist (Z.F (y s)) (Z.F (y fun i => !s i)) = k * dist (Z.F (x true)) (Z.F (x false)) := by
      rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_cube_sq Z hx, mul_pow]
      simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (le_integral_of_scaled ?_ int nonneg pos hξ fun t => ?_) zero_le_two
    · exact gap_J Z (plus _) (plus _) ▸ (continuous_normalExcess _).const_mul 2
    · refine le_of_eq_of_le ?_ (gap_sub_le Z hℓ (y s).2 (y _).2 _)
      simp only [gap_J Z (plus _) (plus _), gap_J Z (y _).2 (y _).2, dist, normalExcess_mul pos.le]
      ring
  have edge : ∀ s i, dist (n (y s)) (n (y (Function.update s i !s i))) ^ 2 =
      2 * ∫ ϑ in Ioi 0, gap (Z.Δ ℓ) (x true) (x false) ϑ := fun s i => by
    rw [(hn _ _).2.2.2, gap_edge hx (Z.model.towers.laws ℓ hℓ)]
  have cube := (Finset.sum_le_sum fun s _ => diag s).trans (enflo_cube_inequality (k ^ 2) fun s => n (y s))
  simp only [edge, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at cube
  linarith [le_of_mul_le_mul_left cube (Nat.cast_pos.2 Fintype.card_pos)]

theorem pair_eq_of_nonneg (hx : x.Plus) (hx' : x'.Plus) {ϑ : ℝ} (hϑ : 0 ≤ ϑ) :
    Z.Δ ℓ (Sys.pair x x' ϑ) = Z.J (Sys.pair x x' ϑ) := by
  have le : ∀ {x x' : LeveledPartitionParty Name}, x.Plus → x'.Plus → ∀ ϑ, Z.Δ ℓ (Sys.pair x x' ϑ) ≤ Z.J (Sys.pair x x' ϑ) :=
    fun hx hx' ϑ => Z.model.towers.le ℓ hℓ _ (valid_pair hx hx' ϑ)
  obtain ⟨I, hI⟩ := LeveledPartitionParty.exists_common (fun b => bif b then x else x') fun b => by cases b; exacts [hx', hx]
  obtain ⟨n, hn⟩ := exists_points Z hℓ R
  obtain ⟨int, anti, -⟩ := hn ⟨x, hx⟩ ⟨x', hx'⟩
  have e := eq_of_integral_le int (dist_sq_eq_gap Z hx hx').1
    (fun t => add_le_add (sub_le_sub_right (le hx hx' t) t) (sub_le_sub_right (le hx' hx t) t))
    (integral_gap_le Z hℓ R hI) anti (gap_J Z hx hx' ▸ (continuous_normalExcess _).const_mul 2) hϑ
  rw [gap, gap] at e
  linarith [le hx hx' ϑ, le hx' hx ϑ]
end Prime

end AbcFoundations.EnfloCube
