module

public import AbcConjecture.Foundations.JetTheory.Bands.MemberOperations
public import AbcConjecture.Foundations.JetTheory.TripodFiberFormula
public import AbcConjecture.Foundations.HarderNarasimhan.StrongCurve
public import AbcConjecture.Foundations.HarderNarasimhan.FiberTransfer
public import AbcConjecture.Foundations.HarderNarasimhan.GradedFiber
import AbcConjecture.Foundations.JetTheory.Bands.Star.Level
import AbcConjecture.Foundations.JetTheory.Bands.Star.Legs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N}
open Classical in
def hAll (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) : M.F :=
  hInf p (Finset.univ.map (rat p)) (fun v => z (Function.invFun (rat p) v)) t
def sR (z : OnePoint (ZMod p) → M.F) : ℝ := nrm (hAll z OnePoint.infty)
namespace Member
def star (X : Member a) (l : ℝ≥0) (t : OnePoint K) : M.F := hAll (fun s => l • X.leg s) t
def S (X : Member a) : ℝ := nrm (X.star 1 OnePoint.infty)
def Unstable (X : Member a) : Prop :=
  nrm (X.star 1 OnePoint.infty) = (p - 1) * nrm (X.leg OnePoint.infty)
def lineStar (X : Member a) : M.F := hAll (fun s => X.F (vecAt s)) OnePoint.infty
def theta (X : Member a) : ℝ := nrm X.lineStar ^ 2
def gap (X L : Member a) : ℝ :=
  dist (((p : ℝ≥0) + 1) • X.leg OnePoint.infty) ((2 : ℝ≥0) • L.leg OnePoint.infty)
structure IsUnstablePart (X P : Member a) : Prop where
  compat : Compat X P
  unstable₂ : P.Unstable
  eq : X.S = gap X P
end Member

section Nodes
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem invFun_rat (s : OnePoint (ZMod p)) : Function.invFun (rat (K := K) p) (rat p s) = s :=
  Function.leftInverse_invFun (rat p).injective s
theorem card_rat : (Finset.univ.map (rat (K := K) p)).card = p + 1 := by
  rw [Finset.card_map, Finset.card_univ, card_nodes]
theorem sum_rat {A : Type*} [AddCommMonoid A] (f : OnePoint (ZMod p) → A) :
    ∑ v ∈ Finset.univ.map (rat (K := K) p), f (Function.invFun (rat p) v) = ∑ s, f s := by
  simp only [Finset.sum_map, invFun_rat]
private theorem three_le_card : 3 ≤ (Finset.univ.map (rat (K := K) p)).card := by
  have := (Fact.out : p.Prime).two_le
  rw [card_rat]; omega
private theorem cast_card : ((Finset.univ.map (rat (K := K) p)).card : ℝ) - 2 = p - 1 := by
  rw [card_rat]; push_cast; ring
private theorem isStar_rat {z : OnePoint (ZMod p) → M.F} (ho : ∀ s t, s ≠ t → Fil.Opp (z s) (z t)) {n : ℝ}
    (hn : ∀ s, nrm (z s) = n) : IsStar (Finset.univ.map (rat p)) (fun v => z (Function.invFun (rat p) v)) n := by
  refine ⟨fun a ha b hb hab => ho _ _ ?_, fun _ _ => hn _⟩
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 ha
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hb
  rw [invFun_rat, invFun_rat]
  exact fun e => hab (congrArg _ e)
private theorem Member.isStar (X : Member a) : IsStar (Finset.univ.map (rat p))
    (fun v => X.leg (Function.invFun (rat p) v)) (nrm (X.leg OnePoint.infty)) :=
  isStar_rat (fun _ _ h => X.leg_opp h) fun s => X.nrm_leg s _
end Nodes
theorem sR_eq_nrm_hC (z : OnePoint (ZMod p) → M.F) :
    sR z = nrm (hC p (Finset.univ.map (rat p)) fun v => z (Function.invFun (rat p) v)) := (nrm_hC p _ _ _).symm
theorem harderNarasimhanNorm_mapF (φ : M.toPP.Hom N.toPP) (h : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A)
    (z : OnePoint (ZMod p) → M.F) : sR (fun s => FiniteLengthSystem.mapFiltration₂ φ h (z s)) = sR z :=
  (congrArg nrm (hInf_hom p _ _ _ φ h)).trans (norm_mapFiltration₂ φ h _)
theorem harderNarasimhanNorm_mobius (γ : GL (Fin 2) (ZMod p)) (z : OnePoint (ZMod p) → M.F) : sR (fun s => z (γ • s)) = sR z := by
  classical
  set γ' : GL (Fin 2) K := γ.map (algebraMap (ZMod p) K) with hγ
  have move : ∀ s, γ' • rat p s = rat p (γ • s) := fun s => (OnePoint.map_smul _ γ s).symm
  have nodes : (Finset.univ.map (rat p)).image (γ' • ·) = Finset.univ.map (rat (K := K) p) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and, exists_exists_eq_and, move]
    exact ⟨fun ⟨s, h⟩ => ⟨_, h⟩, fun ⟨s, h⟩ => ⟨γ⁻¹ • s, by rwa [smul_inv_smul]⟩⟩
  have h := strongFiber_mobius p (Finset.univ.map (rat p)) (fun v => z (γ • Function.invFun (rat p) v)) OnePoint.infty γ'
  rw [nodes, hInf_congr p _ _ (fun v => z (Function.invFun (rat p) v)) _ fun v hv => ?_] at h
  · exact (congrArg nrm h).symm.trans (hInf_nrm p _ _ _ _)
  · obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hv
    rw [inv_smul_eq_iff.2 ((move (γ⁻¹ • s)).trans (by rw [smul_inv_smul])).symm, invFun_rat, invFun_rat,
      smul_inv_smul]
theorem sR_p_smul (z : OnePoint (ZMod p) → M.F) : sR (fun s => (p : ℝ≥0) • z s) = p * sR z := by
  have h := hInf_smul p (fun v : OnePoint K => z (Function.invFun (rat p) v)) OnePoint.infty Finset.univ 1
  rw [pow_one] at h
  exact (hInf_nrm p _ _ _ _).trans ((congrArg nrm h).trans (nrm_smul _ _))
theorem Member.S_eq (X : Member a) : X.S = sR X.leg := by simp only [S, star, _root_.one_smul, sR]
theorem Member.unstable_iff (X : Member a) : X.Unstable ↔ X.S = (p - 1) * nrm (X.leg OnePoint.infty) := Iff.rfl

variable [IsAlgClosed K]
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
theorem sR_le_degen (hM : M.mass = 1) (d : FiniteLengthSystem.Degen M N) (z : OnePoint (ZMod p) → M.F) :
    sR z ≤ sR fun s => d.fil (z s) := hInf_degen p _ _ _ d _
theorem sR_le_add (hM : M.mass = 1) (z z' : OnePoint (ZMod p) → M.F) :
    sR z ≤ sR z' + ∑ s, dist (z s) (z' s) := by
  have h := hInf_lip p (Finset.univ.map (rat p)) (fun v : OnePoint K => z (Function.invFun (rat p) v))
    (fun v => z' (Function.invFun (rat p) v)) OnePoint.infty
  rw [sum_rat fun s => dist (z s) (z' s)] at h
  exact (dist_triangle _ (hAll z' OnePoint.infty) 0).trans ((add_le_add_left h _).trans_eq (add_comm _ _))
theorem sR_sq_le_of_pair (hM : M.mass = 1) (z : OnePoint (ZMod p) → M.F) {n t : ℝ} (hn : ∀ s, nrm (z s) ^ 2 = n)
    (ht : ∀ s s', s ≠ s' → ip (z s) (z s') = t) : sR z ^ 2 ≤ (p ^ 2 + 1) * n + 2 * p * t := by
  refine nrm_hInf_sq_le_of_pair card_rat (Fact.out : p.Prime).pos (fun _ _ => hn _) (fun v hv v' hv' h => ht _ _ ?_) _
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hv
  obtain ⟨s', -, rfl⟩ := Finset.mem_map.1 hv'
  rw [invFun_rat, invFun_rat]
  exact fun e => h (congrArg _ e)
theorem sR_sq_box_level (hM : M.mass = 1) (z : OnePoint (ZMod p) → M.F) {n n' : M.F} (h : Fil.Opp n n')
    (hk : ∀ s, Fil.Keeps n n' (z s)) (h0 : ∑ s, ip (z s) n = 0) :
    sR (fun s => z s ⊞₂ n) ^ 2 = sR z ^ 2 + (p + 1) ^ 2 * nrm n ^ 2 := by
  have h₁ := nrm_hInf_level_sq (p := p) (N := Finset.univ.map (rat p))
    (z := fun v : OnePoint K => z (Function.invFun (rat p) v)) h (fun _ _ => hk _) (fun _ => 1) (fun _ => 0)
    OnePoint.infty
  rw [sum_rat fun s => ip (z s) n, h0] at h₁
  simpa [card_nodes, sR, hAll] using h₁
theorem sR_foot (hM : M.mass = 1) (z : OnePoint (ZMod p) → M.F) (ho : ∀ s t, s ≠ t → Fil.Opp (z s) (z t)) {n : ℝ}
    (hn : ∀ s, nrm (z s) = n) (h : (p - 1) * n ≤ sR z) : sR (fun s => (2 / ((p : ℝ≥0) + 1)) • z s) = 0 := by
  rw [sR_eq_nrm_hC] at h ⊢
  refine (isStar_rat ho hn).nrm_hC_foot three_le_card (by rwa [cast_card]) ?_
  rw [card_rat]
  push_cast
  field_simp
namespace Member
variable {X Y Z L : Member a} (hM : M.mass = 1)
include hM
theorem star_smul (X : Member a) (l : ℝ≥0) (t) : X.star l t = (l • X).star 1 t := by
  simp only [star, leg_smul, _root_.one_smul]
theorem nrm_star (X : Member a) (l : ℝ≥0) (t) : nrm (X.star l t) = (l • X).S := by
  rw [star_smul hM]
  exact hInf_nrm p _ _ _ _
theorem Eqv.star (h : Eqv X Y) (l t) : X.star l t = Y.star l t := by simp only [Member.star, h.leg]
theorem Eqv.S (h : Eqv X Y) : X.S = Y.S := congrArg nrm (h.star hM 1 _)
theorem star_mapEquivariant (i : EquivariantHom a b) (X : Member a) (l t) : (X.mapH i).star l t = i.fil (X.star l t) := by
  simp only [star, hAll, leg_mapEquivariant, EquivariantHom.fil, ← mapFiltration_smul₃, hInf_hom]
theorem S_mapEquivariant (i : EquivariantHom a b) (X : Member a) : (X.mapH i).S = X.S :=
  (congrArg nrm (star_mapEquivariant hM i X 1 _)).trans (norm_mapFiltration₂ _ _ _)
theorem S_dual (X : Member a) : X.dual.S = X.S := by
  obtain ⟨γ, h⟩ := exists_leg_dual (K := K) (p := p)
  rw [S_eq, S_eq, funext (h X), harderNarasimhanNorm_mobius]
theorem S_res (X : Member a) (ι) : (X.res ι).S = X.S := by
  obtain ⟨g, h⟩ := exists_leg_res (a := a) ι
  rw [S_eq, S_eq, funext (h X)]
  exact harderNarasimhanNorm_mapF _ _ _
theorem S_le_of_carries {d : EDegen a b} {X' : Member b} (h : d.Carries X X') : X.S ≤ X'.S := by
  rw [S_eq, S_eq, funext h.leg]
  exact sR_le_degen hM d.toDegen _
theorem theta_eq (X : Member a) : X.theta = (p + 1) ^ 2 * nrm (X.f 0) ^ 2 / 2 + X.S ^ 2 := by
  have ho : Fil.Opp ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') := opp_smul X.opp_V _
  have h := sR_sq_box_level hM X.leg ho (fun s => (keeps_iff_par ho).2
    (((keeps_iff_par X.opp_V).1 (X.compatible_self.V_keeps_leg s).1).smul_left _))
    (Finset.sum_eq_zero fun s _ => X.inner_leg_half_V_eq_zero s)
  simp only [(X.leg_box_V _).1] at h
  rw [nrm_smul, mul_pow, nrm_V_sq, ← S_eq] at h
  refine h.trans ?_
  push_cast
  ring
theorem S_le (X : Member a) : X.S ≤ (p - 1) * nrm (X.leg OnePoint.infty) := by
  rw [S_eq, sR_eq_nrm_hC, ← cast_card (K := K)]
  exact X.isStar.nrm_hC_le (Nat.le_of_succ_le three_le_card)
theorem S_lip (X Y : Member a) : X.S ≤ Y.S + (p + 1) * dist (X.leg OnePoint.infty) (Y.leg OnePoint.infty) := by
  have h := sR_le_add hM X.leg Y.leg
  rw [Finset.sum_congr rfl fun s _ => dist_leg X Y s OnePoint.infty, Finset.sum_const, Finset.card_univ, card_nodes,
    nsmul_eq_mul, Nat.cast_succ] at h
  rwa [S_eq, S_eq]
theorem S_p_smul (X : Member a) : ((p : ℝ≥0) • X).S = p * X.S := by
  rw [S_eq, S_eq, funext (leg_smul _ X), sR_p_smul]
omit [IsAlgClosed K] hM in
theorem gap_sq (h : Compat X L) : gap X L ^ 2 =
    ((p + 1) ^ 2 * nrm (X.f 0) ^ 2 - 4 * (p + 1) * ipL X L + 4 * nrm (L.f 0) ^ 2) / 2 := by
  rw [gap, dist_sq_eq, nrm_smul, nrm_smul, coneInner_smul_smul, mul_pow, mul_pow, nrm_leg_sq, nrm_leg_sq, h.inner_leg_leg_eq_half]
  push_cast
  ring
theorem Unstable.S_foot (h : L.Unstable) : ((2 / ((p : ℝ≥0) + 1)) • L).S = 0 := by
  rw [S_eq, funext (leg_smul _ L)]
  exact sR_foot hM L.leg (fun _ _ h => L.leg_opp h) (fun s => L.nrm_leg s _) (S_eq L ▸ (unstable_iff L).1 h).ge
theorem S_le_gap (X : Member a) (h : L.Unstable) : X.S ≤ gap X L := by
  have h₁ := S_lip hM X ((2 / ((p : ℝ≥0) + 1)) • L)
  have h₂ := HCone.dist_smul ((p : ℝ≥0) + 1) (X.leg OnePoint.infty) ((2 / ((p : ℝ≥0) + 1)) • L.leg OnePoint.infty)
  rw [← mul_smul, mul_div_cancel₀ _ (by positivity), NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h₂
  rwa [h.S_foot hM, zero_add, leg_smul, ← h₂] at h₁
omit [IsAlgClosed K] hM in
private theorem Unstable.exists_through (h : X.Unstable) : ∃ w : StrongCurve₂ p M, Through (Finset.univ.map (rat p))
    (fun v => X.leg (Function.invFun (rat p) v)) (nrm (X.leg OnePoint.infty)) w :=
  X.isStar.exists_through three_le_card (by rw [cast_card, ← sR_eq_nrm_hC, ← S_eq]; exact ((unstable_iff X).1 h).ge)
theorem unstable_of_le (h : (p - 1) * nrm (X.leg OnePoint.infty) ≤ X.S) : X.Unstable := le_antisymm (S_le hM X) h
theorem unstable_of_sq_le (h : (p - 1) ^ 2 * nrm (X.leg OnePoint.infty) ^ 2 ≤ X.S ^ 2) : X.Unstable :=
  unstable_of_le hM (le_of_sq_le_sq (by rwa [mul_pow]) (nrm_nonneg _))
open Classical in
theorem Unstable.three (h : X.Unstable) (T : Finset (OnePoint (ZMod p))) (hT : T.card = 3) (s) :
    hInf p (T.map (rat p)) (fun v => X.leg (Function.invFun (rat p) v)) (rat p s) = X.leg s := by
  obtain ⟨w, hw⟩ := h.exists_through
  have sub : T.map (rat (K := K) p) ⊆ Finset.univ.map (rat p) := Finset.map_subset_map.2 T.subset_univ
  rw [← hC_fib, (hw.mono sub).hC_eq (X.isStar.mono sub) (by simp [hT]), Finset.card_map, hT,
    show ((3 - 2 : ℕ) : ℝ≥0) = 1 by norm_num, _root_.one_smul,
    hw.fib (Finset.mem_map_of_mem _ (Finset.mem_univ s)) (X.nrm_leg _ _), invFun_rat]
theorem Unstable.congr (h : X.Unstable) (e : Eqv X Y) : Y.Unstable := by
  rwa [unstable_iff, ← e.S hM, ← e.leg]
theorem unstable_p_smul : ((p : ℝ≥0) • X).Unstable ↔ X.Unstable := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [unstable_iff, unstable_iff, S_p_smul hM, leg_smul, nrm_smul, NNReal.coe_natCast, mul_left_comm,
    mul_right_inj' hp]
theorem Unstable.zpow_smul (h : X.Unstable) (n : ℤ) : (((p : ℝ≥0) ^ n) • X).Unstable := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have step : ∀ n : ℤ, (((p : ℝ≥0) ^ (n + 1)) • X).Unstable ↔ (((p : ℝ≥0) ^ n) • X).Unstable := fun n => by
    rw [zpow_add_one₀ hp, mul_comm, ← Member.smul_smul, unstable_p_smul hM]
  induction n using Int.induction_on with
  | zero => rwa [zpow_zero, Member.one_smul]
  | succ n ih => exact (step n).2 ih
  | pred n ih => exact (step _).1 (by rwa [sub_add_cancel])
theorem unstable_zero (X : Member a) : ((0 : ℝ≥0) • X).Unstable := unstable_of_le hM <| by
  rw [leg_smul, HCone.zero_smul, nrm_zero, mul_zero]
  exact nrm_nonneg _
theorem Unstable.of_tendsto {X : ℕ → Member a} (h : ∀ n, (X n).Unstable)
    (hf : Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0))) (hh : Tendsto (fun n => (X n).h 0) atTop (𝓝 (Y.h 0))) :
    Y.Unstable := by
  have lim : Tendsto (fun n => dist ((X n).leg OnePoint.infty) (Y.leg OnePoint.infty)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => dist_leg_le (X n) Y _) ?_
    simpa using ((tendsto_iff_dist_tendsto_zero.1 hf).add (tendsto_iff_dist_tendsto_zero.1 hh)).div_const 2
  have h₁ := ((tendsto_iff_dist_tendsto_zero.2 lim).dist (tendsto_const_nhds (x := (0 : M.F)))).const_mul ((p : ℝ) - 1)
  have h₂ := (lim.const_mul ((p : ℝ) + 1)).const_add Y.S
  rw [mul_zero, add_zero] at h₂
  exact unstable_of_le hM (le_of_tendsto_of_tendsto' h₁ h₂ fun n =>
    ((unstable_iff _).1 (h n)).ge.trans (S_lip hM (X n) Y))
theorem Unstable.carries {d : EDegen a b} {X' : Member b} (h : X.Unstable) (hd : d.Carries X X') :
    X'.Unstable := by
  have hN : N.mass = 1 := (degen_mass d.toDegen).trans hM
  refine unstable_of_le hN (le_trans ?_ (S_le_of_carries hM hd))
  rw [hd.leg, EDegen.fil, degen_nrm, (unstable_iff X).1 h]
theorem unstable_mapEquivariant_iff (i : EquivariantHom a b) : (X.mapH i).Unstable ↔ X.Unstable := by
  rw [unstable_iff, unstable_iff, S_mapEquivariant hM, leg_mapEquivariant, EquivariantHom.fil, norm_mapFiltration₂]
theorem Unstable.dual (h : X.Unstable) : X.dual.Unstable := by
  obtain ⟨γ, hγ⟩ := exists_leg_dual (K := K) (p := p)
  rwa [unstable_iff, S_dual hM, hγ, nrm_leg X _ OnePoint.infty]
theorem Unstable.res (h : X.Unstable) (ι) : (X.res ι).Unstable := by
  obtain ⟨g, hg⟩ := exists_leg_res (a := a) ι
  rwa [unstable_iff, S_res hM, hg, Act.fil, norm_mapFiltration₂]
omit [IsAlgClosed K] hM [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem IsSum.nrm_leg_sq (h : IsSum X Y Z) (h0 : Member.ipL X Y = 0) (s) :
    nrm (Z.leg s) ^ 2 = nrm (X.leg s) ^ 2 + nrm (Y.leg s) ^ 2 := by
  rw [h.leg, nrm_box_sq, h.1.inner_leg_leg_eq_zero h0, mul_zero, add_zero]
theorem Unstable.sum (h : IsSum X Y Z) (h0 : ipL X Y = 0) (hX : X.Unstable) (hY : Y.Unstable) :
    Z.Unstable := by
  obtain ⟨w, hw⟩ := hX.exists_through
  obtain ⟨w', hw'⟩ := hY.exists_through
  refine unstable_of_sq_le hM ?_
  rw [h.nrm_leg_sq h0, S_eq, funext h.leg, sR_eq_nrm_hC, ← cast_card (K := K)]
  exact hw.sq_le_box hw' X.isStar Y.isStar three_le_card fun _ _ _ _ => h.1.inner_leg_leg_eq_zero h0 _ _
theorem Unstable.part (h : IsSum X Y Z) (h0 : ipL X Y = 0) (hZ : Z.Unstable) : X.Unstable := by
  have h₁ : sR (fun s => X.leg s ⊞₂ Y.leg s) ^ 2 ≤ sR X.leg ^ 2 + _ :=
    nrm_hInf_sq_box_le hM Y.isStar (Nat.le_of_succ_le three_le_card) (fun _ _ _ _ => h.1.inner_leg_leg_eq_zero h0 _ _) _
  rw [← funext h.leg, ← S_eq, ← S_eq, (unstable_iff Z).1 hZ, mul_pow, h.nrm_leg_sq h0, cast_card] at h₁
  exact unstable_of_sq_le hM (by linarith)
theorem unstable_of_theta (h : (p ^ 2 + 1) * nrm (X.f 0) ^ 2 ≤ X.theta) : X.Unstable := by
  rw [theta_eq hM] at h
  refine unstable_of_sq_le hM ?_
  rw [nrm_leg_sq]
  linarith
theorem IsUnstablePart.carries {d : EDegen a b} {P : Member a} {X' P' : Member b} (h : IsUnstablePart X P) (hX : d.Carries X X')
    (hP : d.Carries P P') : IsUnstablePart X' P' := by
  have hN : N.mass = 1 := (degen_mass d.toDegen).trans hM
  obtain ⟨hc, hip⟩ := hX.compat hP h.compat
  have hu := h.unstable₂.carries hM hP
  have hg : gap X' P' = gap X P := (sq_eq_sq₀ dist_nonneg dist_nonneg).1 <| by
    change gap X' P' ^ 2 = gap X P ^ 2
    rw [gap_sq hc, gap_sq h.compat, hip, hX.1, hP.1, EDegen.fil, EDegen.fil, degen_nrm, degen_nrm]
  exact ⟨hc, hu, le_antisymm (S_le_gap hN X' hu) (by rw [hg, ← h.eq]; exact S_le_of_carries hM hX)⟩
end Member

end AbcFoundations.JetTheory
