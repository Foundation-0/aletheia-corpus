import AbcConjecture.NumberFields.AllDegrees.SingleScale.SharpFibreWeights
import AbcConjecture.NumberFields.AllDegrees.SingleScale.SharpFibreInequalities
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts
import AbcConjecture.Foundations.Heights.FiberClasses.Reduction

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone Hadamard
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app)

namespace LiftSharp
variable {A : Host} {n : ℕ} {S : Window A n} {P : A.FieldPair} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {w : 𝒜 → A.O} {j : Fin n}
  {K : ℕ} {N : Fin (K + 2) → ℤ} {s : A.O} {E : Hat A n P (𝒜 ⊕ 𝒜)} {u y : Fin (K + 2) → (A.res P).M.F} {x : (A.res P).M.F}
  {e : ℝ} (hP : P ∈ S.W) (unif : Unif fun ω α => E α ω) (frame : FrameAt P (plane w 0))
  (inj : Function.Injective fun v => (N v : ZMod P.1)) (unit : ∀ v, IsUnit (P.2 s - (N v : Witt P.1)))
  (hd : ∀ v, dist (y v) (S.pt (plane w (N v)) (planeWeight j) P E) ≤ e) (hu : ∀ v, dist (u v) (share v • y v) ≤ 2)
  (hx : dist x (hS P.1 (fun v => ptK (N v : ZMod P.1)) u (residuePoint (P.2 s))) ≤ 1)
include hP unif frame inj unit hd hu hx

theorem dist_fibre_le : dist x ((∑ v : Fin (K + 2), share v) • S.pt (plane w s) (planeWeight j) P E) ≤
    (2 + K / 2) * e + (1 + 2 * (K + 2) + √(2 * S.κ)) := by
  have exact := (S.cont P hP).fibre E _ j K N share (P.2 s) unif frame inj unit (if_pos (by simp)) (if_pos (by simp))
    fun v => by unfold share; split_ifs <;> norm_num
  simp only [← map_intCast P.2, ← map_plane] at exact
  have lip := (hS_lip (A.res P).mass P.1 (N := fun v => ptK (N v : ZMod P.1)) (FiberClasses.primeFieldPoint_injective.comp inj) u
    (fun v => share v • S.pt (plane w (N v)) (planeWeight j) P E) (residuePoint (P.2 s))).1
  have sum : ∑ v, dist (u v) (share v • S.pt (plane w (N v)) (planeWeight j) P E) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (share v : ℝ) * e + 2) fun v _ => ?_).trans_eq ?_
    · have tri := dist_triangle (u v) (share v • y v) (share v • S.pt (plane w (N v)) (planeWeight j) P E)
      rw [HCone.dist_smul] at tri
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (share v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_share]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (lip.trans sum)) exact).trans_eq (by ring))

theorem le_nrm_mul (half : HalfLabels) {r ρ : ℝ} (r0 : 0 < r) (he : 2 * e ≤ r) (hy : ∀ v, nrm (y v) = ρ)
    (hr : ∀ t, nrm (S.pt (plane w t) (planeWeight j) P E) = r ∧ (S.pt (plane w t) (planeWeight j) P E).mean = 0) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - S.κ ≤ nrm x.ctr * r := by
  have hm : AbcFoundations.mass ((A.res P).M.Sub Unit) = 1 := (A.res P).mass
  have curve := (S.cont P hP).curve E _ (planeWeight j) (fun _ : Unit => false) (fun _ => true) (K + 2) N u (P.2 s) unif frame
    (by rintro (_ | _) (_ | _) h <;> simp_all) (fun _ => interlace j) inj unit
  simp only [← map_intCast P.2, ← map_plane, mass_sub, Finset.univ_unique, Finset.sum_singleton] at curve
  have curve' : ∑ v, r * (r - dist (u v) (S.pt (plane w (N v)) (planeWeight j) P E)) - S.κ ≤
      ip (hS P.1 (fun v => ptK (N v : ZMod P.1)) u (residuePoint (P.2 s))) (S.pt (plane w s) (planeWeight j) P E) :=
    (hr 0).1 ▸ curve
  have labels := sum_labels_ge half r0 he (fun v => (hr (N v)).1) hy hd hu
  have near := product_sub_product_le (S.pt (plane w s) (planeWeight j) P E)
    (hS P.1 (fun v => ptK (N v : ZMod P.1)) u (residuePoint (P.2 s))) x
  have cs := (abs_le.1 (abs_coneInner_le x.ctr (S.pt (plane w s) (planeWeight j) P E).ctr)).2
  have c₂ := mul_le_mul_of_nonneg_left ((Fil.norm_centered_le hm _).trans_eq (hr s).1) (nrm_nonneg x.ctr)
  rw [Fil.inner_centered_centered hm, (hr s).2, mul_zero, sub_zero, coneInner_comm] at cs
  rw [(hr s).1, dist_comm, coneInner_comm] at near
  linarith [mul_le_mul_of_nonneg_left hx r0.le]
end LiftSharp
open LiftSharp

theorem liftSharpOf : LiftSharpOf := by
  intro most house point move boxes fibreRed half finish A n L hN 𝒜 _ _ z z' w j u D c ok gap u0 hu lift Z conf
  have zero : (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0) : Bool → 𝒜 ⊕ 𝒜 → A.O) = plane w 0 := by
    funext b l
    cases b <;> cases l <;> simp [plane]
  rw [zero] at lift
  obtain ⟨y, ⟨fin, lab, hD⟩, rep⟩ := lift Z conf
  obtain ⟨K, un⟩ : ∃ K, Units L K := ⟨_, units hN⟩
  have M := most L.S
  have card : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast ok.card
  have cU : (c : ℝ) ≤ L.U := by exact_mod_cast ok.cnt
  have π0 := hN.prob.1
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have fam : L.S.Fam Z L.π := fun P hP => ((boxes Z _ L.x conf).1 L.S ok.big P hP).imp fun E h => ⟨h.1, h.2.trans
    ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.prob.1)⟩
  obtain ⟨N, hNv⟩ : ∃ N : Fin (K + 2) → ℤ, ∀ v : Fin (K + 2), N v = -(((v : ℕ) : ℤ) + 1) := ⟨_, fun _ => rfl⟩
  have neg : ∀ v, N v < 0 := fun v => by rw [hNv]; omega
  have le : ∀ v, |N v| ≤ (K + 2 : ℕ) := fun v => by
    have := v.2
    rw [abs_of_neg (neg v), hNv]
    omega
  have moves : ∀ v, ∃ g : GG, Off (mvF g Z) (app (fun x => x + shift (N v) x) Z) L.π := fun v => by
    refine ((boxes Z _ L.x conf).2 (Set.range Sum.inl) (shift (N v)) ?_ ?_ ?_).imp fun g h => le_trans h
      ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.prob.2)
    · rintro (α | α) x x' h
      · exact congrArg (N v * ·) (h (.inr α) (by simp))
      · rfl
    · rintro x (α | α) h
      · simp at h
      · rfl
    · rintro x hx (α | α)
      · have h₁ : |(N v : ℝ)| ≤ Real.exp L.x := le_trans (by exact_mod_cast le v) un.range.2.2.1
        simp only [shift, Sum.elim_inl, Int.cast_mul, abs_mul]
        refine (mul_le_mul h₁ (hx (.inr α)) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp, Sum.elim_inr]
        linarith [gap α]
      · simpa [shift] using (Real.exp_pos _).le
  choose g off using moves
  have pieces : ∀ v : Fin (K + 2), ∃ y', A.Obj L.ρ (share v * A.D y) y' ∧ dist y' (share v • y) ≤ 2 := fun v => by
    unfold share
    split_ifs
    · exact ⟨y, ⟨fin, lab, by simp⟩, by simp⟩
    · obtain ⟨y', f, l, d, near⟩ := A.exists_round_smul fin lab.within 2⁻¹
      refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := L.ρ) ?_))), d⟩, near⟩
      · have : (4 : ℝ) ≤ L.ρ := by exact_mod_cast un.range.2.2.2
        rw [Nat.cast_sub (by have := un.range.2.2.2; omega)]
        push_cast
        linarith
      · have := un.range.2.2.2
        omega
  choose p obj near using pieces
  obtain ⟨C⟩ := L.S.laws.curve.exist (K + 2) L.ρ (K + 2) N (fun v => g v • p v)
    (fun v v' h => Fin.ext (by rw [hNv, hNv] at h; omega)) le (by omega)
    fun v => ⟨(obj v).1.mv _, TameOperations.intLab_mv (obj v).2.1 _⟩
  have sumD : ∑ v, A.D (g v • p v) ≤ (2 + K / 2) * (D + c * L.h) := by
    refine (Finset.sum_le_sum fun v _ => (A.D_mv (g v) (obj v).1).trans_le (obj v).2.2).trans ?_
    rw [← Finset.sum_mul, sum_share]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  have ne : ∀ v, (u : A.O) ≠ N v := fun v h => by
    have : (u : ℤ) = N v := by exact_mod_cast h
    have := neg v
    omega
  have u1 : (0 : ℝ) < u := by exact_mod_cast u0
  have lhu : UniformInequality.lh (u : A.O) ≤ L.J := by
    have := (house (0 : A.O) 0).2.2.2.2.2.2.1 u L.J ((Real.log_natCast_nonneg u).trans hu)
      (by simpa using (Real.log_le_iff_le_exp u1).1 hu)
    rwa [Int.cast_natCast] at this
  have ch := mul_le_mul_of_nonneg_right cU un.height.1
  have red := fibreRed L.S C u _ (2 * L.J) ne un.range.2.1 (le_trans (add_le_add (sumD.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ L.top by linarith [ok.ht, un.height.2.1]) (by positivity))) le_rfl) un.height.2.2.2) (by linarith [un.lost.2.1])
  have good := M.mono (M.and rep red) (m' := ((c + 1 : ℕ) : ℝ) * L.μ₁) (by rw [Nat.cast_succ c]; linarith [un.lost.1]) fun _ _ h => h
  have labels : ∀ P ∈ L.S.W, L.S.RepAt P Z (plane w 0) (planeWeight j) y (c * L.ε) (100 * L.π) → ∀ E,
      HatAt ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (∀ v, dist (A.reduceFiltration₂ P (g v • y)) (L.S.pt (plane w (N v)) (planeWeight j) P E) ≤ c * L.ε) ∧
      ∀ v, dist (A.reduceFiltration₂ P (g v • p v)) (share v • A.reduceFiltration₂ P (g v • y)) ≤ 2 := fun P hP h E hE =>
    ⟨fun v => ((move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g v) _ conf.1 (off v) (pulls_shift w (N v))).2 E
      ⟨hE.1, hE.2.trans (by linarith)⟩, fun v => by
      rw [← Host.reduceFiltration_smul, show (share v • g v • y : A.M.F) = g v • share v • y from (A.toLeveledPartitionPartyModel.mv_smul _ _ _).symm]
      refine ((Host.lipschitzWith_reduceFiltration P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, _root_.dist_smul]
      exact near v⟩
  have frames : ∀ P ∈ L.S.W, FrameAt P (plane w 0) → ∀ t, FrameAt P (plane w t) := fun P hP f t => by
    obtain ⟨E, hE⟩ := fam P hP
    have := ((point L.S P _ E hP f hE.1).shear (fun _ : Unit => false) (fun _ => true) (fun _ => t)
      ⟨fun _ _ _ => rfl, by simp⟩).1
    rwa [show shearO (fun _ : Unit => false) (fun _ => true) (fun _ => t) (plane w 0) = plane w t by
      funext b l; cases b <;> cases l <;> simp [plane, shearO]] at this
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, k = ∑ v : Fin (K + 2), share v := ⟨_, rfl⟩
  have ek : (k : ℝ) = 2 + K / 2 := by rw [hk, NNReal.coe_sum, sum_share]
  have track : ∀ P ∈ L.S.W, L.S.RepAt P Z (plane w 0) (planeWeight j) y (c * L.ε) (100 * L.π) ∧
      Function.Injective (fun v => (N v : ZMod P.1)) ∧ (∀ v, IsUnit (P.2 u - (N v : Witt P.1))) ∧ dist (A.reduceFiltration₂ P (C.fib u))
        (hS P.1 (fun v => ptK (N v : ZMod P.1)) (fun v => A.reduceFiltration₂ P (g v • p v)) (residuePoint (P.2 u))) ≤ 1 → ∀ E, HatAt ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      dist (A.reduceFiltration₂ P (C.fib u)) (k • L.S.pt (plane w u) (planeWeight j) P E) ≤ k * (c * L.ε + L.ε / 2) :=
    fun P hP h E hE => by
      have := dist_fibre_le (x := A.reduceFiltration₂ P (C.fib u)) (s := (u : A.O)) hP hE.1 h.1.1 h.2.1 h.2.2.1
        (labels P hP h.1 E hE).1 (labels P hP h.1 E hE).2 h.2.2.2
      rw [ek, hk]
      linarith [un.track.2.2]
  have height : A.D (C.fib u) ≤ k * (D + L.κ₁ * Real.log u + (c + 1 : ℕ) * L.h) := by
    obtain ⟨P, hP, h, inj, unit, hx⟩ := M.exist good
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by push_cast; linarith) un.lost.2.2.2) un.lost.2.2.1)
    obtain ⟨E, hE₀⟩ := fam P hP
    have hE : HatAt ((P.1 : ℕ) ^ n) Z E (90 * L.π) := ⟨hE₀.1, hE₀.2.trans (by linarith)⟩
    have hx := hx.trans un.track.2.1
    have hm : AbcFoundations.mass (A.M.Sub Unit) = 1 := A.mass
    have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) un.track.1.le
    have bounds := gramDist_planeWeight_sq_bounds j L.S
    obtain ⟨lam0, lo, small, G₁, G₂⟩ := un.gain (gd L.S (planeWeight j) 0) _ (Real.sqrt_nonneg _) e0 (mul_le_mul_of_nonneg_right cU un.track.1.le)
      bounds.1 (bounds.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ok.sum 2)
        (mul_nonneg (Nat.cast_nonneg _) L.S.κ_nonneg)))
    have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (planeWeight j) (planeWeight j)).2
    have moved : ∀ (a : GG) (x : A.M.F), nrm (a • x) = nrm x := fun a x =>
      (pow_left_inj₀ (nrm_nonneg _) (nrm_nonneg _) two_ne_zero).1 (by rw [← coneInner_self, ← coneInner_self]; exact A.toLeveledPartitionPartyModel.inner_move_move₃ a x x)
    have r0 := (half_pos lam0).trans_le lo
    have low := le_nrm_mul hP hE.1 h.1 inj unit (labels P hP h E hE).1 (labels P hP h E hE).2 hx half r0 small
      (fun v => (Host.norm_reduceFiltration P _).trans (moved _ y)) fun t => ⟨(hr t).1, (hr t).2.1⟩
    have same : nrm (A.reduceFiltration₂ P (C.fib u)).ctr = nrm (C.fib u).ctr := by
      rw [Fil.ctr, Host.reduceFiltration_mean, ← Host.reduceFiltration_addConst, Host.norm_reduceFiltration, Fil.ctr]
    have up : nrm (C.fib u).ctr ≤ k * (gd L.S (planeWeight j) 0 + (c * L.ε + L.ε / 2)) := by
      have tri : nrm (A.reduceFiltration₂ P (C.fib u)) ≤ _ + HCone.nrm (k • L.S.pt (plane w u) (planeWeight j) P E) :=
        dist_triangle (A.reduceFiltration₂ P (C.fib u)) (k • L.S.pt (plane w u) (planeWeight j) P E) 0
      rw [Host.norm_reduceFiltration, nrm_smul, (hr u).1] at tri
      linarith [Fil.norm_centered_le hm (C.fib u), track P hP ⟨h, inj, unit, hx⟩ E hE]
    have sumN : ∑ v, nrm (g v • p v).ctr ≤ (2 + K / 2) * nrm y + 2 * (K + 2) := by
      refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (share v : ℝ) * nrm y + 2) fun v _ => ?_).trans_eq ?_
      · have tri : nrm (p v) ≤ _ + HCone.nrm (share v • y) := dist_triangle (p v) (share v • y) 0
        rw [nrm_smul] at tri
        linarith [Fil.norm_centered_le hm (g v • p v), moved (g v) (p v), near v]
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_share]
        simp
        ring
    rw [same] at low
    have k0 := L.S.κ_nonneg
    have gain := mul_sub_le (S := ∑ v, nrm (g v • p v).ctr) (nrm_nonneg _) k.coe_nonneg (by linarith [un.track.1]) lam0 lo up
      (by linarith [mul_le_mul_of_nonneg_right sumN r0.le]) (by positivity) G₁ G₂
    have law := L.S.laws.curve.gain C u u0 neg
    have := mul_le_mul_of_nonneg_left gain (Real.log_natCast_nonneg u)
    have one := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 + K / 2 by linarith) un.height.1
    rw [ek] at this ⊢
    push_cast at law ⊢
    have err := un.height.2.2.1
    push_cast at err
    linarith
  obtain ⟨y', obj', rep'⟩ := finish L hN Z Z id (plane w u) (plane w u) (planeWeight j) (C.fib u) 1 k _ (c * L.ε + L.ε / 2) _
    (by rw [← NNReal.coe_pos, ek]; positivity) (L.S.laws.curve.height C u ne).1 height
    (M.mono good le_rfl fun P hP h => ⟨frames P hP h.1.1 u, fun E hE => by
      rw [Window.pt, (L.S.cont P hP).jets.smul E _ k _ hE.1 (frames P hP h.1.1 u)]
      exact track P hP ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans un.track.2.1⟩ E hE⟩) fam conf.1
    (le_trans (show pr (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [JetTheory.pr]) π0.le)
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y', obj', ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring] at rep'

end AbcNumberFields.DegreeFree.Layer
