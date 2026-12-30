import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded.PlaneFrame
open AbcFoundations AbcFoundations.Heights HCone
open AbcNumberFields.E.Scale (Sep)

section Cone
variable {X : Type*} [MetricSpace X] [HCone X] [Hadamard X]

theorem dist_box_le_zero {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (hhz : (c + 2) * nrm z ^ 2 - κ ≤ ip h z) (hhV : dist h V ≤ c * nrm z)
    (hzV : ip z V = 2 * nrm z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := coneInner_box_superadditive h (c • z) V
  rw [coneInner_smul_right] at hy
  have hn := nrm_box_sq (c • z) V
  rw [nrm_smul, coneInner_smul_left] at hn
  have hsq : dist h V ^ 2 ≤ (c * nrm z) ^ 2 := pow_le_pow_left₀ dist_nonneg hhV 2
  rw [dist_sq_eq] at hsq
  have hd := dist_sq_eq h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem dist_two_smul {z V : X} {κ : ℝ}
    (hVV : ip V V + 4 * nrm z ^ 2 - 4 * ip z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := dist_sq_eq V ((2 : ℝ≥0) • z)
  rw [nrm_smul, coneInner_smul_right, ← coneInner_self, coneInner_comm V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← hVV]
  ring_nf

theorem dist_box_smul_le (z V : X) (c : ℝ≥0) :
    dist (c • z ⊞₂ V) ((c + 2) • z) ≤ dist V ((2 : ℝ≥0) • z) := by
  rw [← smul_box_smul c 2 z]
  simpa using dist_box (c • z) V (c • z) ((2 : ℝ≥0) • z)

theorem dist_fibre_le_of_cone {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (hhz : (c + 2) * nrm z ^ 2 - κ ≤ ip h z) (hhV : dist h V ≤ c * nrm z)
    (hzV : ip z V = 2 * nrm z ^ 2 - κ) (hVV : ip V V + 4 * nrm z ^ 2 - 4 * ip z V = 2 * κ) :
    dist h ((c + 2) • z) ≤ √(2 * κ) :=
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) :=
        dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (dist_box_le_zero hhz hhV hzV) (dist_box_smul_le z V c)
    _ = √(2 * κ) := by rw [zero_add, dist_two_smul hVV]

omit [Hadamard X] in
theorem dist_smul_self {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * nrm x := by
  have h := HCone.dist_ray c 1 x
  rw [one_smul] at h
  rw [h, HCone.nrm, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end Cone

section Strong
variable {p : ℕ} [Fact p.Prime] (W : JetTheory.ResData p)

theorem hS_two_labels {k : ℕ} {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (a b : W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    hS p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = a ⊞₂ b := by
  classical
  have h01 : N 0 ≠ N 1 := hN.ne (by simp)
  unfold hS
  refine (JetTheory.hInf_subset p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro v hv hv'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hv'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (JetTheory.hInf_pair p _ s h01).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

theorem hS_dist_le {k : ℕ} {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (z z' : Fin k → W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (hS p N z s) (hS p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold hS
  refine (JetTheory.hInf_lip p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem dist_hS_pair_le (k : ℕ) (N : Fin (k + 2) → ℤ) (u : Fin (k + 2) → W.M.F) (s : Witt p)
    (hN : Function.Injective (fun v => (N v : ZMod p))) :
    dist (hS p (fun v => ptK (N v : ZMod p)) u (residuePoint s)) (u 0 ⊞₂ u 1) ≤
      ∑ v : Fin k, nrm (u v.succ.succ) := by
  have hK : Function.Injective (fun v => ptK (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have hpair := hS_two_labels W hK (u 0) (u 1) (residuePoint s)
  calc dist (hS p (fun v => ptK (N v : ZMod p)) u (residuePoint s)) (u 0 ⊞₂ u 1)
      = dist (hS p (fun v => ptK (N v : ZMod p)) u (residuePoint s))
          (hS p (fun v => ptK (N v : ZMod p)) u' (residuePoint s)) := by rw [hpair]
    _ ≤ ∑ v, dist (u v) (u' v) := hS_dist_le W hK u u' _
    _ = ∑ v : Fin k, HCone.nrm (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', HCone.nrm]

end Strong

section Rows
variable {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ]

theorem shearO_apply_top {top : B → σ} (ht : Function.Injective top) (bot : B → σ)
    (c : B → R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    shearO top bot c w (top β) l = w (top β) l + c β * w (bot β) l := by
  simp only [shearO]
  rw [Finset.sum_eq_single β (fun β' _ h => by simp [ht.ne h]) (by simp)]
  simp

theorem shearO_apply_of_forall_ne {top : B → σ} (bot : B → σ) (c : B → R) (w : σ → 𝒜 → R)
    {α : σ} (h : ∀ β, top β ≠ α) (l : 𝒜) : shearO top bot c w α l = w α l := by
  simp [shearO, h]

omit [CommRing R] [Fintype B] [DecidableEq σ] in
theorem rows_ext {top bot : B → σ} {f g : σ → 𝒜 → R} (htop : ∀ β, f (top β) = g (top β))
    (hbot : ∀ β, f (bot β) = g (bot β))
    (hother : ∀ α, (∀ β, top β ≠ α) → (∀ β, bot β ≠ α) → f α = g α) : f = g := by
  funext α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    exact htop β
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    exact hbot β
  simp only [not_exists] at h h'
  exact hother α h h'

omit [Fintype B] [DecidableEq σ] in
def botFactor (bot : B → σ) (d : R) : σ → R := Function.extend bot (fun _ => d) 1

omit [Fintype B] [DecidableEq σ] in
theorem botFactor_bot {bot : B → σ} (hb : Function.Injective bot) (d : R) (β : B) :
    botFactor bot d (bot β) = d :=
  hb.extend_apply _ _ β

omit [Fintype B] [DecidableEq σ] in
theorem botFactor_of_forall_ne {bot : B → σ} (d : R) {α : σ} (h : ∀ β, bot β ≠ α) :
    botFactor bot d α = 1 :=
  Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e

def pairFrame (top bot : B → σ) (x y : R) (w : σ → 𝒜 → R) : σ → 𝒜 → R :=
  shearO bot top (fun _ => 1) (scaleRows (botFactor bot (y - x)) (shearO top bot (fun _ => x) w))

theorem pairFrame_of_forall_ne {top bot : B → σ} (x y : R) (w : σ → 𝒜 → R) {α : σ}
    (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) (l : 𝒜) : pairFrame top bot x y w α l = w α l := by
  rw [pairFrame, shearO_apply_of_forall_ne _ _ _ h', scaleRows, botFactor_of_forall_ne _ h',
    one_mul, shearO_apply_of_forall_ne _ _ _ h]

variable {top bot : B → σ} (ht : Function.Injective top) (hb : Function.Injective bot)
  (disj : ∀ β β', top β ≠ bot β')
include ht disj

theorem pairFrame_top (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    pairFrame top bot x y w (top β) l = w (top β) l + x * w (bot β) l := by
  rw [pairFrame, shearO_apply_of_forall_ne _ _ _ (fun β' => (disj β β').symm), scaleRows,
    botFactor_of_forall_ne _ (fun β' => (disj β β').symm), one_mul, shearO_apply_top ht]

include hb in
theorem pairFrame_bot (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    pairFrame top bot x y w (bot β) l = w (top β) l + y * w (bot β) l := by
  rw [pairFrame, shearO_apply_top hb, scaleRows, scaleRows, botFactor_bot hb,
    botFactor_of_forall_ne _ (fun β' => (disj β β').symm), shearO_apply_top ht,
    shearO_apply_of_forall_ne _ _ _ (fun β' => disj β' β)]
  ring

end Rows

section Swap
variable {σ B : Type} {top bot : B → σ}

def planeSwap (top bot : B → σ) : σ → σ := Function.extend top bot (Function.extend bot top id)

theorem planeSwap_top (ht : Function.Injective top) (β : B) :
    planeSwap top bot (top β) = bot β :=
  ht.extend_apply _ _ β

theorem planeSwap_bot (hb : Function.Injective bot) (disj : ∀ β β', top β ≠ bot β')
    (β : B) : planeSwap top bot (bot β) = top β := by
  rw [planeSwap, Function.extend_apply' _ _ _ fun ⟨β', e⟩ => disj β' β e, hb.extend_apply]

theorem planeSwap_of_forall_ne {α : σ} (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) :
    planeSwap top bot α = α := by
  rw [planeSwap, Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e,
    Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h' β e, id]

theorem planeSwap_involutive (ht : Function.Injective top) (hb : Function.Injective bot)
    (disj : ∀ β β', top β ≠ bot β') : Function.Involutive (planeSwap top bot) := by
  intro α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    rw [planeSwap_top ht, planeSwap_bot hb disj]
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    rw [planeSwap_bot hb disj, planeSwap_top ht]
  simp only [not_exists] at h h'
  rw [planeSwap_of_forall_ne h h', planeSwap_of_forall_ne h h']

theorem pairFrame_swap {R 𝒜 : Type} [CommRing R] [Fintype B] [DecidableEq σ]
    (ht : Function.Injective top) (hb : Function.Injective bot) (disj : ∀ β β', top β ≠ bot β')
    (x y : R) (w : σ → 𝒜 → R) :
    pairFrame top bot x y w ∘ planeSwap top bot = pairFrame top bot y x w := by
  refine rows_ext (top := top) (bot := bot) (fun β => ?_) (fun β => ?_) (fun α h h' => ?_)
  · funext l
    simp only [Function.comp_apply, planeSwap_top ht, pairFrame_bot ht hb disj,
      pairFrame_top ht disj]
  · funext l
    simp only [Function.comp_apply, planeSwap_bot hb disj, pairFrame_bot ht hb disj,
      pairFrame_top ht disj]
  · funext l
    simp only [Function.comp_apply, planeSwap_of_forall_ne h h', pairFrame_of_forall_ne _ _ _ h h']

end Swap

section Frames
variable {A : Host} {𝒜 σ : Type} (P : A.FieldPair)

theorem frameAt_scaleRows {w : σ → 𝒜 → A.O} {u : σ → A.O} (hw : FrameAt P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) : FrameAt P (scaleRows u w) := by
  have hu0 : ∀ α, IsUnit ((P.2 (u α)).coeff 0) := fun α => by
    simpa using (hu α).map (WittVector.constantCoeff (p := P.1) (R := JetTheory.Kb P.1))
  unfold FrameAt IsFrame at hw ⊢
  convert hw.units_smul (fun α => (hu0 α).unit) using 1
  funext α l
  simp [scaleRows, WittVector.mul_coeff_zero, Units.smul_def]

theorem isUnit_botFactor {B : Type} {bot : B → σ} (hb : Function.Injective bot) {d : A.O}
    (hd : IsUnit (P.2 d)) (α : σ) : IsUnit (P.2 (botFactor bot d α)) := by
  by_cases h : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h
    rwa [botFactor_bot hb]
  · rw [botFactor_of_forall_ne _ (fun β e => h ⟨β, e⟩), map_one]
    exact isUnit_one

theorem shearRows_botFactor {B : Type} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hb : Function.Injective bot) (disj : ∀ β β', top β ≠ bot β') (w : σ → 𝒜 → A.O) (Q c : A.O)
    (t : Witt P.1) (h : P.2 Q * t = P.2 c) :
    shearRows top bot t (Matrix.of fun α l => P.2 (scaleRows (botFactor bot Q) w α l)) =
      Matrix.of fun α l =>
        P.2 (scaleRows (botFactor bot Q) (shearO top bot (fun _ => c) w) α l) := by
  funext α l
  simp only [shearRows, shearO, scaleRows, Matrix.of_apply, map_mul, map_add, map_sum, mul_add,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases e : top β = α
  · subst e
    simp only [↓reduceIte, botFactor_bot hb, botFactor_of_forall_ne _ (fun β' => (disj β β').symm),
      map_one, one_mul, map_mul, ← h]
    ring
  · simp [e]

variable {n : ℕ} (S : Window A n) [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]

theorem pt_scaleRows {P : A.FieldPair} (hP : P ∈ S.W) {E : Hat A n P 𝒜}
    (unif : Unif fun ω α => E α ω) {w : σ → 𝒜 → A.O} {u : σ → A.O} (hw : FrameAt P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) (a : σ × Fin n → ℝ≥0) :
    S.pt (scaleRows u w) a P E = S.pt w a P E := by
  have e := (S.cont P hP).jets.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α)) unif
    hw hu
  simp only [Window.pt, scaleRows, map_mul]
  exact e

end Frames
theorem isUnit_intCast_sub {p : ℕ} [Fact p.Prime] {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : Witt p) - (b : Witt p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (JetTheory.Kb p) (a : ZMod p) =
      algebraMap (ZMod p) (JetTheory.Kb p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (JetTheory.Kb p)).injective e'

end AbcNumberFields.DegreeFree.Layer.Bounded.PlaneFrame
