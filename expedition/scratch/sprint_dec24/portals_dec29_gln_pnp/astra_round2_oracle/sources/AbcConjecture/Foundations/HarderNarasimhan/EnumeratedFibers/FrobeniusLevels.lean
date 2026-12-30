module

public import AbcConjecture.Foundations.HarderNarasimhan.EnumeratedFibers.Nodes

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.EnumeratedFibers
open HCone Hadamard HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k : ℕ}

section Labels
variable (Λ : Lev K)

theorem Q_ne (f : ℕ) : Λ.Q f ≠ 0 := (Λ.Q_pos f).ne'
theorem Q_add (f e : ℕ) : Λ.Q (f + e) = Λ.Q e * Λ.Q f := by simp [Lev.Q, pow_add, mul_comm]
theorem Q_smul_inv (f : ℕ) (x : FiberFiltration M) : Λ.Q f • (Λ.Q f)⁻¹ • x = x := by
  rw [← mul_smul, mul_inv_cancel₀ (Q_ne Λ f), one_smul]
theorem Q_inv_smul (f : ℕ) (x : FiberFiltration M) : (Λ.Q f)⁻¹ • Λ.Q f • x = x := by
  rw [← mul_smul, inv_mul_cancel₀ (Q_ne Λ f), one_smul]

theorem root_add (f e : ℕ) (s : OnePoint K) : Λ.root (f + e) s = Λ.root f (Λ.root e s) := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_add_apply _ f e a)

theorem up_root_add (f e : ℕ) (s : OnePoint K) : Λ.up e (Λ.root (f + e) s) = Λ.root f s := by
  rw [add_comm, root_add, Λ.up_root]

def frobeniusRootEmbedding (f : ℕ) : OnePoint K ↪ OnePoint K := ⟨Λ.root f, Function.LeftInverse.injective (Λ.up_root f)⟩

def lab (f : ℕ) (x : FiberFiltration M) : FiberFiltration M := (Λ.Q f)⁻¹ • intPart (f * Λ.q ^ f) (Λ.Q f • x)

def Grid (f : ℕ) (w : Fin k → FiberFiltration M) (R : ℕ) : Prop := ∀ v, IsIntegerLabel (Λ.Q f • w v) R

theorem grid_label (f : ℕ) (y : Fin k → FiberFiltration M) : Grid Λ f (fun v => lab Λ f (y v)) (f * Λ.q ^ f) := fun v => by
  simp only [lab, Q_smul_inv]
  exact intLab_intPart _ _

variable {Λ} in
theorem Grid.lift {f R : ℕ} {w : Fin k → FiberFiltration M} (h : Grid Λ f w R) (e : ℕ) : Grid Λ (f + e) w (Λ.q ^ e * R) :=
  fun v => by
    rw [Q_add, mul_smul]
    exact (h v).smul _

theorem dist_label_le (f : ℕ) (x : FiberFiltration M) : dist x (lab Λ f x) ≤ √M.mass / Λ.Q f + dist x (x.clip f) := by
  have clip : (Λ.Q f • x).clip (f * Λ.q ^ f : ℕ) = Λ.Q f • x.clip f := by
    rw [← Fil.smul_clip (Q_ne Λ f), Nat.cast_mul, mul_comm]
    rfl
  have round : dist (x.clip f) (lab Λ f x) ≤ √M.mass / Λ.Q f := by
    rw [← Q_inv_smul Λ f (x.clip f), lab, HCone.dist_smul, intPart, clip, NNReal.coe_inv, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((Fil.dist_round one_pos _).trans_eq (one_mul _)) (by positivity)
  linarith [dist_triangle x (x.clip f) (lab Λ f x)]

variable [Infinite K]

def nf (f : ℕ) (nd : Fin k ↪ OnePoint K) (w : Fin k → FiberFiltration M) (R : ℕ) (s : OnePoint K) : FiberFiltration M :=
  (Λ.Q f)⁻¹ • eFin (nd.trans (frobeniusRootEmbedding Λ f)) (fun v => Λ.Q f • w v) R (Λ.root f s)

def eLev (nd : Fin k ↪ OnePoint K) (y : Fin k → FiberFiltration M) (s : OnePoint K) (f : ℕ) : FiberFiltration M :=
  nf Λ f nd y (f * Λ.q ^ f) s

theorem eLev_eq_nf_label (nd : Fin k ↪ OnePoint K) (y : Fin k → FiberFiltration M) (s : OnePoint K) (f : ℕ) :
    eLev Λ nd y s f = nf Λ f nd (fun v => lab Λ f (y v)) (f * Λ.q ^ f) s := by
  rw [eLev, nf, nf, eFin, fib_eq_eFin _ _ _ _ _ (dat_lin _ _ _) fun v => ?_]
  rw [lab, Q_smul_inv, (intLab_intPart _ _).intPart]
  rfl

variable {Λ} in
theorem dist_nf_level {f R R' : ℕ} {w w' : Fin k → FiberFiltration M} (h : Grid Λ f w R) (h' : Grid Λ f w' R')
    (nd : Fin k ↪ OnePoint K) (s : OnePoint K) :
    dist (nf Λ f nd w R s) (nf Λ f nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [nf, nf, HCone.dist_smul]
  refine (mul_le_mul_of_nonneg_left (dist_eFin ..) (by positivity)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [(h v).intPart, (h' v).intPart, ← HCone.dist_smul, Q_inv_smul, Q_inv_smul]
end Labels

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => Lev.frob K p

omit [Infinite K] in
theorem Q_frob (f : ℕ) : (Λ).Q f = (p : ℝ≥0) ^ f := Nat.cast_pow p f

omit [Infinite K] in
theorem tendsto_Q : Tendsto (fun f => ((Λ).Q f : ℝ)) atTop atTop := by
  simpa only [Q_frob, NNReal.coe_pow, NNReal.coe_natCast] using
    tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

omit [Infinite K] in
theorem tendsto_label₂ (x : FiberFiltration M) : Tendsto (fun f => lab Λ f x) atTop (𝓝 x) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun f => (dist_comm _ _).trans_le (dist_label_le Λ f x)) ?_)
  simpa using ((tendsto_Q (K := K) p).const_div_atTop √M.mass).add (Fil.tendsto_dist_clip x)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → FiberFiltration M) (s : OnePoint K)
variable {p}

theorem nf_lift {f R : ℕ} {w : Fin k → FiberFiltration M} (h : Grid Λ f w R) (e : ℕ) :
    nf Λ (f + e) nd w (p ^ e * R) s = nf Λ f nd w R s := by
  rw [nf, nf, eFin_up (nd.trans (frobeniusRootEmbedding Λ f)) (fun v => (Λ).Q f • w v) _ R _ _ p e
    (nd' := nd.trans (frobeniusRootEmbedding Λ (f + e))) (fun v => (up_root_add Λ f e _).symm) fun v => ?_, up_root_add,
    ← Q_frob (K := K), Q_add, mul_inv_rev, mul_smul, Q_inv_smul]
  rw [(h v).intPart, ← Q_frob (K := K), ← mul_smul, ← Q_add]
  exact (h.lift e v).intPart

theorem dist_nf {f f' R R' : ℕ} {w w' : Fin k → FiberFiltration M} (h : Grid Λ f w R) (h' : Grid Λ f' w' R') :
    dist (nf Λ f nd w R s) (nf Λ f' nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [← nf_lift nd s h f', ← nf_lift nd s h' f, add_comm f' f]
  exact dist_nf_level (h.lift f') (add_comm f' f ▸ h'.lift f) nd s

theorem dist_eLev (f f' : ℕ) :
    dist (eLev Λ nd y s f) (eLev Λ nd y' s f') ≤ ∑ v, dist (lab Λ f (y v)) (lab Λ f' (y' v)) := by
  rw [eLev_eq_nf_label, eLev_eq_nf_label]
  exact dist_nf nd s (grid_label Λ f y) (grid_label Λ f' y')

theorem cauchySeq_eLev : CauchySeq (eLev Λ nd y s) := by
  refine cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_eLev nd y y s n.1 n.2) ?_)
  rw [← prod_atTop_atTop_eq]
  simpa using tendsto_finsetSum Finset.univ fun v _ =>
    ((tendsto_label₂ p (y v)).comp tendsto_fst).dist ((tendsto_label₂ p (y v)).comp tendsto_snd)

variable (p) in
def eInf : FiberFiltration M :=
  haveI : Nonempty (FiberFiltration M) := ⟨0⟩
  limUnder atTop (eLev Λ nd y s)

variable (p) in
theorem tendsto_eLev : Tendsto (eLev Λ nd y s) atTop (𝓝 (eInf p nd y s)) :=
  haveI := Fil.complete (L := Lat M)
  (cauchySeq_eLev nd y s).tendsto_limUnder

theorem dist_eInf_nf {f R : ℕ} {w : Fin k → FiberFiltration M} (h : Grid Λ f w R) :
    dist (eInf p nd y s) (nf Λ f nd w R s) ≤ ∑ v, dist (y v) (w v) :=
  le_of_tendsto_of_tendsto' ((tendsto_eLev p nd y s).dist tendsto_const_nhds)
    (tendsto_finsetSum _ fun v _ => (tendsto_label₂ p (y v)).dist tendsto_const_nhds) fun n => by
      rw [eLev_eq_nf_label]
      exact dist_nf nd s (grid_label Λ n y) h

theorem eInf_grid {f R : ℕ} {w : Fin k → FiberFiltration M} (h : Grid Λ f w R) : eInf p nd w s = nf Λ f nd w R s :=
  dist_le_zero.1 (by simpa using dist_eInf_nf nd w s h)

variable (p)

theorem eInf_lip : dist (eInf p nd y s) (eInf p nd y' s) ≤ ∑ v, dist (y v) (y' v) :=
  le_of_tendsto_of_tendsto' ((tendsto_eLev p nd y s).dist (tendsto_eLev p nd y' s))
    (tendsto_finsetSum _ fun v _ => (tendsto_label₂ p (y v)).dist (tendsto_label₂ p (y' v))) fun n =>
      dist_eLev nd y y' s n n

theorem tendsto_eInf {α : Type*} {l : Filter α} {w : α → Fin k → FiberFiltration M} {y : Fin k → FiberFiltration M}
    (h : ∀ v, Tendsto (w · v) l (𝓝 (y v))) : Tendsto (fun n => eInf p nd (w n) s) l (𝓝 (eInf p nd y s)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => eInf_lip p nd _ y s) ?_)
  simpa using tendsto_finsetSum Finset.univ fun v _ => tendsto_iff_dist_tendsto_zero.1 (h v)

end AbcFoundations.JetTheory.EnumeratedFibers
