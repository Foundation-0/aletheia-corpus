import PCurvature.ZeroEstimate.Jets.Shidlovsky
import PCurvature.ZeroEstimate.Defs

noncomputable section

namespace PCurvatureTheory.Zero.Jets

open Polynomial Matrix
open scoped PowerSeries

variable {K ι ν τ : Type*} [Field K] [Fintype ι] [Fintype ν] [Fintype τ]

def pair (z : ν → ι → K⟦X⟧) : (ν → ι → K[X]) →ₗ[K[X]] K⟦X⟧ where
  toFun h := ∑ n, ∑ i, (h n i : K⟦X⟧) * z n i
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Fund.poly_smul, Finset.mul_sum, mul_assoc]

theorem pair_apply (z : ν → ι → K⟦X⟧) (h) : pair z h = ∑ n, ∑ i, (h n i : K⟦X⟧) * z n i := rfl

def defect (S : Sys K ι) : (ι → K⟦X⟧) →ₗ[K] ι → K⟦X⟧ where
  toFun y i := theta S.q (y i) - ∑ j, (S.A i j : K⟦X⟧) * y j
  map_add' _ _ := funext fun i => by simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]; ring
  map_smul' _ _ := funext fun i => by simp [smul_sub, Finset.smul_sum]

theorem defect_apply (S : Sys K ι) (y i) : defect S y i = theta S.q (y i) - ∑ j, (S.A i j : K⟦X⟧) * y j := rfl

theorem theta_pair (S : Sys K ι) (z : ν → ι → K⟦X⟧) (h) :
    theta S.q (pair z h) = pair z (fun n => step S (h n)) + pair (fun n => defect S (z n)) h := by
  rw [pair_apply, map_sum]
  simp only [theta_row, Finset.sum_add_distrib, pair_apply, defect_apply]

variable [DecidableEq ι] [CharZero K] {S : Sys K ι}

theorem pair_injective (irred : S.Irred) : Function.Injective (pair fun b j => S.fund j b) :=
  (injective_iff_map_eq_zero _).2 fun h e => funext₂ fun b j => congrFun₂ (irred (.of fun j b => h b j) (Finset.sum_comm.trans e)) j b

theorem independent_step (irred : S.Irred) {h : ν → ι → K[X]} (hh : LinearIndependent K h) :
    LinearIndependent K fun (x : ν × ι) (k : ℕ) => ((step S)^[k] (h x.1) x.2).coeff 0 := by
  refine Fintype.linearIndependent_iff.2 fun c hc x => ?_
  have h0 : ∑ x : ν × ι, c x • ∑ i, (h x.1 i : K⟦X⟧) * S.fund i x.2 = 0 := by
    ext m
    refine PowerSeries.X_pow_dvd_iff.1 (dvd_of_iterate S.isUnit_coe_q fun k _ => ?_) m m.lt_succ_self
    rw [iterate_sum, map_sum]
    simpa only [PowerSeries.constantCoeff_smul, constantCoeff_iterate_row, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using congrFun hc k
  have : (fun b => ∑ n, c (n, b) • h n) = 0 := pair_injective irred <| by
    rw [map_zero, ← h0, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.sum_apply, coe_sum, Finset.sum_mul, Finset.smul_sum, Pi.smul_apply, Polynomial.coe_smul, smul_mul_assoc]
    exact Finset.sum_comm
  exact Fintype.linearIndependent_iff.1 hh _ (congrFun this x.2) x.1

theorem dense (irred : S.Irred) {h : ν → ι → K[X]} (hh : LinearIndependent K h) {z : ν → ι → K⟦X⟧} (hz : ∀ n i, defect S (z n) i ∈ S.span)
    (rel : pair z h ∈ S.span) : ∃ g : K[X], g ≠ 0 ∧ ∀ n i, g • z n i ∈ S.span := by
  classical
  have rels (k) : pair z (fun n => (step S)^[k] (h n)) ∈ S.span := by
    induction k with
    | zero => exact rel
    | succ k ih =>
      have := S.derivative_mem_span ih
      rw [← theta_apply, theta_pair] at this
      simp only [Function.iterate_succ_apply']
      exact (S.span.add_mem_iff_left (sum_mem fun n _ => sum_mem fun i _ => S.coe_mul_mem_span _ (hz n i))).1 this
  have onto (v : ν × ι → K) : ∃ p : ν × ι → K[X], (∀ x, (p x).coeff 0 = v x) ∧ ∑ x, p x • z x.1 x.2 ∈ S.span := by
    have hv := (span_flip_eq_top_iff_linearIndependent.2 (independent_step irred hh)).ge (Submodule.mem_top (x := v))
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨k, rfl⟩ := hv
      exact ⟨fun x => (step S)^[k] (h x.1) x.2, fun _ => rfl, by simpa only [Fintype.sum_prod_type, Fund.poly_smul, pair_apply] using rels k⟩
    | zero => exact ⟨0, by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨p, e, hp⟩ := hv
      obtain ⟨p', e', hp'⟩ := hw
      exact ⟨p + p', by simp [e, e'], by simpa only [Pi.add_apply, add_smul, Finset.sum_add_distrib] using add_mem hp hp'⟩
    | smul c v _ hv =>
      obtain ⟨p, e, hp⟩ := hv
      exact ⟨fun x => C c * p x, by simp [e], by simpa only [mul_smul, Finset.smul_sum] using S.span.smul_mem (C c) hp⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (ν × ι) (ν × ι) K[X], _ := Classical.skolem.1 fun x => onto ((1 : Matrix _ _ K) x)
  refine ⟨P.det, fun h0 => ?_, fun n i => ?_⟩
  · have := RingHom.map_det constantCoeff P
    rw [show constantCoeff.mapMatrix P = 1 from Matrix.ext fun x => (hP x).1] at this
    simp [h0] at this
  · have : ∑ x, (P.adjugate * P) (n, i) x • z x.1 x.2 ∈ S.span := by
      simp only [mul_apply, Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      exact sum_mem fun x _ => by rw [← Finset.smul_sum]; exact S.span.smul_mem _ (hP x).2
    simpa [adjugate_mul, one_apply] using this

theorem eq_zero_of_pair_mem (irred : S.Irred) {z : ν → ι → K⟦X⟧} (hz : ∀ n i, defect S (z n) i ∈ S.span)
    (free : ∀ (c : ν → K) (g : K[X]), g ≠ 0 → (∀ i, g • (∑ n, c n • z n) i ∈ S.span) → c = 0) {h} (rel : pair z h ∈ S.span) : h = 0 := by
  obtain ⟨μ, a, ha, hs, hh⟩ := exists_linearIndependent' K h
  have := Fintype.ofInjective a ha
  choose c hc using fun n => (Submodule.mem_span_range_iff_exists_fun K).1 (hs.ge (Submodule.subset_span ⟨n, rfl⟩))
  obtain ⟨g, hg, e⟩ := dense irred hh (z := fun m => ∑ n, c n m • z n)
    (fun m i => by simpa using sum_mem fun n _ => S.span.smul_of_tower_mem (c n m) (hz n i)) (by
      convert rel using 1
      conv_rhs => rw [← funext hc]
      simp only [pair_apply, Finset.sum_apply, coe_sum, Finset.sum_mul, Finset.mul_sum, Pi.smul_apply, Polynomial.coe_smul, smul_mul_assoc, mul_smul_comm]
      exact Finset.sum_comm_cycle.trans (Finset.sum_congr rfl fun n _ => Finset.sum_comm))
  funext n
  rw [← hc n]
  exact Finset.sum_eq_zero fun m _ => smul_eq_zero_of_left (congrFun (free _ g hg (e m)) n) _

theorem coboundary {B : τ → Matrix ι ι K[X]} (eff : Effective S B) (irred : S.Irred) {c : ι → τ → K} {z : ι → K⟦X⟧}
    (hz : ∀ i, defect S z i = pair (fun b j => S.fund j b) fun b j => (∑ t, c b t • B t) i j) {g : K[X]} (hg : g ≠ 0) (h : ∀ i, g • z i ∈ S.span) (b : ι) :
    c b = 0 := by
  have (i : ι) : ∃ f, pair (fun b j => S.fund j b) f = (g : K⟦X⟧) * z i := by
    obtain ⟨f, hf⟩ := S.mem_span.1 (h i)
    exact ⟨fun b j => f j b, Finset.sum_comm.trans (hf.trans (Fund.poly_smul _ _))⟩
  choose f hf using this
  have key (i) : g ^ 2 • (fun b j => (∑ t, c b t • B t) i j) = g • (fun b => step S (f i b)) - (S.q * derivative g) • f i - g • ∑ j, S.A i j • f j := by
    apply pair_injective irred
    have e := theta_pair S (fun b j => S.fund j b) (f i)
    rw [show pair (fun b => defect S fun j => S.fund j b) (f i) = 0 by simp [pair_apply, defect_apply, theta_apply, Sys.solves_iff.1 S.solves_fund],
      add_zero] at e
    simp only [map_sub, map_smul, map_sum, ← e, ← hz, hf, Fund.poly_smul, defect_apply, mul_left_comm _ (g : K⟦X⟧), ← Finset.mul_sum]
    simp only [theta_apply, Derivation.leibniz, PowerSeries.derivative_coe, smul_eq_mul, Polynomial.coe_mul, Polynomial.coe_pow]
    ring
  refine eff _ (.of fun i j => f i b j) g hg (Matrix.ext fun i j => ?_)
  have := congrFun₂ (key i) b j
  simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, step] at this
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, mul_apply, map_apply, of_apply, smul_eq_mul]
  linear_combination this

theorem deformation {B : τ → Matrix ι ι K[X]} (eff : Effective S B) (irred : S.Irred) {z : ι × τ → ι → K⟦X⟧}
    (hz : ∀ n i, defect S (z n) i = ∑ j, (B n.2 i j : K⟦X⟧) * S.fund j n.1) {h} (rel : pair z h ∈ S.span) : h = 0 := by
  refine eq_zero_of_pair_mem irred (fun n i => hz n i ▸ sum_mem fun j _ => S.coe_mul_mem_span _ (S.fund_mem_span _ _)) (fun c g hg e => ?_) rel
  refine funext fun n => congrFun (coboundary eff irred (c := fun b t => c (b, t)) (fun i => ?_) hg e n.1) n.2
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hz, pair_apply, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply,
    coe_sum, Finset.sum_mul, Finset.smul_sum, Polynomial.coe_smul, smul_mul_assoc]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

end PCurvatureTheory.Zero.Jets
