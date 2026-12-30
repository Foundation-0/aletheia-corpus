module

public import Mathlib

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
variable {A : Type} [CommRing A]

abbrev IntMonoidRing (A : Type) [CommRing A] := MonoidAlgebra ℤ A
def br (t : A) : IntMonoidRing A := MonoidAlgebra.single t 1
def io (s t : A) : IntMonoidRing A := br s + br t - br (s + t)
def idl (A : Type) [CommRing A] : Ideal (IntMonoidRing A) := Ideal.span {x | ∃ s t, x = io s t}
def theta (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : IntMonoidRing A →ₐ[ℤ] WittVector p A :=
  MonoidAlgebra.lift ℤ (WittVector p A) A (WittVector.teichmuller p)

theorem bracket_mul₂ (s t : A) : br (s * t) = br s * br t := by
  simp [br, MonoidAlgebra.single_mul_single]

theorem bracket_one₂ : br (1 : A) = 1 := rfl

theorem bracket_pow₂ (t : A) (k : ℕ) : br (t ^ k) = br t ^ k := by
  simp [br, MonoidAlgebra.single_pow]

theorem br_mul_io_eq_io_mul (r s t : A) : br r * io s t = io (r * s) (r * t) := by
  simp only [io, ← mul_add, bracket_mul₂, mul_sub]

theorem iota_mem_augmentationIdeal (s t : A) : io s t ∈ idl A := Ideal.subset_span ⟨s, t, rfl⟩

theorem theta_bracket_eq_teichmuller (p : ℕ) [Fact p.Prime] (t : A) : theta p A (br t) = WittVector.teichmuller p t := by
  simp [theta, br]

private theorem mem_of_forall_bracket_mem (H : AddSubgroup (IntMonoidRing A)) (h : ∀ t, br t ∈ H) (χ : IntMonoidRing A) : χ ∈ H := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => exact H.add_mem hx hy
  | smul z _ hx => exact H.zsmul_mem hx z

private theorem mem_closure_iota {χ : IntMonoidRing A} (h : χ ∈ idl A) :
    χ ∈ AddSubgroup.closure {x : IntMonoidRing A | ∃ s t, x = io s t} := by
  set H := AddSubgroup.closure {x : IntMonoidRing A | ∃ s t, x = io s t}
  have hbr (r : A) : H ≤ H.comap (AddMonoidHom.mulLeft (br r)) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨s, t, rfl⟩
    exact AddSubgroup.subset_closure ⟨r * s, r * t, br_mul_io_eq_io_mul r s t⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact AddSubgroup.subset_closure hx
  | zero => exact H.zero_mem
  | add _ _ _ _ hx hy => exact H.add_mem hx hy
  | smul a x _ hx => exact mem_of_forall_bracket_mem (H.comap (AddMonoidHom.mulRight x)) (fun r => hbr r hx) a

private def ev (A : Type) [CommRing A] : IntMonoidRing A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem ev_bracket (t : A) : ev A (br t) = t := by simp [ev, br]

private def bracketQuotHom (A : Type) [CommRing A] : A →+ IntMonoidRing A ⧸ idl A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (br t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact iota_mem_augmentationIdeal s t

private theorem mem_ideal_of_eval_eq_zero {χ : IntMonoidRing A} (h : ev A χ = 0) : χ ∈ idl A := by
  have key : Ideal.Quotient.mk (idl A) χ = bracketQuotHom A (ev A χ) := by
    refine mem_of_forall_bracket_mem (AddMonoidHom.eqLocus (Ideal.Quotient.mk (idl A) : IntMonoidRing A →+ IntMonoidRing A ⧸ idl A)
      ((bracketQuotHom A).comp (ev A : IntMonoidRing A →+ A))) (fun t => ?_) χ
    change Ideal.Quotient.mk (idl A) (br t) = bracketQuotHom A (ev A (br t))
    rw [ev_bracket]
    rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]

private theorem iota_eq_add_sub (s t b : A) : io s t = io s b + io (s + b) t - io (s + t) b := by
  simp only [io, add_right_comm s b t]
  abel

private theorem mem_closure_iota_add_ne_zero {ι K : Type} [Field K] [Infinite K] {χ : IntMonoidRing (ι → K)} (h : χ ∈ idl (ι → K)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = io s t} := by
  classical
  refine (AddSubgroup.closure_le _).2 ?_ (mem_closure_iota h)
  rintro _ ⟨s, t, rfl⟩
  choose b hb using fun i => Infinite.exists_notMem_finset ({-s i, -(s i + t i)} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← add_eq_zero_iff_eq_neg'] at hb
  rw [iota_eq_add_sub s t b]
  refine sub_mem (add_mem ?_ ?_) ?_
  · exact AddSubgroup.subset_closure ⟨s, b, fun i => (hb i).1, rfl⟩
  · refine AddSubgroup.subset_closure ⟨s + b, t, fun i => ?_, rfl⟩
    rw [Pi.add_apply, add_right_comm]
    exact (hb i).2
  · exact AddSubgroup.subset_closure ⟨s + t, b, fun i => (hb i).2, rfl⟩

theorem pow_le_closure {ι K : Type} [Field K] [Infinite K] (n : ℕ) {χ : IntMonoidRing (ι → K)} (h : χ ∈ idl (ι → K) ^ (n + 1)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : Fin (n + 1) → ι → K, (∀ j i, s j i + t j i ≠ 0) ∧
      x = ∏ j, io (s j) (t j)} := by
  induction n generalizing χ with
  | zero =>
    refine AddSubgroup.closure_mono ?_ (mem_closure_iota_add_ne_zero (by simpa using h))
    rintro _ ⟨s, t, hst, rfl⟩
    exact ⟨fun _ => s, fun _ => t, fun _ => hst, by simp⟩
  | succ n ih =>
    set H := AddSubgroup.closure {x | ∃ s t : Fin (n + 1 + 1) → ι → K, (∀ j i, s j i + t j i ≠ 0) ∧
      x = ∏ j, io (s j) (t j)}
    rw [pow_succ'] at h
    refine Submodule.mul_induction_on h (fun x hx y hy => ?_) fun _ _ => add_mem
    refine (AddSubgroup.closure_le (H.comap (AddMonoidHom.mulRight y))).2 ?_ (mem_closure_iota_add_ne_zero hx)
    rintro _ ⟨s₀, t₀, h₀, rfl⟩
    refine (AddSubgroup.closure_le (H.comap (AddMonoidHom.mulLeft (io s₀ t₀)))).2 ?_ (ih hy)
    rintro _ ⟨s, t, hst, rfl⟩
    refine AddSubgroup.subset_closure ⟨Fin.cons s₀ s, Fin.cons t₀ t, fun j => ?_, ?_⟩
    · exact Fin.cases h₀ hst j
    · rw [Fin.prod_univ_succ (n := n + 1)]
      rfl

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

omit [Fact p.Prime] [PerfectRing A p] in
private theorem natCast_mem_augmentationIdeal : (p : IntMonoidRing A) ∈ idl A :=
  mem_ideal_of_eval_eq_zero (by rw [map_natCast, CharP.cast_eq_zero])

private theorem augmentationIdeal_le_sq_sup : idl A ≤ idl A * idl A ⊔ Ideal.span {(p : IntMonoidRing A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (br a) (br b)
  obtain ⟨v, hv⟩ := exists_add_pow_prime_eq hp (io a b) (br (a + b))
  have hsum : io a b + br (a + b) = br a + br b := by rw [io, sub_add_cancel]
  have key : io (frobenius A p a) (frobenius A p b) =
      io a b ^ p + p * (io a b * br (a + b) * v - br a * br b * u) := by
    rw [io, ← map_add]
    simp only [frobenius_def, bracket_pow₂]
    rw [hsum] at hv
    linear_combination hv - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (iota_mem_augmentationIdeal a b) p)

private theorem augmentationIdeal_le_pow_sup (n : ℕ) : idl A ≤ idl A ^ n ⊔ Ideal.span {(p : IntMonoidRing A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (augmentationIdeal_le_sq_sup p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _

omit [CharP A p] [PerfectRing A p] in
private theorem theta_coeff_zero (χ : IntMonoidRing A) : (theta p A χ).coeff 0 = ev A χ := by
  refine mem_of_forall_bracket_mem (AddMonoidHom.eqLocus
    ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp (theta p A : IntMonoidRing A →+ WittVector p A))
    (ev A : IntMonoidRing A →+ A)) (fun t => ?_) χ
  change (theta p A (br t)).coeff 0 = ev A (br t)
  rw [theta_bracket_eq_teichmuller, ev_bracket, WittVector.teichmuller_coeff_zero]

private theorem dvd_theta_of_mem {n : ℕ} {χ : IntMonoidRing A} (h : χ ∈ idl A ^ n) :
    (p : WittVector p A) ^ n ∣ theta p A χ := by
  have h₁ : (idl A).map (theta p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero, theta_coeff_zero]
    simp [io, ev_bracket]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

private theorem mem_of_dvd_theta {n : ℕ} {χ : IntMonoidRing A} (h : (p : WittVector p A) ^ n ∣ theta p A χ) :
    χ ∈ idl A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ idl A := by
      refine mem_ideal_of_eval_eq_zero ?_
      rw [← theta_coeff_zero p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (augmentationIdeal_le_pow_sup p (n + 1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (dvd_theta_of_mem p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ : theta p A ψ = (p : WittVector p A) ^ n * w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (natCast_mem_augmentationIdeal p)

private theorem dvd_iff_coeff (n : ℕ) (x : WittVector p A) :
    (p : WittVector p A) ^ n ∣ x ↔ ∀ j < n, x.coeff j = 0 := by
  rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]

variable {p}

private theorem teichmuller_neg_one (hp : p ≠ 2) : WittVector.teichmuller p (-1 : A) = -1 := by
  have hodd (k : ℕ) : Odd (p ^ k) := ((Fact.out : p.Prime).odd_of_ne_two hp).pow
  have h₁ : (p : WittVector p A) ∣ WittVector.teichmuller p (-1 : A) - -1 := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero,
      map_neg WittVector.constantCoeff, map_one]
    rfl
  ext k
  have h₂ := dvd_sub_pow_of_dvd_sub h₁ k
  rw [← map_pow, (hodd k).neg_one_pow, (hodd k).neg_one_pow, dvd_iff_coeff,
    ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at h₂
  exact h₂ k k.lt_succ_self

omit [PerfectRing A p] in
private theorem coeff_sum_teichmuller {n : ℕ} (t : Fin n → A) (j : Fin n) :
    (∑ i, WittVector.teichmuller p (t i) * (p : WittVector p A) ^ (i : ℕ)).coeff j = t j ^ p ^ (j : ℕ) := by
  rw [WittVector.sum_coeff_eq_coeff_sum, Finset.sum_eq_single j, WittVector.teichmuller_mul_pow_coeff]
  · exact fun i _ hi => WittVector.teichmuller_mul_pow_coeff_of_ne _ (Fin.val_ne_of_ne hi.symm)
  · simp
  · refine fun m => ⟨fun ⟨a, _, ha⟩ ⟨b, _, hb⟩ => Subtype.ext (Fin.ext ?_)⟩
    have ha' := Not.imp_symm (WittVector.teichmuller_mul_pow_coeff_of_ne _) ha
    have hb' := Not.imp_symm (WittVector.teichmuller_mul_pow_coeff_of_ne _) hb
    exact ha'.symm.trans hb'

def unipotentFormalSum (n : ℕ) (h : ℤ) (ξ : WittVector p A) : IntMonoidRing A :=
  ∑ j : Fin n, ((p : ℤ) ^ (j : ℕ) * h) • (br (ξ.coeff j ^ p ^ (n - 1 - j)) - br (-ξ.coeff j ^ p ^ (n - 1 - j)))
variable {n : ℕ} {h : ℤ} (hp : p ≠ 2) (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n])
include hp hh
theorem coeff_theta_unipotentFormalSum (ξ : WittVector p A) {j : ℕ} (hj : j < n) :
    (theta p A (unipotentFormalSum n h ξ)).coeff j = ξ.coeff j ^ p ^ (n - 1) := by
  set τ : Fin n → A := fun i => ξ.coeff i ^ p ^ (n - 1 - i) with hτ
  set S := ∑ i, WittVector.teichmuller p (τ i) * (p : WittVector p A) ^ (i : ℕ) with hS
  have hval : theta p A (unipotentFormalSum n h ξ) = ((2 * h : ℤ) : WittVector p A) * S := by
    rw [unipotentFormalSum, map_sum, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_sub, theta_bracket_eq_teichmuller, theta_bracket_eq_teichmuller, ← neg_one_mul, map_mul, teichmuller_neg_one hp, zsmul_eq_mul]
    push_cast
    ring
  have hdvd : (p : WittVector p A) ^ n ∣ theta p A (unipotentFormalSum n h ξ) - S := by
    obtain ⟨c, hc⟩ := hh.symm.dvd
    refine ⟨c * S, ?_⟩
    rw [hval, eq_add_of_sub_eq hc]
    push_cast
    ring
  rw [dvd_iff_coeff, ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at hdvd
  rw [hdvd j hj, coeff_sum_teichmuller τ ⟨j, hj⟩, hτ]
  simp only
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (Nat.le_sub_one_of_lt hj)]

private theorem dvd_theta_unipotentFormalSum_sub (ξ : WittVector p A) : (p : WittVector p A) ^ n ∣
    theta p A (unipotentFormalSum n h ξ) - (WittVector.frobenius ^ (n - 1) : WittVector p A →+* WittVector p A) ξ := by
  rw [dvd_iff_coeff, ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero]
  intro j hj
  rw [coeff_theta_unipotentFormalSum hp hh ξ hj, RingHom.coe_pow, WittVector.iterate_frobenius_coeff]

theorem unipotentFormalSum_add_sub_mem_pow (ξ ε : WittVector p A) : unipotentFormalSum n h (ξ + ε) - (unipotentFormalSum n h ξ + unipotentFormalSum n h ε) ∈ idl A ^ n := by
  refine mem_of_dvd_theta p ?_
  have hsum := (dvd_theta_unipotentFormalSum_sub hp hh (ξ + ε)).sub
    ((dvd_theta_unipotentFormalSum_sub hp hh ξ).add (dvd_theta_unipotentFormalSum_sub hp hh ε))
  convert hsum using 1
  simp only [map_sub, map_add]
  ring

theorem unipotentFormalSum_intCast_sub_mem_pow (z : ℤ) : unipotentFormalSum n h (z : WittVector p A) - z • br 1 ∈ idl A ^ n := by
  refine mem_of_dvd_theta p ?_
  have hz := dvd_theta_unipotentFormalSum_sub hp hh (z : WittVector p A)
  rw [map_intCast] at hz
  rwa [map_sub, map_zsmul, bracket_one₂, map_one, zsmul_one]

end AbcFoundations.WittJets
