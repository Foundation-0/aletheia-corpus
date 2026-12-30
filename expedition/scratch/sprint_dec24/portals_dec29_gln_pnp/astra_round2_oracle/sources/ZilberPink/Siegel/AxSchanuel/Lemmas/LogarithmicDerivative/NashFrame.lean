import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part04

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

section Closure

variable {E : Type}

private def RingClosed (Q : (E → ℂ) → Prop) : Prop :=
  (∀ c : ℂ, Q fun _ => c) ∧ (∀ f g, Q f → Q g → Q fun w => f w + g w) ∧
    ∀ f g, Q f → Q g → Q fun w => f w * g w

private theorem RingClosed.sub {Q : (E → ℂ) → Prop} (hQ : RingClosed Q) {f g : E → ℂ}
    (hf : Q f) (hg : Q g) : Q fun w => f w - g w := by
  have h := hQ.2.1 _ _ hf (hQ.2.2 _ _ (hQ.1 (-1)) hg)
  simpa [sub_eq_add_neg] using h

private theorem RingClosed.sum {Q : (E → ℂ) → Prop} (hQ : RingClosed Q) {ι : Type}
    (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i, Q (f i)) : Q fun w => ∑ i ∈ s, f i w := by
  have h := Finset.sum_induction (s := s) f Q (fun a b ha hb => hQ.2.1 a b ha hb) (hQ.1 0)
    fun i _ => hf i
  convert h using 1
  funext w
  rw [Finset.sum_apply]

private theorem RingClosed.prod {Q : (E → ℂ) → Prop} (hQ : RingClosed Q) {ι : Type}
    (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i, Q (f i)) : Q fun w => ∏ i ∈ s, f i w := by
  have h := Finset.prod_induction (s := s) f Q (fun a b ha hb => hQ.2.2 a b ha hb) (hQ.1 1)
    fun i _ => hf i
  convert h using 1
  funext w
  rw [Finset.prod_apply]

private theorem RingClosed.det {Q : (E → ℂ) → Prop} (hQ : RingClosed Q) {m : Type} [Fintype m]
    [DecidableEq m] (A : E → Matrix m m ℂ) (hA : ∀ i j, Q fun w => A w i j) :
    Q fun w => (A w).det := by
  simp_rw [Matrix.det_apply']
  exact hQ.sum Finset.univ
    (fun (σ : Equiv.Perm m) w => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A w (σ i) i)
    fun σ => hQ.2.2 _ _ (hQ.1 _) (hQ.prod Finset.univ (fun i w => A w (σ i) i) fun i => hA _ _)

private theorem RingClosed.adjugate {Q : (E → ℂ) → Prop} (hQ : RingClosed Q) {m : Type}
    [Fintype m] [DecidableEq m] (A : E → Matrix m m ℂ) (hA : ∀ i j, Q fun w => A w i j)
    (i j : m) : Q fun w => (A w).adjugate i j := by
  simp_rw [Matrix.adjugate_apply]
  refine hQ.det (fun w => (A w).updateRow j (Pi.single i 1)) fun r c => ?_
  by_cases h : r = j
  · subst h
    simpa using hQ.1 ((Pi.single i (1 : ℂ) : m → ℂ) c)
  · simpa [Matrix.updateRow_ne h] using hA r c

private theorem RingClosed.mulVec {Q : (E → ℂ) → Prop} (hQ : RingClosed Q) {m k : Type}
    [Fintype k] (A : E → Matrix m k ℂ) (v : E → k → ℂ) (hA : ∀ i j, Q fun w => A w i j)
    (hv : ∀ j, Q fun w => v w j) (l : m) : Q fun w => (A w *ᵥ v w) l := by
  simp only [Matrix.mulVec, dotProduct]
  exact hQ.sum Finset.univ (fun j w => A w l j * v w j) fun j => hQ.2.2 _ _ (hA l j) (hv j)

private theorem linear_apply_eq_sum {n ι : Type} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ →ₗ[ℂ] (ι → ℂ)) (X : Matrix n n ℂ) (l : ι) :
    P X l = ∑ p, ∑ q, X p q * P (Matrix.single p q 1) l := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hs : Matrix.single p q (X p q) = X p q • Matrix.single p q (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, Pi.smul_apply, smul_eq_mul]

private theorem RingClosed.linear {Q : (E → ℂ) → Prop} (hQ : RingClosed Q) {n ι : Type}
    [Fintype n] [DecidableEq n] (P : Matrix n n ℂ →ₗ[ℂ] (ι → ℂ)) (A : E → Matrix n n ℂ)
    (hA : ∀ i j, Q fun w => A w i j) (l : ι) : Q fun w => P (A w) l := by
  have hfun : (fun w => P (A w) l) = fun w => ∑ p, ∑ q, A w p q * P (Matrix.single p q 1) l :=
    funext fun w => linear_apply_eq_sum P (A w) l
  rw [hfun]
  exact hQ.sum Finset.univ (fun p w => ∑ q, A w p q * P (Matrix.single p q 1) l) fun p =>
    hQ.sum Finset.univ (fun q w => A w p q * P (Matrix.single p q 1) l) fun q =>
      hQ.2.2 _ _ (hA p q) (hQ.1 _)

end Closure

private theorem ringClosed_analyticAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : E) : RingClosed fun f : E → ℂ => AnalyticAt ℂ f x :=
  ⟨fun _ => analyticAt_const, fun _ _ hf hg => hf.add hg, fun _ _ hf hg => hf.mul hg⟩

private theorem ringClosed_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Set E) : RingClosed fun f : E → ℂ => AnalyticOnNhd ℂ f D :=
  ⟨fun _ => analyticOnNhd_const, fun _ _ hf hg => hf.add hg, fun _ _ hf hg => hf.mul hg⟩

private theorem ringClosed_nash (n0 : N0) {d : Type} (D : Set (d → ℂ)) :
    RingClosed fun f : (d → ℂ) → ℂ => Nash D f := by
  refine ⟨fun c => ?_, fun f g hf hg => ((n0 _ _ D id).2.2.1 f g hf hg).1,
    fun f g hf hg => ((n0 _ _ D id).2.2.1 f g hf hg).2⟩
  show AlgOn D id fun _ => c
  simpa using (n0 _ _ D id).2.1 (MvPolynomial.C c)

private theorem exists_maximal_independent {d V : Type} [Fintype d] [AddCommGroup V]
    [Module ℂ V] (v : ℂ → d → V) (Δ : Set ℂ) (hΔ : Δ.Nonempty) :
    ∃ u2 ∈ Δ, ∃ K : Finset d, LinearIndependent ℂ (fun k : K => v u2 k) ∧
      ∀ u ∈ Δ, ∀ K' : Finset d, LinearIndependent ℂ (fun k : K' => v u k) → K'.card ≤ K.card := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ u ∈ Δ, ∃ K : Finset d, K.card = m ∧ LinearIndependent ℂ (fun k : K => v u k)
  obtain ⟨u0, hu0⟩ := hΔ
  have h0 : P 0 := ⟨u0, hu0, ∅, rfl, linearIndependent_empty_type⟩
  obtain ⟨u2, hu2, K, hK, hind⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (Fintype.card d)) h0
  exact ⟨u2, hu2, K, hind, fun u hu K' hK' =>
    hK ▸ Nat.le_findGreatest (Finset.card_le_univ K') ⟨u, hu, K', rfl, hK'⟩⟩

private theorem mem_span_of_maximal {d V : Type} [AddCommGroup V] [Module ℂ V] [DecidableEq d]
    (v : d → V) (K : Finset d) (hK : LinearIndependent ℂ fun k : K => v k)
    (hmax : ∀ K' : Finset d, LinearIndependent ℂ (fun k : K' => v k) → K'.card ≤ K.card)
    (i : d) : v i ∈ Submodule.span ℂ (Set.range fun k : K => v k) := by
  by_contra h
  have hi : i ∉ K := fun hi => h (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  have hins : LinearIndepOn ℂ v (insert i (K : Set d)) :=
    LinearIndepOn.insert hK (by rwa [Set.image_eq_range])
  rw [← Finset.coe_insert] at hins
  have hle := hmax (insert i K) hins
  rw [Finset.card_insert_of_notMem hi] at hle
  omega

theorem nashFrameImplication_holds : NashFrameImplication := by
  intro _ n0 n1 d n _ _ ω a Δ D harc hωan hωnash
  classical
  obtain ⟨u2, hu2, K, hKind, hKmax⟩ :=
    exists_maximal_independent (fun u j => ω j (a u)) Δ harc.ne
  have hu2D : a u2 ∈ D := harc.maps hu2
  let L := Fintype.linearCombination ℂ (fun k : K => ω k (a u2))
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    funext k
    exact Fintype.linearIndependent_iff.1 hKind c (by simpa [L, Fintype.linearCombination_apply] using hc) k
  obtain ⟨P, hP⟩ := L.exists_leftInverse_of_injective hker
  have hPω : ∀ k : K, P (ω k (a u2)) = Pi.single k 1 := by
    intro k
    have h1 : L (Pi.single k 1) = ω k (a u2) := by
      simp [L, Fintype.linearCombination_apply_single]
    rw [← h1, ← LinearMap.comp_apply, hP, LinearMap.id_apply]
  obtain ⟨M, hM⟩ : ∃ M : (d → ℂ) → Matrix K K ℂ, ∀ w, M w = Matrix.of fun (l k : K) => P (ω k w) l :=
    ⟨_, fun _ => rfl⟩
  have hM1 : M (a u2) = 1 := by
    ext l k
    rw [hM, Matrix.of_apply, hPω, Pi.single_apply, Matrix.one_apply]
  have hPsum : ∀ w (c : K → ℂ), P (∑ k, c k • ω k w) = M w *ᵥ c := by
    intro w c
    funext l
    simp [hM, Matrix.mulVec, dotProduct, map_sum, Finset.sum_apply, mul_comm]
  have hindep : ∀ w, (M w).det ≠ 0 → LinearIndependent ℂ (fun k : K => ω k w) := by
    intro w hdet
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have hMc : M w *ᵥ c = 0 := by rw [← hPsum, hc, map_zero]
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hMc)
  obtain ⟨δ, hδ⟩ : ∃ δ : d → n → n → (d → ℂ) → ℂ, ∀ i p q w, δ i p q w =
      (M w).det * ω i w p q - ∑ k, ((M w).adjugate *ᵥ P (ω i w)) k * ω k w p q :=
    ⟨_, fun _ _ _ _ => rfl⟩
  have closed : ∀ Q : ((d → ℂ) → ℂ) → Prop, RingClosed Q → (∀ j p q, Q fun w => ω j w p q) →
      Q (fun w => (M w).det) ∧ (∀ i k, Q fun w => ((M w).adjugate *ᵥ P (ω i w)) k) ∧
        ∀ i p q, Q (δ i p q) := by
    intro Q hQ hent
    have hMent : ∀ l k, Q fun w => M w l k := by
      intro l k
      simp only [hM, Matrix.of_apply]
      exact hQ.linear P (ω k) (hent k) l
    have hadj : ∀ i k, Q fun w => ((M w).adjugate *ᵥ P (ω i w)) k := fun i k =>
      hQ.mulVec _ _ (hQ.adjugate M hMent) (fun l => hQ.linear P (ω i) (hent i) l) k
    refine ⟨hQ.det M hMent, hadj, fun i p q => ?_⟩
    have hfun : δ i p q = fun w =>
        (M w).det * ω i w p q - ∑ k, ((M w).adjugate *ᵥ P (ω i w)) k * ω k w p q :=
      funext (hδ i p q)
    rw [hfun]
    exact hQ.sub (hQ.2.2 _ _ (hQ.det M hMent) (hent i p q))
      (hQ.sum Finset.univ (fun k w => ((M w).adjugate *ᵥ P (ω i w)) k * ω k w p q) fun k =>
        hQ.2.2 _ _ (hadj i k) (hent k p q))
  have hAt := closed _ (ringClosed_analyticAt (a u2)) fun j p q => hωan j p q (a u2) hu2D
  have hOn := closed _ (ringClosed_analyticOnNhd D) fun j p q => hωan j p q
  have hNash := closed _ (ringClosed_nash n0 D) fun j p q => hωnash j p q
  have hdet0 : (M (a u2)).det ≠ 0 := by rw [hM1, Matrix.det_one]; exact one_ne_zero
  have hevent : ∀ᶠ w in 𝓝 (a u2), (M w).det ≠ 0 := hAt.1.continuousAt.eventually_ne hdet0
  have harcδ : ∀ i p q, ∀ᶠ u in 𝓝 u2, a u ∈ D ∧ δ i p q (a u) = 0 := by
    intro i p q
    have hΔ : ∀ᶠ u in 𝓝 u2, u ∈ Δ := harc.isOpen.mem_nhds hu2
    have hdetarc : ∀ᶠ u in 𝓝 u2, (M (a u)).det ≠ 0 :=
      (harc.an u2 hu2).continuousAt.tendsto.eventually hevent
    filter_upwards [hΔ, hdetarc] with u hu hdet
    refine ⟨harc.maps hu, ?_⟩
    have hspan := mem_span_of_maximal (fun j => ω j (a u)) K (hindep _ hdet)
      (fun K' hK' => hKmax u hu K' hK') i
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hspan
    have hPi : P (ω i (a u)) = M (a u) *ᵥ c := by rw [← hc, hPsum]
    have hadj : (M (a u)).adjugate *ᵥ P (ω i (a u)) = (M (a u)).det • c := by
      rw [hPi, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have hentry : ω i (a u) p q = ∑ k, c k * ω k (a u) p q := by
      rw [← hc, Matrix.sum_apply]
      simp [Matrix.smul_apply]
    rw [hδ, hadj, hentry, Finset.mul_sum]
    simp [mul_assoc]
  have hzero : ∀ i p q, ∀ w ∈ D, δ i p q w = 0 := fun i p q =>
    (n1 d).1 D (δ i p q) a u2 harc.openD harc.conv.isPreconnected (hOn.2.2 i p q)
      (hNash.2.2 i p q) (harc.ind u2 hu2) (harcδ i p q)
  refine ⟨u2, hu2, K, fun i k w => ((M w).det)⁻¹ * ((M w).adjugate *ᵥ P (ω i w)) k,
    fun i k => (hAt.1.inv hdet0).mul (hAt.2.1 i k), ?_⟩
  filter_upwards [hevent, harc.openD.mem_nhds hu2D] with w hdet hwD
  refine ⟨hindep w hdet, fun i => ?_⟩
  ext p q
  have h := hzero i p q w hwD
  rw [hδ] at h
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, eq_comm, inv_mul_eq_iff_eq_mul₀ hdet]
  linear_combination -h

end SiegelZilberPink.AxSchanuelOnArc
