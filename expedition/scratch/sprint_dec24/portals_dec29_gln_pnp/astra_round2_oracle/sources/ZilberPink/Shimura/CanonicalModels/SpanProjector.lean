import ZilberPink.Shimura.CanonicalModels.Statements
import ZilberPink.Shimura.HermitianDomains.Chart

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.CanonicalModels.DomainSpanProjector
open Matrix Complex Filter Topology ShimuraZilberPink.L
open NormedSpace (exp)
variable {D : LieLatticeDatum} {e : SquareMatrix₁₁ D.n ℝ} {u v : CoordVector D.n ℝ}

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem dz {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] (δ : 𝔸) (Φ : 𝔸 →ₗ[ℝ] F) :
    HasDerivAt (fun t : ℝ => Φ (exp (t • δ))) (Φ δ) 0 :=
  (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const δ 0)).congr_deriv (by simp)
open scoped Matrix.Norms.Operator in
theorem dx {n : ℕ} (A : SquareMatrix₁₁ n ℝ) (x : CoordVector n ℝ) (l : CoordVector n ℝ →ₗ[ℝ] F) :
    HasDerivAt (fun t : ℝ => l (exp (t • A) *ᵥ x)) (l (A *ᵥ x)) 0 := dz A (l ∘ₗ toLin'.toLinearMap.flip x)
end

variable (D) in
abbrev gp : Submodule ℝ (CoordVector D.n ℝ) := Submodule.span ℝ D.X
variable (D) in
def CentralisesDomain (v : CoordVector D.n ℝ) : Prop := ∀ y ∈ D.X, ad D.L ℝ y *ᵥ v = 0
theorem y0X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem keep {g g' : SquareMatrix₁₁ D.n ℝ} (a : PreservesBracket₂ D.L g) (i : g * g' = 1) (h : u ∈ D.X) (k : g *ᵥ u ∈ D.X) (hv : v ∈ D.X) : g *ᵥ v ∈ D.X :=
  (c_dom k).le ((isPreconnected_connectedComponentIn.image (g *ᵥ ·)
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn ⟨u, h, rfl⟩
      (by rintro _ ⟨w, m, rfl⟩; exact a.pts i (c_pts m)) ⟨v, hv, rfl⟩)
theorem ideal (Z : CoordVector D.n ℝ) (h : v ∈ gp D) : ad D.L ℝ Z *ᵥ v ∈ gp D :=
  (Submodule.span_le (p := (gp D).comap (ad D.L ℝ Z).mulVecLin)).2 (fun y hy =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (gp D) _).1 fun l hl => (dx _ y l).unique
      ((hasDerivAt_const 0 0).congr_of_eventuallyEq (.of_forall fun t => (Submodule.mem_dualAnnihilator l).1 hl _
        (Submodule.subset_span (by rw [← ad_smul]; exact exp_dom _ hy))))) h
theorem ideal' (Z : CoordVector D.n ℝ) (h : v ∈ gp D) : ad D.L ℝ v *ᵥ Z ∈ gp D := by rw [ad_alt]; exact neg_mem (ideal Z h)
theorem CentralisesDomain.gp (h : CentralisesDomain D v) (hu : u ∈ gp D) : ad D.L ℝ v *ᵥ u = 0 :=
  (Submodule.span_le (p := LinearMap.ker (ad D.L ℝ v).mulVecLin)).2
    (fun y hy => show ad D.L ℝ v *ᵥ y = 0 by rw [ad_alt, h y hy, neg_zero]) hu
theorem CentralisesDomain.br (h : CentralisesDomain D v) (Z : CoordVector D.n ℝ) : CentralisesDomain D (ad D.L ℝ Z *ᵥ v) := fun y hy => by
  rw [jac, h y hy, mulVec_zero, add_zero, ad_alt, h.gp (ideal' Z (Submodule.subset_span hy)), neg_zero]
theorem CentralisesDomain.zero (h : CentralisesDomain D v) (k : v ⬝ᵥ killingFormMatrix D.L ℝ *ᵥ v = 0) : v = 0 := by_contra fun z =>
  ((cartanForm_posDef D.mem).dotProduct_mulVec_pos z).ne' (by
    rw [qf, neg_mulVec, ← mulVec_mulVec, tht, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h _ y0X,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, star_trivial, k, neg_zero])
theorem dis (h : CentralisesDomain D v) (k : v ∈ gp D) : v = 0 := h.zero (by
  rw [killingMatrix_eq_trace_ad_mul_ad, show ad D.L ℝ v * ad D.L ℝ v = 0 from mulVec_injective (funext fun z => by
    rw [← mulVec_mulVec, h.gp (ideal' z k), zero_mulVec]), trace_zero])
theorem ex (D : LieLatticeDatum) : ∃ e, IsSpanProjector D e := by
  have o : ∀ w ∈ (toBilin' (killingFormMatrix D.L ℝ)).orthogonal (gp D), CentralisesDomain D w := fun w h y hy =>
    eq_zero_of_mulVec_eq_zero (killingMatrix_det_ne_zero D.mem) (dotProduct_eq_zero_iff.1 fun z => by
      rw [dotProduct_comm, ← neg_eq_zero, ← killingForm_invariant, ← toBilin'_apply']
      exact h _ (ideal' z (Submodule.subset_span hy)))
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (killingFormMatrix D.L ℝ)) (W := gp D) fun a b h => by
    rwa [toBilin'_apply', killingMatrix_dotProduct_comm, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun v a b => dis (o v b) a)
  refine ⟨LinearMap.toMatrix' (LinearMap.ofIsCompl c (gp D).subtype 0), fun y hy => (LinearMap.toMatrix'_mulVec _ _).trans
    (LinearMap.ofIsCompl_apply_left c ⟨y, Submodule.subset_span hy⟩), fun v => ?_⟩
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (c.codisjoint.eq_top.ge (Submodule.mem_top (x := v)))
  rw [LinearMap.toMatrix'_mulVec, map_add, LinearMap.ofIsCompl_apply_left c ⟨a, p⟩, LinearMap.ofIsCompl_apply_right c ⟨b, q⟩]
  simpa using ⟨p, o b q⟩

section
variable {R : Type} [Field R] [CharZero R] {S T : SquareMatrix₁₁ D.n R}
variable (D) in
def IsInCentroid (T : SquareMatrix₁₁ D.n R) : Prop := ∀ x, ad D.L R x * T = T * ad D.L R x
theorem IsInCentroid.ad (b : IsInCentroid D T) (x : CoordVector D.n R) : ad D.L R (T *ᵥ x) = T * ad D.L R x := mulVec_injective (funext fun z => by
  rw [ad_alt, mulVec_mulVec, b, ← mulVec_mulVec, ad_alt z, mulVec_neg, neg_neg, mulVec_mulVec])
theorem IsInCentroid.comm (a : IsInCentroid D S) (b : IsInCentroid D T) : S * T = T * S := mulVec_injective (funext fun x => ad_inj D.mem (by
  rw [← mulVec_mulVec, ← mulVec_mulVec, a.ad (T *ᵥ x), b.ad (S *ᵥ x), a.ad, ← a (T *ᵥ x), b.ad, mul_assoc, a]))
theorem IsInCentroid.transpose_mul_killing_eq (b : IsInCentroid D T) : Tᵀ * killingFormMatrix D.L R = killingFormMatrix D.L R * T := ext2 fun p q => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec p, vecMul_transpose, killingMatrix_eq_trace_ad_mul_ad, killingMatrix_eq_trace_ad_mul_ad, b.ad, b.ad, ← mul_assoc, b]
theorem IsInCentroid.map (b : IsInCentroid D T) {R' : Type} [Field R'] (φ : R →+* R') : IsInCentroid D (T.map φ) := fun x => by
  have c : ∀ i, (D.L.c i).map (Int.cast : ℤ → R') * T.map φ = T.map φ * (D.L.c i).map (Int.cast : ℤ → R') := fun i => by
    have k : (D.L.c i).map (Int.cast : ℤ → R') = (ShimuraZilberPink.ad D.L R (Pi.single i 1)).map φ := by
      ext p q; simp [ShimuraZilberPink.ad, Pi.single_apply]
    rw [k, ← Matrix.map_mul, b, Matrix.map_mul]
  simp only [ShimuraZilberPink.ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, c]
end

theorem eq_zero_of_trace_mul_adjoint_eq_zero {n : ℕ} {Q m m' : SquareMatrix₁₁ n ℝ} (h : Q.PosDef) (s : mᵀ * Q = Q * m') (t : (m * m').trace = 0) : m = 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := diag_ex h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have it : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have k : (P' * m * P)ᴴ = P' * m' * P := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) Pᵀ * s * P - Pᵀ * mᵀ * P'ᵀ * i' + it * P' * m' * P
  have z : P' * m * P = 0 := trace_mul_conjTranspose_self_eq_zero_iff.1 (by
    rw [k, show P' * m * P * (P' * m' * P) = P' * (m * m') * P by
      linear_combination (norm := noncomm_ring) P' * m * i * m' * P, trace_mul_cycle, i, one_mul, t])
  linear_combination (norm := noncomm_ring) P * z * P' - i * m * P * P' - m * i

variable (h : IsSpanProjector D e)
include h
theorem val (a : u ∈ gp D) (b : CentralisesDomain D (v - u)) : e *ᵥ v = u := sub_eq_zero.1 (dis (fun y hy => by
  rw [show e *ᵥ v - u = v - u - (v - e *ᵥ v) by abel, mulVec_sub, b y hy, (h.2 v).2 y hy, sub_zero]) (sub_mem (h.2 v).1 a))
theorem comm {T : SquareMatrix₁₁ D.n ℝ} (a : ∀ u ∈ gp D, T *ᵥ u ∈ gp D) (b : ∀ v, CentralisesDomain D v → CentralisesDomain D (T *ᵥ v)) : T * e = e * T :=
  mulVec_injective (funext fun v => (mulVec_mulVec _ _ _).symm.trans ((val h (a _ (h.2 v).1) (by
    rw [← mulVec_sub]; exact b _ (h.2 v).2)).symm.trans (mulVec_mulVec v e T)))
theorem ce : IsInCentroid D e := fun Z => comm h (fun _ => ideal Z) fun _ k => k.br Z
theorem sq : e * e = e := mulVec_injective (funext fun v => (mulVec_mulVec v e e).symm.trans
  (val h (h.2 v).1 fun y _ => by rw [sub_self, mulVec_zero]))
theorem alg (nr' : AlgebraicOfEventuallyFixed) (i j : Fin D.n) : IsAlgebraic ℚ (e i j) := by
  have t : Tendsto (fun σ : ℂ ≃+* ℂ => e.map (σ.toRingHom.comp ofRealHom)) nr (𝓝 (e.map ofRealHom)) :=
    tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => tendsto_inf_right (tendsto_iInf' (e p q : ℂ) tendsto_comap)
  refine (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).1 (nr' _ (((((continuous_const (y := 1)).sub
    ((continuous_id.sub (continuous_const (y := e.map ofRealHom))).pow 2)).matrix_det.tendsto _).comp t).eventually_ne
      (show _ ≠ (0 : ℂ) by simp) |>.mono fun σ d => ?_))
  have s : ∀ φ : ℝ →+* ℂ, e.map φ * e.map φ = e.map φ := fun φ => by rw [← Matrix.map_mul, sq h]
  have c := ((ce h).map (σ.toRingHom.comp ofRealHom)).comm ((ce h).map ofRealHom)
  have hA := s (σ.toRingHom.comp ofRealHom)
  have hE := s ofRealHom
  refine congrFun (congrFun (sub_eq_zero.1 (((isUnit_iff_isUnit_det _).2 (Ne.isUnit d)).mul_right_eq_zero.1
    (show (1 - (e.map (σ.toRingHom.comp ofRealHom) - e.map ofRealHom) ^ 2) *
      (e.map (σ.toRingHom.comp ofRealHom) - e.map ofRealHom) = 0 from ?_))) i) j
  generalize e.map (σ.toRingHom.comp ofRealHom) = A at c hA ⊢
  generalize e.map ofRealHom = E at c hE ⊢
  linear_combination (norm := noncomm_ring) c - hA * A - hA + hA * E + hA * E - A * c - A * hE + E * hA - hE * A - hE * A -
    E * c + hE * E + hE
theorem ra {g : SquareMatrix₁₁ D.n ℝ} (a : Analysis₂.IsRealDomainAutomorphism D g) : g * e = e * g := by
  have i := mul_nonsing_inv g a.1.1
  refine comm h (fun u k => (Submodule.span_le (p := (gp D).comap g.mulVecLin)).2
    (fun y hy => Submodule.subset_span (a.2 y hy)) k) fun v k y hy => ?_
  have := PreservesBracket₂.br a.1.2 (g⁻¹ *ᵥ y) v
  rwa [k _ (keep (PreservesBracket₂.inv a.1.2 i) (mul_eq_one_comm.1 i) (a.2 _ hy) (by
    rwa [mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec]) hy), mulVec_zero, mulVec_mulVec y, i, one_mulVec, eq_comm] at this
theorem tight {U : RationalSubspace₃ D.n} (t : D.Tight U D.y₀) {x : CoordVector D.n ℚ} (m : x ∈ U) (z : e *ᵥ cq x = 0) : x = 0 := by
  have k : ∀ c, killingFormMatrix D.L ℝ *ᵥ cq c = cq (killingFormMatrix D.L ℚ *ᵥ c) := fun c => funext fun i => by simp [cq, killingFormMatrix, mulVec, dotProduct]
  have cx : CentralisesDomain D (cq x) := fun y hy => by simpa only [z, sub_zero] using (h.2 (cq x)).2 y hy
  let V : RationalSubspace₃ D.n :=
    { carrier := {a | ∀ c, CentralisesDomain D (cq c) → a ⬝ᵥ killingFormMatrix D.L ℚ *ᵥ c = 0}
      add_mem' := fun a b c p => by rw [add_dotProduct, a c p, b c p, add_zero]
      zero_mem' := fun c _ => zero_dotProduct _
      smul_mem' := fun r a b c p => by rw [smul_dotProduct, b c p, smul_zero] }
  have := t.2 V (fun a _ b q c p => by rw [killingForm_invariant, q _ (by rw [← ad_cq_mulVec_cq]; exact p.br _), neg_zero]) (by
    rintro _ ⟨-, w, rfl⟩
    refine mem_realSpan_iff.2 fun φ c p => ?_
    have := congrArg φ (killingForm_invariant (L := D.L) D.y₀ w (cq c))
    rw [p _ y0X, mulVec_zero, dotProduct_zero, neg_zero, map_zero, k, dotProduct, map_sum] at this
    exact (Finset.sum_congr rfl fun i _ => by
      rw [cq, mul_comm _ (_ : ℝ), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]; rfl).trans this) m x cx
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun (cx.zero (by
    rw [k]; simpa [cq, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) this)) i)
theorem nd {a : SquareMatrix₁₁ D.n ℝ} (m : a ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X))
    (t : ∀ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (e * a * b).trace = 0) : e * a = 0 := by
  obtain ⟨b, p, q⟩ : ∃ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), aᵀ * qf D.L D.y₀ = qf D.L D.y₀ * b := by
    clear t
    induction m using Algebra.adjoin_induction with
    | mem _ m =>
      obtain ⟨y, hy, rfl⟩ := m
      refine ⟨-ad D.L ℝ (tht D.L D.y₀ *ᵥ y), neg_mem ((Submodule.span_le (p := (Subalgebra.toSubmodule
        (Algebra.adjoin ℝ (ad D.L ℝ '' D.X))).comap (adL D.L ℝ))).2 (fun y hy => Algebra.subset_adjoin ⟨y, hy, rfl⟩) ?_), ?_⟩
      · rw [tht, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
        exact add_mem (Submodule.subset_span hy) (Submodule.smul_mem _ _ (ideal' _ (Submodule.subset_span y0X)))
      · rw [qf, neg_mul_neg, mul_assoc, Hm_involution D.mem.1, tt D.mem, mul_neg, ← mul_assoc, transpose_ad_mul_killingMatrix, neg_mul, neg_neg, mul_assoc]
    | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add _ _ _ _ p q => exact p.elim fun b p => q.elim fun c q => ⟨b + c, add_mem p.1 q.1, by
        rw [transpose_add, add_mul, mul_add, p.2, q.2]⟩
    | mul _ _ _ _ p q => exact p.elim fun b p => q.elim fun c q => ⟨c * b, mul_mem q.1 p.1, by
        rw [transpose_mul, mul_assoc, p.2, ← mul_assoc, q.2, mul_assoc]⟩
  refine eq_zero_of_trace_mul_adjoint_eq_zero (m' := b * e) (cartanForm_posDef D.mem) ?_ ?_
  · rw [transpose_mul, mul_assoc, ← mul_assoc _ b, ← q, mul_assoc, qf, mul_neg, ← mul_assoc eᵀ, (ce h).transpose_mul_killing_eq, neg_mul, mul_assoc,
      mul_assoc, tht, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, (Commute.pow_left (ce h _) 2).eq]
  · rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, sq h, t b p]
omit h
theorem ep (nr' : AlgebraicOfEventuallyFixed) : ExistsSpanProjector := fun D => (ex D).imp fun _ h =>
  ⟨h, alg h nr', fun _ => ra h, fun _ t _ => ⟨fun _ => tight h t, fun _ => nd h⟩⟩

end ShimuraZilberPink.CanonicalModels.DomainSpanProjector
