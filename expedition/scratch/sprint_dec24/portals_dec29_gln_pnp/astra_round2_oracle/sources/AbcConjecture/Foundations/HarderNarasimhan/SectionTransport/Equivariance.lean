module

public import AbcConjecture.Foundations.HarderNarasimhan.SectionTransport.LocalLattices

@[expose] public section

open Polynomial TensorProduct Matrix
noncomputable section
namespace AbcFoundations.JetTheory.SectionTransport
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W] {m : ℕ}

def HasLocalRingEntries (s : OnePoint K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop := ∀ i j, g i j ∈ O s
abbrev cst (g : SpecialLinearGroup (Fin 2) K) : SpecialLinearGroup (Fin 2) (RatFunc K) :=
  SpecialLinearGroup.map (algebraMap K (RatFunc K)) g
def uniU (c : K) (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (uni c ^ n) (pow_ne_zero n (uni_ne_zero c))
def XPowUnit (K : Type) [Field K] (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (RatFunc.X ^ n) (pow_ne_zero n RatFunc.X_ne_zero)

structure Carries {k : ℕ} (b : Fin k → K) (κ : Fin k → SpecialLinearGroup (Fin 2) K) (n : Fin k → ℕ) (G : ℕ)
    (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop where
  node : ∀ v, ∃ r, HasLocalRingEntries (b v : OnePoint K) r ∧ g = cst (κ v) * diagonalSL2 (uniU (b v) (n v)) * r
  off : ∀ s : K, (∀ v, s ≠ b v) → HasLocalRingEntries (s : OnePoint K) g
  infty : ∃ r, HasLocalRingEntries OnePoint.infty r ∧ g = r * diagonalSL2 (XPowUnit K G)

structure Rep (K W : Type) [Field K] [AddCommGroup W] [Module K W] (m : ℕ) extends PolyRep K W m where
  idem : ∀ i, π i * π i = π i
  orth : ∀ i j, i ≠ j → π i * π j = 0
  out : ∀ i ∉ Finset.Ico (-(m : ℤ)) m, π i = 0
  V_deg : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ
  ϱ_cst : ∀ g, (ϱ (cst g)).1 = (ρ g).1.baseChange (RatFunc K)
  ϱ_upper : ∀ β, (ϱ (upperM β)).1 = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • (V l).baseChange (RatFunc K)
  ϱ_diag : ∀ t : (RatFunc K)ˣ, (ϱ (diagonalSL2 t)).1 =
    ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (t : RatFunc K) ^ (-2 * i - 1) • (π i).baseChange (RatFunc K)
  ϱ_loc : ∀ s g, HasLocalRingEntries s g → ∀ S, toPolyRep.Stable S → ∀ w ∈ locAt s S, (ϱ g).1 w ∈ locAt s S
  ϱ_val : ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀ : SpecialLinearGroup (Fin 2) K),
    (∀ i j, RegAt (c : OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
    ∀ w x, HasVal c w x → HasVal c ((ϱ g).1 w) ((ρ g₀).1 x)

namespace Rep
variable (R : Rep K W m)
abbrev πF (i : ℤ) : Module.End (RatFunc K) (RatFunc K ⊗[K] W) := (R.π i).baseChange (RatFunc K)

theorem ϱ_mul (g g' : SpecialLinearGroup (Fin 2) (RatFunc K)) (w) :
    (R.ϱ (g * g')).1 w = (R.ϱ g).1 ((R.ϱ g').1 w) := by rw [map_mul]; rfl
theorem stable_top : R.toPolyRep.Stable ⊤ := fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
theorem πF_πF (i j : ℤ) (w) : R.πF i (R.πF j w) = if i = j then R.πF j w else 0 := by
  rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul]
  split_ifs with h
  · rw [h, R.idem]
  · simp [R.orth i j h]

theorem diag_cell (t : (RatFunc K)ˣ) {i : ℤ} {w} (h : R.πF i w = w) :
    (R.ϱ (diagonalSL2 t)).1 w = (t : RatFunc K) ^ (-2 * i - 1) • w := by
  by_cases hi : i ∈ Finset.Ico (-(m : ℤ)) m
  · rw [R.ϱ_diag, LinearMap.sum_apply, Finset.sum_eq_single_of_mem i hi, LinearMap.smul_apply, h]
    intro j _ hj
    rw [← h, LinearMap.smul_apply, R.πF_πF, ite_eq_right hj, smul_zero]
  · obtain rfl : w = 0 := by rw [← h, πF, R.out i hi]; simp
    simp

variable {R}
theorem mem_Lam_of_reg {c : K} {z : ℤ → Submodule K W} (hz : ∀ a, R.toPolyRep.Stable (z a)) {g}
    (hg : HasLocalRingEntries (c : OnePoint K) g) {w} (hw : w ∈ Lam c z) : (R.ϱ g).1 w ∈ Lam c z :=
  map_mem_of_Lam _ _ (fun a _ hr _ hx => smul_mem_Lam a (R.ϱ_loc _ g hg _ (hz a) _ (tmul_mem_locAt hr hx))) hw

theorem mem_Lam_of_node {c : K} {z z' : ℤ → Submodule K W} {κ : SpecialLinearGroup (Fin 2) K} {n : ℕ}
    (hz : ∀ a i, ∀ x ∈ z a, (R.ρ κ).1 (R.π i x) ∈ z' (a + n * (2 * i + 1))) {w} (hw : w ∈ Lam c z) :
    (R.ϱ (cst κ * diagonalSL2 (uniU c n))).1 w ∈ Lam c z' := by
  refine map_mem_of_Lam _ _ (fun a r hr x hx => ?_) hw
  rw [R.ϱ_mul, R.ϱ_diag, R.ϱ_cst, LinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  have e : uni c ^ (-a) * ((uniU c n : (RatFunc K)ˣ) : RatFunc K) ^ (-2 * i - 1) =
      uni c ^ (-(a + n * (2 * i + 1))) := by
    rw [uniU, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (uni_ne_zero c)]
    congr 1; ring
  rw [LinearMap.smul_apply, map_smul, smul_smul, e, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
  exact tmul_mem_Lam _ hr (hz a i x hx)

variable {k : ℕ} {b : Fin k → K} {κ : Fin k → SpecialLinearGroup (Fin 2) K} {n : Fin k → ℕ} {G : ℕ}
  {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {z z' : Fin k → ℤ → Submodule K W}

theorem sec_carry (hg : Carries b κ n G g) (hs : ∀ v a, R.toPolyRep.Stable (z v a))
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) {c i : ℤ} {w}
    (hw : Sec b z c w) (hi : R.πF i w = w) : Sec b z' (c + G * (2 * i + 1)) ((R.ϱ g).1 w) := by
  refine ⟨fun v => ?_, fun s h => R.ϱ_loc _ g (hg.off s h) _ R.stable_top _ (hw.off s h), ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hg.node v
    rw [R.ϱ_mul]
    exact mem_Lam_of_node (hz v) (mem_Lam_of_reg (hs v) hr (hw.node v))
  · obtain ⟨r, hr, rfl⟩ := hg.infty
    have e : (RatFunc.X : RatFunc K) ^ (c + G * (2 * i + 1)) * ((XPowUnit K G : (RatFunc K)ˣ) : RatFunc K) ^ (-2 * i - 1) =
        RatFunc.X ^ c := by
      rw [XPowUnit, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ RatFunc.X_ne_zero]
      congr 1; ring
    rw [R.ϱ_mul, R.diag_cell _ hi, ← map_smul, smul_smul, e]
    exact R.ϱ_loc _ r hr _ R.stable_top _ hw.infty

variable (R b z) in
def genCell (G : ℕ) (c : ℤ) : Submodule (RatFunc K) (RatFunc K ⊗[K] W) :=
  Submodule.span (RatFunc K) {w | ∃ i : ℤ, Sec b z (c - G * (2 * i + 1)) w ∧ R.πF i w = w}

theorem πF_mem_genCell (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    R.πF i w ∈ R.genCell b z G (c + G * (2 * i + 1)) := by
  refine (Submodule.span_le (p := (R.genCell b z G _).comap (R.πF i))).2 (fun w hw => ?_) hw
  refine Submodule.subset_span ⟨i, ?_, by rw [R.πF_πF, ite_eq_left rfl]⟩
  rw [add_sub_cancel_right]
  exact Sec.baseChange hw _ fun v a => hπ v a i

theorem borel_mem_genCell (hs : ∀ v a, R.toPolyRep.Stable (z v a)) (t : (RatFunc K)ˣ) (β : RatFunc K) {c : ℤ} {w}
    (hw : w ∈ R.genCell b z G c) : (R.ϱ (diagonalSL2 t * upperM β)).1 w ∈ R.genCell b z G c := by
  have hV (l : ℕ) : ∀ w ∈ R.genCell b z G c, (R.V l).baseChange (RatFunc K) w ∈ R.genCell b z G c := by
    refine (Submodule.span_le (p := (R.genCell b z G c).comap _)).2 ?_
    rintro w ⟨i, hw, hi⟩
    refine Submodule.subset_span ⟨i + l, (hw.baseChange _ fun v a => (hs v a l).2).anti ?_, ?_⟩
    · have : (0 : ℤ) ≤ G * l := by positivity
      linarith
    · rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul, R.V_deg, LinearMap.baseChange_mul,
        Module.End.mul_apply, hi]
  have hd : ∀ w ∈ R.genCell b z G c, (R.ϱ (diagonalSL2 t)).1 w ∈ R.genCell b z G c := by
    refine (Submodule.span_le (p := (R.genCell b z G c).comap _)).2 ?_
    rintro w ⟨i, hw, hi⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, R.diag_cell t hi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hw, hi⟩)
  rw [R.ϱ_mul, R.ϱ_upper, LinearMap.sum_apply]
  exact hd _ (sum_mem fun l _ => Submodule.smul_mem _ _ (hV l w hw))

theorem gen_carry (hg : Carries b κ n G g) (hs : ∀ v a, R.toPolyRep.Stable (z v a))
    (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a)
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) (t : (RatFunc K)ˣ)
    (β : RatFunc K) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    (R.ϱ (g * (diagonalSL2 t * upperM β))).1 (R.πF i w) ∈ gen b z' (c + G * (2 * i + 1)) := by
  rw [R.ϱ_mul]
  refine (Submodule.span_le (p := (gen b z' _).comap (R.ϱ g).1)).2 ?_
    (borel_mem_genCell hs t β (πF_mem_genCell (G := G) hπ i hw))
  rintro u ⟨j, hu, hj⟩
  have := sec_carry hg hs hz hu hj
  rw [sub_add_cancel] at this
  exact Submodule.subset_span this
end Rep

end AbcFoundations.JetTheory.SectionTransport
