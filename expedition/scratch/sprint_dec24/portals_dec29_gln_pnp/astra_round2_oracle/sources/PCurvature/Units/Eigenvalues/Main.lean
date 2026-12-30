import PCurvature.Frobenius.Kronecker.TensorSpectrum
import PCurvature.Frobenius.Overconvergent.Iterates
import PCurvature.Units.Borel.Main
import PCurvature.Units.Eigenvalues.DualBasis
import PCurvature.Units.Eigenvalues.OverconvergentOrbit
import PCurvature.Units.Automata.Main

noncomputable section
namespace PCurvatureTheory.Diag.Eigen
open Trace.Padic PowerSeries Matrix Frob
open scoped Polynomial Kronecker
variable {p n : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {T : Sys ℤ_[p] ι} {α a b : ℂ_[p]}

variable (p) in
def away : Submonoid ℂ_[p] where
  carrier := {z | ∃ k : ℕ, IsIntegral ℤ ((p : ℂ_[p]) ^ k * z)}
  one_mem' := ⟨0, by simpa using isIntegral_one⟩
  mul_mem' := fun ⟨k, hk⟩ ⟨l, hl⟩ => ⟨k + l, by rw [pow_add, mul_mul_mul_comm]; exact hk.mul hl⟩

theorem mem_transpose {A : Matrix ι ι ℂ_[p]} (h : a ∈ spectrum ℂ_[p] A) : a ∈ spectrum ℂ_[p] Aᵀ := by
  rwa [mem_spectrum_iff_isRoot_charpoly, charpoly_transpose, ← mem_spectrum_iff_isRoot_charpoly]

theorem mem_roots {A : Matrix ι ι ℂ_[p]} : a ∈ A.charpoly.roots ↔ a ∈ spectrum ℂ_[p] A := by
  rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.mem_roots A.charpoly_monic.ne_zero]

theorem div_mem {K : Type} [Field K] {S : Submonoid K} {s t : Multiset K} (e : s.card = t.card) (h : ∀ a ∈ s, ∀ b ∈ t, a / b ∈ S)
    (d : t.prod / s.prod ∈ S) (ne : t.prod / s.prod ≠ 0) {a b : K} (ha : a ∈ s) (hb : b ∈ s) : a / b ∈ S := by
  obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.1 (e ▸ Multiset.card_pos_iff_exists_mem.2 ⟨b, hb⟩)
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hb
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hc
  have key {s t} (r : Multiset.Rel (fun a b => a / b ∈ S) s t) : s.prod / t.prod ∈ S := by
    induction r with
    | zero => simp
    | cons h _ ih => simpa [mul_div_mul_comm] using S.mul_mem h ih
  convert S.mul_mem (S.mul_mem (h a ha c hc) d) (key (s := s) (t := t) (Multiset.rel_of_forall
    (fun a b ha hb => h a (Multiset.mem_cons_of_mem ha) b (Multiset.mem_cons_of_mem hb)) (by simpa using e))) using 1
  obtain ⟨⟨_, _⟩, _, _⟩ := by simpa only [Multiset.prod_cons, div_ne_zero_iff, mul_ne_zero_iff] using ne
  simp only [Multiset.prod_cons]
  field_simp

variable (hn : 0 < n) (hα : α ∈ T.points n)
include hn hα

theorem mem_away {e : κ → ℤ_[p]⟦X⟧} {G : Matrix κ κ ℤ_[p]⟦X⟧} (hG : ∀ i j, Overconvergent T.q (G i j))
    (geo : ∀ i, GeoSeries ((e i).map incl)) (he : ∀ i, e i = ∑ j, G i j * (e j).expand (p ^ n) (NeZero.ne _)) (free : Free e)
    (hb : b ∈ spectrum ℂ_[p] (G.map (value T.q α))) (h1 : ‖b‖ = 1) : b ∈ away p := by
  have ins := Sys.inside hn hα
  have hu : ‖(T.q.map incl).eval α‖ = 1 := by simpa using ins.norm
  obtain ⟨v, v0, hv⟩ := Kron.mem_spectrum.1 (mem_transpose hb)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 v0
  have : Nonempty κ := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (‖v ·‖)
  have vi : v i ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 hj).trans_le (hi j))
  have st := (stable T.unit).pow hn
  obtain ⟨ε, hε, c, orbit⟩ := exists_orbit st ins.le hu hα.1 (e := fun i => (e i).map incl) (v := (v i)⁻¹ • v) (β := b)
    (fun i j => isOver (hG i j)) (fun _ _ => bd_map _)
    (fun i => by simpa [Trace.stretch_eq_expand (NeZero.ne (p ^ n)), map_expand] using congrArg (PowerSeries.map incl) (he i))
    (fun j => by simpa using inv_mul_le_one_of_le₀ (hi j) (norm_nonneg _)) fun j => by
      simpa [mulVec, dotProduct, Finset.mul_sum, ← value_eq T.unit (hG _ _) ins.le ins.norm, mul_assoc, mul_comm, mul_left_comm]
        using congrArg ((v i)⁻¹ * · j) hv
  refine Geo.integral (f := fun N => coeff N (∑ j, C (((v i)⁻¹ • v) j) * (e j).map incl)) ?_ hn hα.1 h1 fun δ hδ => ?_
  · refine Finset.sum_induction _ GeoSeries (fun _ _ => Automatic.add) (Automatic.const 0) fun j _ => ?_
    simp only [GeoSeries, coeff_C_mul]
    exact (Automatic.const _).mul (geo j)
  · obtain ⟨W, d, hd⟩ := free.exists_sum st.1 ins.le hu hε hδ c i
    refine ⟨.range W, d, fun m => ?_⟩
    obtain ⟨u, -, wu, vu, eu⟩ := orbit m
    have := hd u wu
    rw [← eu, vu, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ vi, mul_one] at this
    simpa only [coeff_psi_pow hα.1] using this

theorem value_const {M : Matrix ι ι ℤ_[p]⟦X⟧} (h : ∀ i j, Overconvergent T.q (M i j)) :
    (M.map (C.comp constantCoeff)).map (value T.q α) = M.map (value T.q 0) := by
  ext i j
  simpa [value_at_zero T.unit (h i j)] using (Sys.inside hn hα).value_coe (.C (M i j).constantCoeff)

variable (Φ : Crystal T)

omit hn hα in
theorem horizontal : Φ.iter n * Φ.Y.map (expand (p ^ n) (NeZero.ne _)) = Φ.Y * (Φ.iter n).map (C.comp constantCoeff) := by
  rw [Φ.horizontal_iter, ← Φ.constantCoeff_iter]; rfl

theorem relative_mem (geo : ∀ i j, GeoSeries ((Φ.Y i j).map incl)) (ha : a ∈ spectrum ℂ_[p] (Φ.frob n α))
    (hb : b ∈ spectrum ℂ_[p] (Φ.frob n 0)) : a / b ∈ away p := by
  have ins := Sys.inside hn hα
  have zero := inside_zero T.unit
  have eq : Φ.Y = Φ.iter n * (Φ.Y.map (expand (p ^ n) (NeZero.ne _)) * (Φ.iterInv n).map (C.comp constantCoeff)) := by
    rw [← mul_assoc, horizontal, mul_assoc, ← Matrix.map_mul, Φ.iter_mul_iterInv]; simp
  refine mem_away hn hα (e := fun x : ι × ι => Φ.Y x.1 x.2) (G := Φ.iter n ⊗ₖ ((Φ.iterInv n).map (C.comp constantCoeff))ᵀ)
    (fun _ _ => (Φ.overconvergent_iter n _ _).mul (.C _)) (fun _ => geo _ _) (fun x => ?_) (fun h d x => ?_) ?_ ?_
  · refine (congrFun₂ eq x.1 x.2).trans ?_
    simp [mul_apply, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc, mul_comm (C _)]
  · rw [Fintype.sum_prod_type] at d
    exact map_natCast (Polynomial.coeToPowerSeries.ringHom (R := ℤ_[p])) p ▸ map_dvd _ (Φ.independent (.of fun i j => h (i, j)) d x.1 x.2)
  · convert Kron.mem_spectrum_kronecker.2 ⟨a, ha, b⁻¹,
      mem_transpose ((Kron.mem_spectrum_inv (Φ.isUnit_frob zero n)).2 (by simpa using hb)), (div_eq_mul_inv a b).symm⟩ using 2
    rw [Φ.inv_frob zero, ← value_const hn hα (Φ.overconvergent_iterInv n), Φ.frob_eq ins]
    ext x y
    exact ins.value_mul (Φ.overconvergent_iter n _ _) (.C _)
  · simp [Φ.norm_spectrum ins ha, Φ.norm_spectrum zero hb]

theorem norm_det : ‖(Φ.frob n α).det‖ = 1 := by
  rw [det_eq_prod_roots_charpoly]
  exact Multiset.prod_induction (‖·‖ = 1) _ (fun _ _ h h' => by simp [h, h']) norm_one fun _ h =>
    Φ.norm_spectrum (Sys.inside hn hα) (mem_roots.1 h)

theorem det_mem (geo : GeoSeries (Φ.Y⁻¹.det.map incl)) : (Φ.frob n 0).det / (Φ.frob n α).det ∈ away p := by
  have ins := Sys.inside hn hα
  have one := Φ.Y.det_nonsing_inv_mul_det (isUnit_iff_constantCoeff.2 (by simp [RingHom.map_det, Φ.initial]))
  have o := Φ.overconvergent_iterInv n
  have o' (i j) : Overconvergent T.q ((Φ.iter n).map (C.comp constantCoeff) i j) := .C _
  refine mem_away hn hα (κ := Unit) (G := .of fun _ _ => ((Φ.iter n).map (C.comp constantCoeff)).det * (Φ.iterInv n).det)
    (fun _ _ => .mul (.det o') (.det o)) (fun _ => geo) (fun _ => ?_) (fun h d _ => ?_) ?_ ?_
  · have e1 := congrArg det (horizontal (n := n) Φ)
    have e2 := congrArg det (Φ.iter_mul_iterInv n)
    have e3 := congrArg (expand (p ^ n) (NeZero.ne _)) one
    have e4 := (expand (p ^ n) (NeZero.ne _)).map_det Φ.Y
    simp only [det_mul, det_one, map_mul, map_one, AlgHom.mapMatrix_apply, Fintype.sum_unique, of_apply] at e1 e2 e3 e4 ⊢
    grind only
  · rwa [Fintype.sum_unique, (IsUnit.of_mul_eq_one _ one).dvd_mul_right] at d
  · refine Kron.mem_spectrum.2 ⟨1, one_ne_zero, funext fun _ => ?_⟩
    simp only [mulVec, dotProduct, map_apply, of_apply]
    rw [ins.value_mul (.det o') (.det o), ins.value_det o, ins.value_det o', value_const hn hα (Φ.overconvergent_iter n),
      ← Φ.inv_frob ins, ← Φ.frob_eq (inside_zero T.unit)]
    simp [div_eq_mul_inv]
  · simp [norm_det hn hα, norm_det hn (T.zero_mem_points n)]

theorem ratio_mem (geo : ∀ i j, GeoSeries ((Φ.Y i j).map incl)) (inv : GeoSeries (Φ.Y⁻¹.det.map incl))
    (ha : a ∈ spectrum ℂ_[p] (Φ.frob n α)) (hb : b ∈ spectrum ℂ_[p] (Φ.frob n α)) : a / b ∈ away p := by
  refine div_mem (t := (Φ.frob n 0).charpoly.roots) (by simp [IsAlgClosed.card_roots_eq_natDegree])
    (fun a ha b hb => relative_mem hn hα Φ geo (mem_roots.1 ha) (mem_roots.1 hb)) ?_ ?_ (mem_roots.2 ha) (mem_roots.2 hb) <;>
    simp only [← det_eq_prod_roots_charpoly]
  · exact det_mem hn hα Φ inv
  · exact norm_ne_zero_iff.1 (by simp [norm_det hn hα, norm_det hn (T.zero_mem_points n)])

end PCurvatureTheory.Diag.Eigen
