module

public import AbcConjecture.Foundations.JetTheory.GradedPoints.Member

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.GradedPoints
open HCone Hadamard FiniteLengthSystem Submodule

section TwoFrames
variable {K : Type} [Field K] {N : FiniteLengthSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem stepSum_ite (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K) (x y : ι → N.F) (α : ι → ℝ) :
    stepSum t (fun i => if c i then x i else y i) α =
      stepSum (fun k i => if c i then t k i else 0) x α ⊔ stepSum (fun k i => if c i then 0 else t k i) y α := by
  have zero : ∀ U : N.Sub Unit, PP.Sub.col (fun _ : κ => (0 : K)) U = ⊥ := fun U => PP.Sub.map_zero_matrix U
  simp only [stepSum, ← iSup_sup_eq]
  refine iSup_congr fun i => ?_
  by_cases hc : c i <;> simp [hc, zero]

theorem length_stepSum_move (ψ : N.toPP.Hom N.toPP)
    (hψ : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), lg (M := N) (ψ.app ι S) = lg S) {a b : N.F} (o : Fil.Opp a b)
    (ha : mapFiltration₂ ψ (hψ Unit) a = a) {x y x' y' : ι → N.F} (hx : ∀ i, mapFiltration₂ ψ (hψ Unit) (x i) = x' i)
    (hy : ∀ i, mapFiltration₂ ψ (hψ Unit) (y i) = y' i) (k : ∀ i, Fil.Keeps a b (x i) ∧ Fil.Keeps a b (y i))
    (k' : ∀ i, Fil.Keeps a b (x' i) ∧ Fil.Keeps a b (y' i)) (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K)
    (α : ι → ℝ) : lg (stepSum t (fun i => if c i then x' i else y' i ⊞₂ b) α) =
      lg (stepSum t (fun i => if c i then x i else y i ⊞₂ b) α) := by
  have o' : Fil.Opp a (mapFiltration₂ ψ (hψ Unit) b) := by simpa only [ha] using (mapFiltration_opp_iff ψ (hψ Unit)).2 o
  have moved : ∀ {z}, Fil.Keeps a b z → Fil.Keeps a (mapFiltration₂ ψ (hψ Unit) b) (mapFiltration₂ ψ (hψ Unit) z) := fun hz => by
    simpa only [ha] using FiniteLengthSystem.mapFiltration_keeps ψ (hψ Unit) o hz
  rw [← hψ κ (stepSum t (fun i => if c i then x i else y i ⊞₂ b) α), app_stepSum ψ (hψ Unit)]
  simp only [apply_ite (mapFiltration₂ ψ (hψ Unit)), FiniteLengthSystem.mapFiltration_box, hx, hy, stepSum_ite]
  exact two_gradings o o' x' y' (fun i => ⟨(k' i).1, hx i ▸ moved (k i).1⟩) (fun i => ⟨(k' i).2, hy i ▸ moved (k i).2⟩)
    _ _ α α
end TwoFrames

variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ}

theorem in_mono {R : Type} [CommRing R] {g : FinitaryGLRing R} {d d' : ℕ} (h : FinitaryGLRing.MemFiniteLevel g d) (hd : d ≤ d') : FinitaryGLRing.MemFiniteLevel g d' := by
  refine ⟨fun i hi => h.1 i (hd.trans hi), fun i hi => ?_⟩
  rcases lt_or_ge i d with hlt | hge
  · exact (h.2 i hlt).trans (Finset.range_mono hd)
  · rw [h.1 i hge]
    exact Finsupp.support_single_subset.trans (by simpa using hi)
theorem map_Ad_le {g : FinitaryGLRing (ZMod p)} {d : ℕ} (h : FinitaryGLRing.MemFiniteLevel g d) : (SubspaceAtIndex p d).map g.1.toLinearMap ≤ SubspaceAtIndex p d := by
  nth_rw 1 [SubspaceAtIndex]
  rw [Finsupp.supported_eq_span_single, map_span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact mem_Ad.2 (h.2 i (by simpa using hi))
theorem map_Ad {g : FinitaryGLRing (ZMod p)} {d : ℕ} (h : FinitaryGLRing.MemFiniteLevel g d) (h' : FinitaryGLRing.MemFiniteLevel g⁻¹ d) :
    (SubspaceAtIndex p d).map g.1.toLinearMap = SubspaceAtIndex p d :=
  le_antisymm (map_Ad_le h) fun v hv => ⟨_, map_Ad_le h' (mem_map_of_mem hv), g.1.apply_symm_apply v⟩

theorem plane_eq (d d' : Vec p) :
    span (ZMod p) {d + d'} ⊔ span (ZMod p) {d'} = span (ZMod p) {d} ⊔ span (ZMod p) {d'} := by
  have right : ∀ v : Vec p, d' ∈ span (ZMod p) {v} ⊔ span (ZMod p) {d'} := fun _ =>
    mem_sup_right (mem_span_singleton_self _)
  have left : ∀ v : Vec p, v ∈ span (ZMod p) {v} ⊔ span (ZMod p) {d'} := fun _ =>
    mem_sup_left (mem_span_singleton_self _)
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [span_singleton_le_iff_mem]
  · exact add_mem (left d) (right d)
  · simpa using sub_mem (left (d + d')) (right (d + d'))

def Tag.sub (d₀ : ℕ) : Tag p → Submodule (ZMod p) (Vec p)
  | .inl d => span (ZMod p) {d}
  | .inr φ => LinearMap.ker φ.1 ⊓ SubspaceAtIndex p d₀
def Tag.Below (d₀ : ℕ) : Tag p → Prop
  | .inl d => d ∈ SubspaceAtIndex p d₀
  | .inr φ => ∀ i, d₀ ≤ i → φ.1 (Finsupp.single i 1) = 0
theorem Tag.eventually_below : ∀ τ : Tag p, ∀ᶠ d₀ in atTop, τ.Below d₀
  | .inl d => eventually_mem_Ad d
  | .inr φ => eventually_forall_ge_atTop.2 φ.2.2
theorem Tag.Below.sub_le {d₀ : ℕ} : ∀ {τ : Tag p}, τ.Below d₀ → τ.sub d₀ ≤ SubspaceAtIndex p d₀
  | .inl _, h => (span_singleton_le_iff_mem _ _).2 h
  | .inr _, _ => inf_le_right
theorem Tag.sub_move {d₀ : ℕ} {g : FinitaryGL p} (hg : (SubspaceAtIndex p d₀).map g.1.toLinearMap = SubspaceAtIndex p d₀) :
    ∀ τ : Tag p, (τ.move g).sub d₀ = (τ.sub d₀).map g.1.toLinearMap
  | .inl d => by simp [Tag.move, Tag.sub, map_span]
  | .inr φ => by
    rw [Tag.move, Tag.sub, Tag.sub, map_inf _ g.1.injective, hg, LinearMap.ker_comp, map_equiv_eq_comap_symm]

variable {G : UniformVariablePoint W j} (T : GrTower (finitaryGLAction W j) (StandardFrameSum G)) [W.IsDense] {D : Digits W} {η l : ℝ} (h : Par p η l)
  (hG : Good D η l j G)
include h hG

theorem b_move {d₀ : ℕ} {g : FinitaryGLZModPow p j} (hg : FinitaryGLRing.MemFiniteLevel g d₀) {g' : Vec p ≃ₗ[ZMod p] Vec p}
    (lift : ∀ a, g' (reduceVecModP a) = reduceVecModP (g.1 a)) {Bs Bs' : Submodule (ZMod p) (Vec p)} (hB : Bs ≤ SubspaceAtIndex p d₀)
    (hB' : Bs' ≤ SubspaceAtIndex p d₀) (e : Bs' = Bs.map g'.toLinearMap) :
    T.b.fil g (centeredGradedPoint T Bs) = centeredGradedPoint T Bs' ∧ T.b.fil g (gz T d₀ Bs) = gz T d₀ Bs' := by
  have move : ∀ d, d₀ ≤ d → (finitaryGLAction W j).fil g (zB G Bs d) = zB G Bs' d := fun d hd => by
    rw [finitaryGLAction_fil]
    refine rho_smul_subspacePoint h hG (hB.trans (Ad_mono hd)) (in_mono hg hd) fun a => ?_
    rw [← lift, e, mem_map_equiv, g'.symm_apply_apply]
  refine ⟨?_, by rw [gz, T.b_fil, move d₀ le_rfl, gz]⟩
  rw [centeredGradedPoint, T.b_low g _ (adm_subspacePoint h hG hB), centeredGradedPoint,
    T.low_congr (adm_subspacePoint h hG hB') ((eventually_ge_atTop d₀).mono fun d hd => (move d hd).symm)]

theorem point_eq {d₀ : ℕ} : ∀ {τ : Tag p}, τ.Below d₀ →
    Sum.elim (fun d => centeredGradedPoint T (span (ZMod p) {d})) (fun φ => T.gr.fil (yH D η l G φ.1)) τ =
      if τ.isLeft then centeredGradedPoint T (τ.sub d₀) else gz T d₀ (τ.sub d₀) ⊞₂ negFrameLevel T D η l d₀
  | .inl _, _ => rfl
  | .inr φ, hφ => gr_hyperplanePoint_eq T h hG φ.2 hφ

theorem valueInv : ValueInv (Sum.elim (fun d => centeredGradedPoint T (span (ZMod p) {d})) fun φ => T.gr.fil (yH D η l G φ.1))
    (Tag.move (p := p)) := by
  intro g ι κ _ _ t a α
  let g₀ : FinitaryGLRing (ZMod p) := ⟨g.1, g.2⟩
  obtain ⟨d₀, ⟨in₁, in₂⟩, below⟩ := (((FinitaryGLRing.eventually_in g₀).and (FinitaryGLRing.eventually_in g₀⁻¹)).and
    (eventually_all.2 fun i => (Tag.eventually_below (a i)).and (Tag.eventually_below (Tag.move g (a i))))).exists
  obtain ⟨bar, -, hbar, lift⟩ := exists_finitaryGL_reduction (p := p) (n := j)
  obtain ⟨g₁, e, hg₁⟩ := lift g₀ d₀ in₁
  have lift₁ : ∀ v, g.1 (reduceVecModP v) = reduceVecModP (g₁.1 v) := fun v => by rw [← hbar, e]
  have mapA : (SubspaceAtIndex p d₀).map g.1.toLinearMap = SubspaceAtIndex p d₀ := map_Ad in₁ in₂
  have move := fun i => b_move T h hG hg₁ lift₁ (below i).1.sub_le (below i).2.sub_le (Tag.sub_move mapA (a i))
  have left : ∀ τ : Tag p, (τ.move g).isLeft = τ.isLeft := by rintro (_ | _) <;> rfl
  simp only [fun i => point_eq T h hG (below i).1, fun i => point_eq T h hG (below i).2, left]
  exact length_stepSum_move (T.b.hom g₁) (T.b.lg g₁) (opp_negFrameLevel T h hG d₀)
    (b_move T h hG hg₁ lift₁ le_rfl le_rfl mapA.symm).2 (fun i => (move i).1) (fun i => (move i).2)
    (fun i => ⟨keeps_shiftedGradedPoint T h hG (below i).1.sub_le, keeps_gradedPoint T h hG (below i).1.sub_le⟩)
    (fun i => ⟨keeps_shiftedGradedPoint T h hG (below i).2.sub_le, keeps_gradedPoint T h hG (below i).2.sub_le⟩) _ t α

theorem opp_line {d : Vec p} {φ : Form p} (hφ : FinForm p φ) (hd : φ d ≠ 0) :
    Fil.Opp (centeredGradedPoint T (span (ZMod p) {d})) (T.gr.fil (yH D η l G φ)) := by
  obtain ⟨d₀, h₁, h₂⟩ := ((eventually_mem_Ad d).and (eventually_forall_ge_atTop.2 hφ.2)).exists
  have hB := (span_singleton_le_iff_mem _ _).2 h₁
  rw [gr_hyperplanePoint_eq T h hG hφ h₂]
  refine opp_shiftedGradedPoint_of_isCompl T h hG hB inf_le_right ?_ (sup_ker_eq hB (mem_span_singleton_self d) hd)
  refine ((disjoint_span_singleton' (by rintro rfl; simp at hd)).2 fun hm => hd ?_).symm.eq_bot
  exact (mem_inf.1 hm).1

theorem preMember : PreMember (fun d => centeredGradedPoint T (span (ZMod p) {d})) fun φ => T.gr.fil (yH D η l G φ) := by
  have e₀ := finForm_eStar (p := p) 0
  have e₁ := finForm_eStar (p := p) 1
  have s₀ : ∀ i, 2 ≤ i → eStar p 0 (Finsupp.single i 1) = 0 := fun i hi => Finsupp.single_eq_of_ne (by omega)
  have s₁ : ∀ i, 2 ≤ i → eStar p 1 (Finsupp.single i 1) = 0 := fun i hi => Finsupp.single_eq_of_ne (by omega)
  have m₀ : e p 0 ∈ SubspaceAtIndex p 2 := e_mem_Ad (by omega)
  have m₁ : e p 1 ∈ SubspaceAtIndex p 2 := e_mem_Ad (by omega)
  have line : ∀ {v}, v ∈ SubspaceAtIndex p 2 → span (ZMod p) {v} ≤ SubspaceAtIndex p 2 := (span_singleton_le_iff_mem _ _).2
  have dis : ∀ {v : Vec p}, eStar p 0 v ≠ 0 → span (ZMod p) {v} ⊓ span (ZMod p) {e p 1} = ⊥ := fun {v} hv => by
    refine ((disjoint_span_singleton' (by rintro rfl; simp at hv)).2 fun hm => hv ?_).symm.eq_bot
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hm
    simp [eStar, e]
  have dis₀ := dis (v := e p 0) (by simp [eStar, e])
  have sup : ∀ {φ : Form p}, φ (e p 0) ≠ 0 →
      LinearMap.ker φ ⊓ SubspaceAtIndex p 2 ⊔ LinearMap.ker (eStar p 1) ⊓ SubspaceAtIndex p 2 = SubspaceAtIndex p 2 := fun hφ => by
    rw [sup_comm]
    exact sup_ker_eq inf_le_right (v := e p 0) ⟨by simp [eStar, e], m₀⟩ hφ
  have sup₀ := sup (φ := eStar p 0) (by simp [eStar, e])
  have inner_F_F_eq_zero := inner_gradedPoint_eq_zero_of_disjoint T h hG (line m₀) (line m₁) dis₀
  refine ⟨by simpa using gradedPoint_bot T h hG, valueInv T h hG, fun c d hc => ?_, fun c φ hc hφ => ?_,
    mean_shiftedGradedPoint T h hG (line m₀), opp_line T h hG e₀ (by simp [eStar, e]), inner_F_F_eq_zero, le_antisymm ?_ ?_, ?_, ?_, ?_⟩
  · rw [span_singleton_smul_eq hc.isUnit]
  · obtain ⟨d₀, hd⟩ := (eventually_forall_ge_atTop.2 hφ.2).exists
    rw [gr_hyperplanePoint_eq T h hG hφ hd, gr_hyperplanePoint_eq T h hG ((finForm_smul hc).2 hφ) (d₀ := d₀) fun i hi => by
      rw [LinearMap.smul_apply, show φ (Finsupp.single i 1) = 0 from hd i hi, _root_.smul_zero],
      LinearMap.ker_smul _ _ hc]
  · simpa only [inner_F_F_eq_zero, zero_add] using
      (opp_line T h hG e₁ (d := e p 1) (by simp [eStar, e])).ip_add_ip_nonpos (centeredGradedPoint T (span (ZMod p) {e p 0}))
  · rw [gr_hyperplanePoint_eq T h hG e₁ s₁]
    exact inner_gradedPoint_sub_nonneg T h hG ((span_singleton_le_iff_mem _ _).2 ⟨by simp [eStar, e], m₀⟩) inf_le_right
  · rw [gr_hyperplanePoint_eq T h hG e₀ s₀, gr_hyperplanePoint_eq T h hG e₁ s₁]
    exact inner_gradedPoint_box_negFrameLevel_eq_zero T h hG inf_le_right inf_le_right sup₀
  · rw [gradedPoint_box_eq_sup T h hG (line (add_mem m₀ m₁)) (line m₁) (dis (by simp [eStar, e])),
      gradedPoint_box_eq_sup T h hG (line m₀) (line m₁) dis₀, plane_eq]
  · rw [gr_hyperplanePoint_eq T h hG e₀ s₀, gr_hyperplanePoint_eq T h hG e₁ s₁, gr_hyperplanePoint_eq T h hG finForm_eStar_add (d₀ := 2) fun i hi => by
      rw [LinearMap.add_apply, s₀ i hi, s₁ i hi, add_zero], sub_box_sub T h hG inf_le_right inf_le_right,
      sub_box_sub T h hG inf_le_right inf_le_right, sup₀, sup (by simp [eStar, e])]
    congr 5
    ext v
    simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, -⟩ <;> simp_all

end AbcFoundations.JetTheory.GradedPoints
