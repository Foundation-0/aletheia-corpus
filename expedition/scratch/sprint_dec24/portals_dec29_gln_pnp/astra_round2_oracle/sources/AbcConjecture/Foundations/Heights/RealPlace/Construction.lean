module

public import AbcConjecture.Foundations.Heights.RealPlace.IsometricEmbedding

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations
open HCone

namespace Place
variable {𝔏 : Type} [RkLat 𝔏] (v : Place 𝔏)

theorem continuous_nu : Continuous v.nu :=
  (LipschitzWith.mk_one fun y y' => (v.nu_ray_laws y y').1.trans (Fil.dist_centered_le₂ v.mass_one y y')).continuous

theorem abs_b_sub_b_le (y y' : Fil 𝔏) {n} (hn : v.vol n = 0) :
    |v.b y n - v.b y' n| ≤ dist y y' * dist n Chain.o := by
  have h := (v.nu_ray_laws y y').2.2.2.2 n Chain.o hn v.vol_o
  rw [v.b_o, v.b_o, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Fil.dist_centered_le₂ v.mass_one y y') dist_nonneg)

theorem continuous_b {n} (hn : v.vol n = 0) : Continuous fun y => v.b y n :=
  (LipschitzWith.of_dist_le' (K := dist n Chain.o) fun y y' =>
    (v.abs_b_sub_b_le y y' hn).trans_eq (mul_comm _ _)).continuous
end Place

namespace Heights.Setup
variable {R : Regime} {S : Setup R} {u : ℕ → ℕ} (P : S.d.RealPlace R.U u S.lam)

abbrev VolZero : Type := {n ∈ P.v.B | P.v.vol n = 0}

theorem mv_mem_volZero (g : GroupSeq) (n : VolZero P) : P.mv g n.1 ∈ {n ∈ P.v.B | P.v.vol n = 0} :=
  ⟨P.mv_mem g _ n.2.1, (P.vol_mv g _).trans n.2.2⟩

instance : MulAction GroupSeq (VolZero P) where
  smul g n := ⟨P.mv g n.1, mv_mem_volZero P g n⟩
  one_smul n := Subtype.ext (by change P.mv 1 n.1 = n.1; rw [map_one]; rfl)
  mul_smul g h n := Subtype.ext (by change P.mv (g * h) n.1 = P.mv g (P.mv h n.1); rw [map_mul]; rfl)

instance : IsIsometricSMul GroupSeq (VolZero P) := ⟨fun g n n' => (P.mv g).isometry n.1 n'.1⟩

def realPlace (ι : S.X → Fil P.𝔏) : S.LimPlace :=
  haveI := P.v.cconv_vol.hadamard
  { B := VolZero P
    ν := fun x => ⟨P.v.nu (ι x), P.v.nu_mem _, (P.v.nu_ray_laws (ι x) (ι x)).2.1⟩
    auxiliaryFunction₃ := fun x n => P.v.b (ι x) n.1 }

variable {P} {ι : S.X → Fil P.𝔏} (h : PreservesConeInner ι) (ctr : ∀ x, (ι x).ctr = ι x)
  (val : ∀ (x : S.X) c y, S.Rep y x.1 → S.A.IsNarrowFiltrationSeq S.lam c y → ι x = P.cls y)

include h ctr val in
theorem realPlace_laws : (realPlace P ι).Laws := by
  have cont : Continuous ι := (Isometry.of_dist_eq h.dist).continuous
  have base : ((realPlace P ι).ν 0).1 = Chain.o := by
    change P.v.nu (ι 0) = Chain.o
    rw [h.zero, P.v.nu_zero]
  have val_g : ∀ (g : GroupSeq) (x : S.X) c y, S.Rep y x.1 → S.A.IsNarrowFiltrationSeq S.lam c y →
      ι (g • x) = P.cls fun i => S.A.toLeveledPartitionPartyModel.mv (g i) (y i) := fun g x c y hy sl =>
    val (g • x) c _ (hy.mv g).1 (RealPlaces.slim_mv_of_slim sl g)
  refine ⟨fun g x => Subtype.ext ?_, fun x y => ?_, fun x => ?_, fun x p q t ht => ?_, fun x => ?_,
    fun t x p => ?_, fun g x p => ?_, fun x y p q => ?_, fun x z => ?_, fun x p => ?_⟩
  · refine eq_of_eq_on_slim (f := fun x => P.v.nu (ι (g • x))) (g := fun x => P.mv g (P.v.nu (ι x)))
      (P.v.continuous_nu.comp (cont.comp (isometry_g g).continuous))
      ((P.mv g).continuous.comp (P.v.continuous_nu.comp cont)) (fun x c y hy sl => ?_) x
    rw [val_g g x c y hy sl, val x c y hy sl, P.nu_mv c y g sl]
  · exact (P.v.nu_ray_laws (ι x) (ι y)).1.trans_eq (by rw [ctr, ctr, h.dist])
  · change dist (P.v.nu (ι x)) ((realPlace P ι).ν 0).1 = _
    rw [base, P.v.dist_nu_o, ctr, h.nrm]
  · have := P.v.b_concave (ι x) p.1 q.1 t ht
    rwa [← P.v.cconv_vol.coe_geo p q ht] at this
  · change P.v.b (ι x) ((realPlace P ι).ν 0).1 = 0
    rw [base, P.v.b_o]
  · change P.v.b (ι (t • x)) p.1 = t * P.v.b (ι x) p.1
    rw [h.smul, ← P.v.b_smul t 0, Fil.addConst_zero]
  · refine eq_of_eq_on_slim (f := fun x => P.v.b (ι (g • x)) (P.mv g p.1)) (g := fun x => P.v.b (ι x) p.1)
      ((P.v.continuous_b (g • p).2.2).comp (cont.comp (isometry_g g).continuous))
      ((P.v.continuous_b p.2.2).comp cont) (fun x c y hy sl => ?_) x
    rw [val_g g x c y hy sl, val x c y hy sl, P.b_mv c y g _ sl]
  · have := (P.v.nu_ray_laws (ι x) (ι y)).2.2.2.2 p.1 q.1 p.2.2 q.2.2
    rw [ctr, ctr, h.dist] at this
    exact (le_abs_self _).trans this
  · have := (P.v.busemann_nu_bounds (ι x) (ι z)).1
    rwa [ctr, ctr, h.ip] at this
  · have := (P.v.busemann_nu_bounds (ι x) (ι x)).2 p.1 p.2.2
    rwa [ctr, h.nrm, ← base] at this

include h val in
theorem realPlace_link : InfLink u (realPlace P ι) := by
  classical
  refine ⟨fun x z y y' ρ ρ' c t ξ hy hy' good lim => ?_, fun x z y y' c e hy hy' good n => ?_⟩
  · let G : ℕ → Prop := fun i => (ρ i : ℝ) ≤ c * S.lam i ∧ (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|
    have hG : ∀ᶠ i in (R.U : Filter ℕ), G i := good.mono fun i hi => hi.2.2
    have bound : ∀ i (r : ℕ), (G i → (r : ℝ) ≤ c * S.lam i) → (if G i then r else 0) ≤ ⌈c⌉₊ * S.lam i := by
      intro i r hr
      split_ifs with hi
      · exact_mod_cast (hr hi).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg _))
      · exact Nat.zero_le _
    obtain ⟨w, hw, lab, sl, e⟩ := hy.repair (ρ := fun i => if G i then ρ i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.1) fun i => bound i _ fun hi => hi.1
    obtain ⟨w', hw', lab', sl', e'⟩ := hy'.repair (ρ := fun i => if G i then ρ' i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.2.1) fun i => bound i _ fun hi => hi.2.1
    have := P.bInf_lim ⌈c⌉₊ w w' _ _ (fun i => if G i then t i else 1) ξ
      (fun i => ⟨(sl i).1, (sl' i).1, lab i, lab' i, bound i _ fun hi => hi.1, bound i _ fun hi => hi.2.1, ?_⟩)
      (lim.congr' (hG.mono fun i hi => by simp only [ite_eq_left hi]))
    · change Tendsto _ _ (𝓝 (P.v.b (ι x) (P.v.nu (ι (ξ • z)))))
      rw [h.smul, val x _ w hw sl, val z _ w' hw' sl']
      refine this.congr' ?_
      filter_upwards [hG, e, e'] with i hi e e'
      simp only [ite_eq_left hi, e, e']
    · split_ifs with hi
      exacts [hi.2.2, by simp]
  · obtain ⟨w, hw, -, sl, e₁⟩ := hy.repair (c := c) (good.mono fun i hi => hi.1) fun i => le_rfl
    obtain ⟨w', hw', -, sl', e₂⟩ := hy'.repair (c := c) (good.mono fun i hi => hi.2.1) fun i => le_rfl
    change P.v.b (ι x) n.1 + P.v.b (ι z) n.1 - e ≤ P.v.b (ι (x ⊞ z)) n.1
    rw [h.box, val x _ w hw sl, val z _ w' hw' sl']
    refine P.col_lim c w w' e sl sl' ?_ n.1 n.2.1 n.2.2
    filter_upwards [good, e₁, e₂] with i hi e₁ e₂
    rw [e₁, e₂]
    exact hi.2.2
end Heights.Setup

end AbcFoundations
