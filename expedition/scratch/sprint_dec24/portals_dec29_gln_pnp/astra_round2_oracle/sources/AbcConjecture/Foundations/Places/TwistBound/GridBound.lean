module

public import AbcConjecture.Foundations.Places.TwistBound.Halves
public import AbcConjecture.Foundations.Places.TwistBound.Maximizer

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace TwistBound
variable {A : Arith} (d : Degree A) (ν : A.Twist) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y z : A.M.F}

def move (g : GG Name) : A.Twist :=
  ⟨ν.supp, fun ℓ => g • ν.n ℓ, fun ℓ => (A.vol_smul ℓ g _).1.trans (ν.vol ℓ)⟩
def part (s : Finset (Fin B)) : A.Twist := ⟨ν.supp.filter fun ℓ => c ℓ ∈ s, ν.n, ν.vol⟩
def size (i : Fin B) : ℝ := ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) Chain.o * Real.log ℓ

theorem log_prime_nonneg (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ := Real.log_natCast_nonneg _

theorem size_nonneg (i : Fin B) : 0 ≤ size ν c i :=
  Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (log_prime_nonneg ℓ)

theorem size_move (g : GG Name) (i : Fin B) : size (move ν g) c i = size ν c i :=
  Finset.sum_congr rfl fun ℓ _ => by
    rw [← dist_smul g (ν.n ℓ), (A.vol_smul ℓ g (ν.n ℓ)).2]; rfl

theorem part_univ : part ν c .univ = ν := by simp [part]

theorem Dnu_move (g : GG Name) (hy : A.Fin' y) : d.Dnu (move ν g) (A.toLeveledPartitionPartyModel.mv g y) = d.Dnu ν y := by
  rw [Degree.Dnu, Degree.Dnu, d.D_mv g hy]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ _ => congrArg _ (A.nu_smul ℓ g y y _).2)

theorem Dnu_mv_of_fixed {g : GG Name} (h : ∀ ℓ ∈ ν.supp, g • ν.n ℓ = ν.n ℓ) (hy : A.Fin' y) :
    d.Dnu ν (A.toLeveledPartitionPartyModel.mv g y) = d.Dnu ν y := by
  rw [← Dnu_move d ν g hy]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ hℓ => congrArg _ (congrArg _ (h ℓ hℓ).symm))

theorem mesh_mv (g : GG Name) {δ R : ℝ} (h : Mesh y δ R) : Mesh (A.toLeveledPartitionPartyModel.mv g y) δ R :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a),
    (congrArg ((A.act.hom g).app Unit) h.2.1).trans (map_top _),
    fun a ha => (congrArg ((A.act.hom g).app Unit) (h.2.2 a ha)).trans (map_bot _)⟩

theorem ctr_mv_comm (g : GG Name) (y : A.M.F) : (A.toLeveledPartitionPartyModel.mv g y).ctr = A.toLeveledPartitionPartyModel.mv g y.ctr := by
  rw [Fil.ctr, A.toLeveledPartitionPartyModel.mean_mv]; rfl

theorem norm_centered_move (g : GG Name) (y : A.M.F) : nrm (A.toLeveledPartitionPartyModel.mv g y).ctr = nrm y.ctr := by
  rw [ctr_mv_comm, nrm, nrm, ← (A.toLeveledPartitionPartyModel.isometry_mv g).dist_eq y.ctr 0, A.toLeveledPartitionPartyModel.mv_zero]

theorem b_sub_b_le (ℓ : Nat.Primes) (y z : A.M.F) :
    (A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b z (ν.n ℓ) ≤ dist y.ctr z.ctr * dist (ν.n ℓ) Chain.o := by
  have := ((A.pl ℓ).nu_ray_laws y z).2.2.2.2 _ _ (ν.vol ℓ) (A.pl ℓ).vol_o
  rw [(A.pl ℓ).b_o, (A.pl ℓ).b_o, sub_zero, sub_zero] at this
  exact (le_abs_self _).trans this

theorem neg_Dnu_part_le (ha : ∀ i, size ν c i ≤ a) (s : Finset (Fin B)) (hy : A.Fin' y) :
    -d.Dnu (part ν c s) y ≤ B * a * nrm y.ctr := by
  have total : ∑ ℓ ∈ ν.supp, dist (ν.n ℓ) Chain.o * Real.log ℓ ≤ B * a := by
    rw [← Finset.sum_fiberwise ν.supp c]
    exact (Finset.sum_le_card_nsmul .univ (size ν c) a fun i _ => ha i).trans_eq (by simp)
  have terms : ∑ ℓ ∈ ν.supp with c ℓ ∈ s, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) ≤
      (∑ ℓ ∈ ν.supp, dist (ν.n ℓ) Chain.o * Real.log ℓ) * nrm y.ctr := by
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun ℓ _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun ℓ _ _ =>
        mul_nonneg (mul_nonneg dist_nonneg (log_prime_nonneg ℓ)) (nrm_nonneg _))
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((A.pl ℓ).abs_b_le y (ν.n ℓ))) (log_prime_nonneg ℓ)
    linarith
  have := mul_le_mul_of_nonneg_right total (nrm_nonneg y.ctr)
  rw [Degree.Dnu]
  simp only [part]
  linarith [d.D_nonneg hy]

theorem psi_univ_sub_erase (Λ : ℝ) (i : Fin B) (y : A.M.F) :
    psi d (part ν c .univ) Λ y - psi d (part ν c (Finset.univ.erase i)) Λ y =
      ∑ ℓ ∈ ν.supp with c ℓ = i, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) := by
  have := Finset.sum_filter_add_sum_filter_not ν.supp (fun ℓ => c ℓ = i)
    fun ℓ => Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)
  simp only [psi, Degree.Dnu, part, Finset.mem_univ, Finset.filter_true, Finset.mem_erase, and_true, ne_eq]
  linarith

theorem psi_lip (ha : ∀ i, size ν c i ≤ a) (Λ : ℝ) (i : Fin B) (y z : A.M.F) :
    (psi d (part ν c .univ) Λ y - psi d (part ν c (Finset.univ.erase i)) Λ y) -
      (psi d (part ν c .univ) Λ z - psi d (part ν c (Finset.univ.erase i)) Λ z) ≤ a * dist y.ctr z.ctr := by
  rw [psi_univ_sub_erase, psi_univ_sub_erase, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha i) dist_nonneg)
  rw [size, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have := mul_le_mul_of_nonneg_left (b_sub_b_le ν ℓ y z) (log_prime_nonneg ℓ)
  linarith

theorem stab_fine_anti {I J : Finset Name} (h : I ⊆ J) : stab (fine J) ≤ stab (fine I) :=
  fun _ hg ω => funext fun n => congrFun (hg ω) ⟨n, h n.2⟩

theorem psi_mv {I : Fin B → Finset Name} (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ stab (fine (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (Λ : ℝ) (s : Finset (Fin B)) {g : GG Name} (hg : g ∈ stab (fine (s.biUnion I))) (hy : A.Fin' y) :
    psi d (part ν c s) Λ (A.toLeveledPartitionPartyModel.mv g y) = psi d (part ν c s) Λ y := by
  rw [psi, psi, norm_centered_move, Dnu_mv_of_fixed d _ (fun ℓ hℓ => ?_) hy]
  obtain ⟨mem, hs⟩ := Finset.mem_filter.1 hℓ
  exact fixed ℓ mem g (stab_fine_anti (Finset.subset_biUnion_of_mem I hs) hg)

theorem exists_bound [NeZero B] {I : Fin B → Finset Name} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ stab (fine (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (ha : ∀ i, size ν c i ≤ a)
    {C δ Λ ε : ℝ} (hC : d.BoxLaw C) (hδ : 0 < δ) (hΛ : 0 < Λ) (hε : 0 < ε) {r : ℕ} (hr : δ ≤ r * δ)
    (err : C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ ≤ ε)
    (hz : z ∈ Grid A δ (r * δ)) :
    ∃ t, t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 ∧ -d.Dnu ν z ≤ Λ / 2 * nrm z.ctr ^ 2 + ε + B * a * t := by
  have a0 : 0 ≤ a := (size_nonneg ν c 0).trans (ha 0)
  have psi_le : ∀ s, ∀ y ∈ Grid A δ (r * δ), psi d (part ν c s) Λ y ≤ B * a * nrm y.ctr := fun s y hy =>
    (sub_le_self _ (by positivity)).trans (neg_Dnu_part_le d ν c ha s hy.1)
  have conc : ∀ s, NearConcave (Grid A δ (r * δ)) Fil.ctr Λ ε (psi d (part ν c s) Λ) := fun s =>
    { bdd := ⟨B * a * (r * δ), Set.forall_mem_image.2 fun y hy => (psi_le s y hy).trans
        (mul_le_mul_of_nonneg_left (norm_ctr_le_of_mesh (mass_one A) (hδ.le.trans hr) hy.2) (by positivity))⟩
      mid := fun y hy z hz => by
        obtain ⟨u, hu, le⟩ := exists_psi_mid d (part ν c s) hC hδ hΛ.le hr hy hz
        exact ⟨u, hu, by linarith⟩ }
  obtain ⟨y, hy, max, q, hq, near⟩ := exists_nearMax_near_fixed (X := A.M.F) ⟨0, A.toLeveledPartitionPartyModel.mv_zero⟩ hI
    ⟨z, hz⟩ (fun g y hy => ⟨hy.1.mv g, mesh_mv g hy.2⟩) ctr_mv_comm hΛ hε a0 conc
    (fun s g hg y hy => psi_mv d ν c fixed Λ s hg hy.1) fun i y _ z _ => psi_lip d ν c ha Λ i y z
  have small : nrm y.ctr ≤ dist y.ctr q := by
    have := Fil.dist_centered_le₂ (mass_one A) y.ctr q
    rwa [Fil.centered_centered (mass_one A), A.fixed_eq_zero q hq] at this
  refine ⟨nrm y.ctr, (pow_le_pow_left₀ (nrm_nonneg _) small 2).trans (by simpa using near), ?_⟩
  have := (max z hz).trans (add_le_add (psi_le _ y hy) le_rfl)
  rw [part_univ, psi] at this
  linarith

end TwistBound
end AbcFoundations
