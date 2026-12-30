module

public import AbcConjecture.Foundations.Preliminaries.ConeSums.FiniteSums

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {P : Set X} {x y z u u' : X} {φ ψ : X → ℝ}

omit [Hadamard X] in
theorem eq_of_inner_eq_on (hx : x ∈ P) (hy : y ∈ P) (h : ∀ z ∈ P, ip z x = ip z y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_sq_eq, ← coneInner_self, ← coneInner_self, h x hx, ← h y hy, coneInner_comm y x]
  ring

theorem boxSum_rel {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {s : Finset σ} {u : σ → X} {c : σ → A}
    (h : ∀ i ∈ s, r (u i) (c i)) : r (finsetBoxSum s u) (∑ i ∈ s, c i) := by
  have list : ∀ l : List σ, (∀ i ∈ l, r (u i) (c i)) → r ((l.map u).foldr (· ⊞₂ ·) 0) (l.map c).sum := by
    intro l
    induction l with
    | nil => exact fun _ => zero
    | cons a l ih =>
      exact fun hl => add _ _ _ _ (hl a List.mem_cons_self) (ih fun i hi => hl i (List.mem_cons_of_mem a hi))
  rw [← Finset.sum_map_toList]
  exact list _ fun i hi => h i (Finset.mem_toList.1 hi)

theorem map_bar_on {Y : Type} [MetricSpace Y] [HCone Y] [Hadamard Y] {K : Set X} (hK : IsClosedConvexNonempty K) {f : X → Y}
    (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) = dist x y) {u : ℕ → X} (hu : ∀ i, u i ∈ K) (N : ℕ) :
    f (bar u N) = bar (fun i => f (u i)) N := by
  have := hK.hadamard
  have : Nonempty K := hK.ne.to_subtype
  have h0 : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have h1 : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  have iso : Isometry fun x : K => f x := Isometry.of_dist_eq fun x y => hf x x.2 y y.2
  have e₁ := map_bary _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 isometry_subtype_coe
  have e₂ := map_bary _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 iso
  rw [bar, bar, ← e₂, e₁]

structure IsLevel (P : Set X) (x : X) (φ : X → ℝ) : Prop where
  mem : x ∈ P
  ip_eq : ∀ z ∈ P, ip z x = φ z
  opp : ∃ x' ∈ P, ∀ z ∈ P, ip z x' = -φ z

namespace IsLevel
theorem exists_opp (h : IsLevel P x φ) : ∃ x', x ⊞₂ x' = 0 ∧ ∀ z ∈ P, HCone.Par x x' z := by
  obtain ⟨x', hx', e⟩ := h.opp
  have cross : ip x x' = -nrm x ^ 2 := by rw [e x h.mem, ← h.ip_eq x h.mem, coneInner_self]
  have sq : nrm x' ^ 2 = nrm x ^ 2 := by
    rw [← coneInner_self, e x' hx', ← h.ip_eq x' hx', coneInner_comm, cross, neg_neg]
  exact ⟨x', box_eq_zero_of_ip_le ((sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 sq) cross.le,
    fun z hz => by rw [HCone.Par, h.ip_eq z hz, e z hz, add_neg_cancel]⟩

omit [Hadamard X] in
theorem of_par {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, HCone.Par n n' z) :
    IsLevel P n fun z => ip z n :=
  ⟨hn, fun _ _ => rfl, n', hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz)⟩

omit [Hadamard X] in
theorem of_par' {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, HCone.Par n n' z) :
    IsLevel P n' fun z => -ip z n :=
  ⟨hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz), n, hn, fun _ _ => (neg_neg _).symm⟩

omit [Hadamard X] in
theorem congr (h : IsLevel P x φ) (e : ∀ z ∈ P, φ z = ψ z) : IsLevel P x ψ :=
  ⟨h.mem, fun z hz => (h.ip_eq z hz).trans (e z hz),
    h.opp.imp fun _ hx' => ⟨hx'.1, fun z hz => by rw [hx'.2 z hz, e z hz]⟩⟩

omit [Hadamard X] in
theorem unique (h : IsLevel P x φ) (h' : IsLevel P y ψ) (e : ∀ z ∈ P, φ z = ψ z) : x = y :=
  eq_of_inner_eq_on h.mem h'.mem fun z hz => by rw [h.ip_eq z hz, h'.ip_eq z hz, e z hz]

theorem inner_box (h : IsLevel P x φ) (hu : u ∈ P) (hz : z ∈ P) : ip z (u ⊞₂ x) = ip z u + ip z x :=
  let ⟨_, o, k⟩ := h.exists_opp
  HCone.Par.inner_box_of_parallel o (k u hu) (k z hz)

theorem assoc (h : IsLevel P x φ) (hu : u ∈ P) (hu' : u' ∈ P) : u ⊞₂ u' ⊞₂ x = u ⊞₂ (u' ⊞₂ x) :=
  let ⟨_, o, k⟩ := h.exists_opp
  HCone.Par.assoc o (k u hu) (k u' hu')

theorem bar_box (h : IsLevel P x φ) {v : ℕ → X} (hv : ∀ i, v i ∈ P) (N : ℕ) :
    bar v N ⊞₂ x = bar (fun i => v i ⊞₂ x) N :=
  let ⟨_, o, k⟩ := h.exists_opp
  map_bar_on (f := (· ⊞₂ x)) (cconv_par o) (fun _ ha _ hb => HCone.Par.dist_box o ha hb) (fun i => k _ (hv i)) N

variable (hP : IsCone P)
include hP
theorem zero : IsLevel P 0 fun _ => 0 :=
  ⟨hP.zero, fun z _ => coneInner_zero_right z, 0, hP.zero, fun z _ => by rw [coneInner_zero_right, neg_zero]⟩

theorem smul (h : IsLevel P x φ) (c : ℝ≥0) : IsLevel P (c • x) fun z => c * φ z := by
  obtain ⟨x', hx', e⟩ := h.opp
  exact ⟨hP.smul c x h.mem, fun z hz => by rw [coneInner_smul_right, h.ip_eq z hz], c • x', hP.smul c x' hx',
    fun z hz => by rw [coneInner_smul_right, e z hz, mul_neg]⟩

theorem box (h : IsLevel P x φ) (h' : IsLevel P y ψ) : IsLevel P (x ⊞₂ y) fun z => φ z + ψ z := by
  obtain ⟨x', hx', e⟩ := h.opp
  obtain ⟨y', hy', e'⟩ := h'.opp
  have lev' : IsLevel P y' fun z => -ψ z :=
    ⟨hy', e', y, h'.mem, fun z hz => by rw [h'.ip_eq z hz, neg_neg]⟩
  exact ⟨hP.box x h.mem y h'.mem, fun z hz => by rw [h'.inner_box h.mem hz, h.ip_eq z hz, h'.ip_eq z hz],
    x' ⊞₂ y', hP.box x' hx' y' hy', fun z hz => by rw [lev'.inner_box hx' hz, e z hz, e' z hz, neg_add]⟩

theorem isLevel_boxSum {σ : Type} {s : Finset σ} {v : σ → X} {χ : σ → X → ℝ} (h : ∀ i ∈ s, IsLevel P (v i) (χ i)) :
    IsLevel P (finsetBoxSum s v) fun z => ∑ i ∈ s, χ i z :=
  (boxSum_rel (r := IsLevel P) (zero hP) (fun _ _ _ _ => box hP) h).congr fun z _ => Finset.sum_apply z s χ

theorem lev {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, HCone.Par n n' z) (α : ℝ) :
    IsLevel P (lev n n' α) fun z => α * ip z n := by
  refine (((of_par hn hn' h).smul hP _).box hP ((of_par' hn hn' h).smul hP _)).congr fun z _ => ?_
  rw [Real.coe_toNNReal', Real.coe_toNNReal', mul_neg, ← sub_eq_add_neg, ← sub_mul, max_zero_sub_max_neg_zero_eq_self]

theorem box_box (h : IsLevel P x φ) (h' : IsLevel P y ψ) (hu : u ∈ P) (hu' : u' ∈ P) :
    (u ⊞₂ x) ⊞₂ (u' ⊞₂ y) = (u ⊞₂ u') ⊞₂ (x ⊞₂ y) := by
  rw [← h'.assoc (hP.box u hu x h.mem) hu', box_comm (u ⊞₂ x) u', ← h.assoc hu' hu, box_comm u' u,
    h'.assoc (hP.box u hu u' hu') h.mem]
end IsLevel

end AbcFoundations.JetTheory
