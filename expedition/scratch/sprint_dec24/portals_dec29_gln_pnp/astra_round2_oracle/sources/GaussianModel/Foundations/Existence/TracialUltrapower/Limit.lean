import GaussianModel.Foundations.Existence.Defs

noncomputable section
namespace GaussianFoundations.Existence
open Filter Topology BoundedContinuousFunction
open scoped CStarAlgebra
variable {N N' : Type} [Hermitian N] [Hermitian N'] {U : Ultrafilter ℕ} {α : Type*}

variable (N N' U) in
structure Ultrapower where
  le_atTop : (U : Filter ℕ) ≤ atTop
  j : Embeds N N'
  limit : (ℕ →ᵇ N) →⋆ₐ[ℂ] N'
  surjective : Function.Surjective limit
  limit_const (x) : limit (const ℕ x) = j x
  τ_limit (a : ℕ →ᵇ N) : Tendsto (fun n => τ (a n)) U (𝓝 (τ (limit a)))
  move_limit (g) (a b : ℕ →ᵇ N) : (∀ n, b n = move g (a n)) → limit b = move g (limit a)

namespace Ultrapower
variable (u : Ultrapower N N' U) {a b : ℕ → N} {x y : N'} {c p q : ℝ}

def Lim (a : ℕ → N) (x : N') : Prop := ∃ b : ℕ →ᵇ N, ⇑b = a ∧ u.limit b = x

def lim (a : ℕ → N) : N' := Classical.epsilon (u.Lim a)

theorem lim_spec (h : ∀ n, ‖a n‖ ≤ c) : u.Lim a (u.lim a) := Classical.epsilon_spec (p := u.Lim a) ⟨_, ofNormedAddCommGroupDiscrete a c h, rfl, rfl⟩
theorem exists_seq (x : N') : ∃ a, u.Lim a x := (u.surjective x).elim fun b h => ⟨b, b, rfl, h⟩

def term (n : ℕ) : (ℕ →ᵇ N) →⋆ₐ[ℂ] N := ⟨⟨⟨⟨⟨(· n), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩, fun _ => rfl⟩

local instance : ContinuousFunctionalCalculus ℝ (ℕ →ᵇ N) IsSelfAdjoint := IsSelfAdjoint.instContinuousFunctionalCalculus

theorem cfc_apply {a : ℕ →ᵇ N} (s : IsSelfAdjoint a) {f : ℝ → ℝ} (k : Continuous f) (n) : cfc f a n = cfc f (a n) :=
  (term n).map_cfc f a k.continuousOn (map_continuous _) s (s.map _)

namespace Lim
variable {u}

theorem bounded (h : u.Lim a x) : ∃ c, ∀ n, ‖a n‖ ≤ c := by obtain ⟨a, rfl, -⟩ := h; exact ⟨_, a.norm_coe_le_norm⟩
theorem const (x : N) : u.Lim (fun _ => x) (u.j x) := ⟨_, rfl, u.limit_const x⟩
theorem zero : u.Lim (fun _ => 0) 0 := ⟨0, rfl, map_zero _⟩
theorem one : u.Lim (fun _ => 1) 1 := ⟨1, rfl, map_one _⟩

theorem add : u.Lim a x → u.Lim b y → u.Lim (fun n => a n + b n) (x + y) := by rintro ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a + b, rfl, map_add ..⟩
theorem sub : u.Lim a x → u.Lim b y → u.Lim (fun n => a n - b n) (x - y) := by rintro ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a - b, rfl, map_sub ..⟩
theorem mul : u.Lim a x → u.Lim b y → u.Lim (fun n => a n * b n) (x * y) := by rintro ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a * b, rfl, map_mul ..⟩
theorem neg : u.Lim a x → u.Lim (fun n => -a n) (-x) := by rintro ⟨a, rfl, rfl⟩; exact ⟨-a, rfl, map_neg ..⟩
protected theorem star : u.Lim a x → u.Lim (fun n => star (a n)) (star x) := by rintro ⟨a, rfl, rfl⟩; exact ⟨star a, rfl, map_star ..⟩
theorem pow (h : u.Lim a x) (i : ℕ) : u.Lim (fun n => a n ^ i) (x ^ i) := by obtain ⟨a, rfl, rfl⟩ := h; exact ⟨a ^ i, rfl, map_pow ..⟩
theorem smul (h : u.Lim a x) (r : ℂ) : u.Lim (fun n => r • a n) (r • x) := by obtain ⟨a, rfl, rfl⟩ := h; exact ⟨r • a, rfl, map_smul ..⟩
theorem real_smul (h : u.Lim a x) (r : ℝ) : u.Lim (fun n => r • a n) (r • x) := h.smul r
theorem real (r : ℝ) : u.Lim (fun _ => algebraMap ℝ N r) (algebraMap ℝ N' r) := by simpa [Algebra.algebraMap_eq_smul_one] using one.real_smul r

theorem sum {s : Finset α} {a : α → ℕ → N} {x : α → N'} (h : ∀ i ∈ s, u.Lim (a i) (x i)) : u.Lim (fun n => ∑ i ∈ s, a i n) (∑ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using zero
  | cons i s _ k => simpa using (h i (by simp)).add (k fun i m => h i (by simp [m]))

protected theorem move (h : u.Lim a x) (g) : u.Lim (fun n => move g (a n)) (move g x) := by
  obtain ⟨a, rfl, rfl⟩ := h
  exact ⟨ofNormedAddCommGroupDiscrete (fun n => move g (a n)) ‖a‖ fun n => (StarAlgEquiv.norm_map _ _).trans_le (a.norm_coe_le_norm n), rfl,
    u.move_limit g _ _ fun _ => rfl⟩

protected theorem τ (h : u.Lim a x) : Tendsto (fun n => τ (a n)) U (𝓝 (τ x)) := by obtain ⟨a, rfl, rfl⟩ := h; exact u.τ_limit a
protected theorem tr (h : u.Lim a x) : Tendsto (fun n => tr (a n)) U (𝓝 (tr x)) := (Complex.continuous_re.tendsto _).comp h.τ
protected theorem nrm (h : u.Lim a x) : Tendsto (fun n => ‖a n‖₂) U (𝓝 ‖x‖₂) := (h.star.mul h).tr.sqrt

theorem eq_iff (h : u.Lim a x) (k : u.Lim b y) : x = y ↔ Tendsto (fun n => ‖a n - b n‖₂) U (𝓝 0) :=
  ⟨fun e => by simpa [e] using (h.sub k).nrm, fun t => by simpa [sub_eq_zero] using tendsto_nhds_unique (h.sub k).nrm t⟩

theorem eq (h : u.Lim a x) (k : u.Lim b y) (e : ∀ᶠ n in U, a n = b n) : x = y :=
  (h.eq_iff k).2 (tendsto_const_nhds.congr' (e.mono fun n e => by simp [e]))

theorem unique (h : u.Lim a x) (k : u.Lim a y) : x = y := h.eq k (by simp)
theorem lim_eq (h : u.Lim a x) : u.lim a = x := h.bounded.elim fun _ k => (u.lim_spec k).unique h

theorem of_near (h : u.Lim a x) (B : ∀ n, ‖b n‖ ≤ c) (t : Tendsto (fun n => ‖a n - b n‖₂) U (𝓝 0)) : u.Lim b x :=
  (h.eq_iff (u.lim_spec B)).2 t ▸ u.lim_spec B

theorem congr (h : u.Lim a x) (e : ∀ n, a n = b n) : u.Lim b x := funext e ▸ h
theorem eq_const_iff (h : u.Lim a x) {z : N} : x = u.j z ↔ Conv U a z := (h.eq_iff (const z)).trans conv_iff.symm
theorem of_conv {z : N} (t : Conv U a z) (B : ∀ n, ‖a n‖ ≤ c) : u.Lim a (u.j z) := (u.lim_spec B).eq_const_iff.2 t ▸ u.lim_spec B

theorem tendsto_smul (h : u.Lim a x) {r : ℕ → ℂ} {s : ℂ} (t : Tendsto r U (𝓝 s)) (B : ∀ n, ‖r n‖ ≤ c) : u.Lim (fun n => r n • a n) (s • x) := by
  simpa using (of_conv (.of_tendsto (t.smul_const (1 : N))) (c := c) (by simpa [norm_smul] using B)).mul h

theorem isSelfAdjoint (h : u.Lim a x) (e : ∀ᶠ n in U, IsSelfAdjoint (a n)) : IsSelfAdjoint x := h.star.eq h e
theorem commute (h : u.Lim a x) (k : u.Lim b y) (e : ∀ᶠ n in U, Commute (a n) (b n)) : Commute x y := (h.mul k).eq (k.mul h) e

theorem isProj (h : u.Lim a x) (e : ∀ᶠ n in U, IsStarProjection (a n)) : IsStarProjection x :=
  ⟨(h.mul h).eq h (e.mono fun _ p => p.1), h.isSelfAdjoint (e.mono fun _ p => p.2)⟩

theorem nonneg (h : u.Lim a x) (e : ∀ᶠ n in U, 0 ≤ a n) : 0 ≤ x := by
  refine nonneg_of_tr (h.isSelfAdjoint (e.mono fun _ => .of_nonneg)) fun y p => ?_
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p
  obtain ⟨b, k⟩ := u.exists_seq y
  exact ge_of_tendsto ((k.star.mul k).mul h).tr (e.mono fun _ => tr_mul_nonneg (star_mul_self_nonneg _))

theorem le (h : u.Lim a x) (k : u.Lim b y) (e : ∀ᶠ n in U, a n ≤ b n) : x ≤ y := sub_nonneg.1 ((k.sub h).nonneg (by simpa using e))

theorem norm_le (h : u.Lim a x) (B : ∀ᶠ n in U, ‖a n‖ ≤ c) : ‖x‖ ≤ c := by
  have p : 0 ≤ c := B.exists.elim fun _ => (norm_nonneg _).trans
  have e {N : Type} [TracialVonNeumannAlgebra N] (x : N) : ‖x‖ ≤ c ↔ star x * x ≤ algebraMap ℝ N (c * c) := by
    rw [← CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity), CStarRing.norm_star_mul_self, mul_self_le_mul_self_iff (by simp) p]
  exact (e x).2 ((h.star.mul h).le (real _) (B.mono fun _ => (e _).1))

theorem lt_rank (h : u.Lim a x) (l : c < rank x) : ∀ᶠ n in U, c < rank (a n) :=
  have k := u.lim_spec fun n => (isProj_supp (a n)).norm_le
  k.tr.eventually_const_lt (l.trans_le (rank_le_tr (k.isProj (by simp [isProj_supp])) ((k.mul h).eq h (by simp))))

theorem rank_le (h : u.Lim a x) (e : ∀ᶠ n in U, rank (a n) ≤ c) : rank x ≤ c :=
  not_lt.1 fun l => (e.and (h.lt_rank l)).exists.elim fun _ k => k.1.not_gt k.2

theorem mem_alg (h : u.Lim a x) {S} (m : ∀ n, a n ∈ alg S) : x ∈ alg S := by
  choose T l c e using m
  exact ⟨⋃ n, T n, Set.iUnion_subset l, Set.countable_iUnion c, fun g k =>
    (h.move g).eq h (.of_forall fun n => e n g fun s m => k s (Set.mem_iUnion_of_mem n m))⟩

protected theorem cfc (h : u.Lim a x) (s : ∀ n, IsSelfAdjoint (a n)) (f : ℝ → ℝ) (k : Continuous f := by fun_prop) :
    u.Lim (fun n => cfc f (a n)) (cfc f x) := by
  obtain ⟨a, rfl, rfl⟩ := h
  have s : IsSelfAdjoint a := BoundedContinuousFunction.ext s
  exact ⟨cfc f a, funext (cfc_apply s k), u.limit.map_cfc f a k.continuousOn (map_continuous _) s (s.map _)⟩

theorem cfc_on (h : u.Lim a x) (lo : ∀ n, algebraMap ℝ N p ≤ a n) (hi : ∀ n, a n ≤ algebraMap ℝ N q) {f : ℝ → ℝ} (k : ContinuousOn f (.Icc p q)) :
    u.Lim (fun n => cfc f (a n)) (cfc f x) := by
  have s {N : Type} [TracialVonNeumannAlgebra N] {x : N} (lo : algebraMap ℝ N p ≤ x) : IsSelfAdjoint x := .of_ge lo (.algebraMap _ (.all p))
  obtain ⟨g, e⟩ := ContinuousMap.exists_restrict_eq isClosed_Icc ⟨_, k.domRestrict⟩
  have e {N : Type} [TracialVonNeumannAlgebra N] {x : N} (lo : algebraMap ℝ N p ≤ x) (hi : x ≤ algebraMap ℝ N q) : cfc g x = cfc f x := cfc_congr fun t m =>
    congr($e ⟨t, (algebraMap_le_iff_le_spectrum (s lo)).1 lo t m, (le_algebraMap_iff_spectrum_le (s lo)).1 hi t m⟩)
  rw [← e ((real p).le h (.of_forall lo)) (h.le (real q) (.of_forall hi))]
  exact (h.cfc (fun n => s (lo n)) g).congr fun n => e (lo n) (hi n)

theorem exp (h : u.Lim a x) : u.Lim (fun n => NormedSpace.exp (a n)) (NormedSpace.exp x) := by
  obtain ⟨a, rfl, rfl⟩ := h
  have e {M : Type} [CStarAlgebra M] (f : (ℕ →ᵇ N) →⋆ₐ[ℂ] M) : f (NormedSpace.exp a) = NormedSpace.exp (f a) :=
    NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) f (map_continuous f) a (by simp [NormedSpace.expSeries_radius_eq_top])
  exact ⟨_, funext fun n => e (term n), e _⟩

end Lim

theorem exists_conv (h : ∀ s : ℕ → ℕ, (∀ n, n ≤ s n) → u.Lim (fun n => a (s n)) x) : ∃ z, Conv atTop a z ∧ x = u.j z := by
  have k : u.Lim a x := h id fun _ => le_rfl
  obtain ⟨c, B⟩ := k.bounded
  refine (Existence.exists_conv B (Metric.cauchySeq_iff'.2 fun ε p => ?_)).imp fun z t => ⟨t, k.eq_const_iff.2 (t.mono_left u.le_atTop)⟩
  by_contra! n
  choose s l d using n
  exact p.not_ge (ge_of_tendsto' (((h s l).eq_iff k).1 rfl) (by simpa [dist_toL2] using d))

end Ultrapower
end GaussianFoundations.Existence
