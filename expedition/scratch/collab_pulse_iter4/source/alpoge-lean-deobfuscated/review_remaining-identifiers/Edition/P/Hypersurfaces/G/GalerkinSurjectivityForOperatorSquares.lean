/- Reading edition
Combines commutator bounds, finite-dimensional approximations, and convergence to obtain a
coercive estimate and surjectivity of an operator square perturbed by a cutoff.
-/

import P.Hypersurfaces.L.LadderOperatorsAndPerturbationBounds
set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace SmoothHypersurfaces2.OperatorModel.GraphBoundedness
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {c c' Q : Module.End ℂ S} {B : Set (Module.End ℂ S)} {π : ℕ → Module.End ℂ S}

def NormBoundedSequence (x : ℕ → S) : Prop := ∃ b, ∀ k, ‖x k‖ ≤ b
def GraphBoundedSequence (Q : Module.End ℂ S) (x : ℕ → S) : Prop := NormBoundedSequence x ∧ NormBoundedSequence fun k => Q (x k)
def GraphBoundedFamily (Q : Module.End ℂ S) (B : Set (Module.End ℂ S)) : Prop := ∀ X ∈ B, ∃ C, 0 ≤ C ∧ ∀ u, ‖X u‖ ≤ C * (‖u‖ + ‖Q u‖)

omit [InnerProductSpace ℂ S] in
theorem NormBoundedSequence.add {x y z : ℕ → S} (a : NormBoundedSequence x) (b : NormBoundedSequence y) (e : ∀ k, z k = x k + y k) : NormBoundedSequence z :=
  let ⟨s, hs⟩ := a; let ⟨t, ht⟩ := b; ⟨s + t, fun k => e k ▸ norm_add_le_of_le (hs k) (ht k)⟩

theorem GraphBoundedSequence.bounded_apply_of_mem (h : GraphBoundedFamily Q B) {X : Module.End ℂ S} (m : X ∈ B) {x : ℕ → S} (a : GraphBoundedSequence Q x) : NormBoundedSequence fun k => X (x k) :=
  let ⟨C, p, hC⟩ := h X m; let ⟨⟨s, hs⟩, t, ht⟩ := a; ⟨C * (s + t), fun k => (hC _).trans (mul_le_mul_of_nonneg_left (add_le_add (hs k) (ht k)) p)⟩

theorem bounded_pow_commutator (h : GraphBoundedFamily Q B) (cl : ∀ X ∈ B, c * X - X * c ∈ B) (j : ℕ) : ∀ X ∈ B, ∀ x : ℕ → S, (∀ l < j, GraphBoundedSequence Q fun k => (c ^ l) (x k)) →
    NormBoundedSequence fun k => (c ^ j) (X (x k)) - X ((c ^ j) (x k)) := by
  induction j with
  | zero => exact fun X _ x _ => ⟨0, fun k => by simp⟩
  | succ j ih =>
    intro X m x n
    refine ((ih _ (cl X m) x fun l w => n l (w.trans j.lt_succ_self)).add ((n j j.lt_succ_self).bounded_apply_of_mem h (cl X m)) fun _ => rfl).add
      (ih X m (fun k => c (x k)) fun l w => by simpa only [pow_succ, Module.End.mul_apply] using n (l + 1) (Nat.succ_lt_succ w)) fun k => ?_
    simp only [pow_succ, Module.End.mul_apply, LinearMap.sub_apply, map_sub]
    abel

theorem adjoint_pow_commutator_bound (h : GraphBoundedFamily Q B) (cl : ∀ X ∈ B, c' * X - X * c' ∈ B) (ad : ∀ u v, ⟪c u, v⟫_ℂ = ⟪u, c' v⟫_ℂ) (j : ℕ) : ∀ X ∈ B, ∀ y : ℕ → S, (∀ l < j, NormBoundedSequence fun k => (c ^ l) (y k)) →
    ∃ C, 0 ≤ C ∧ ∀ k v, ‖⟪y k, X ((c' ^ j) v)⟫_ℂ - ⟪(c ^ j) (y k), X v⟫_ℂ‖ ≤ C * (‖v‖ + ‖Q v‖) := by
  induction j with
  | zero => exact fun X _ y _ => ⟨0, le_rfl, fun k v => by simp⟩
  | succ j ih =>
    intro X m y n
    obtain ⟨C₁, p₁, h₁⟩ := ih X m (fun k => c (y k)) fun l w => by simpa only [pow_succ, Module.End.mul_apply] using n (l + 1) (Nat.succ_lt_succ w)
    obtain ⟨C₂, p₂, h₂⟩ := ih _ (cl X m) y fun l w => n l (w.trans j.lt_succ_self)
    obtain ⟨C₃, p₃, h₃⟩ := h _ (cl X m)
    obtain ⟨b, hb⟩ := n j j.lt_succ_self
    have hBNonneg20 := (norm_nonneg _).trans (hb 0)
    refine ⟨C₁ + C₂ + b * C₃, by positivity, fun k v => ?_⟩
    have e : ⟪y k, X ((c' ^ (j + 1)) v)⟫_ℂ - ⟪(c ^ (j + 1)) (y k), X v⟫_ℂ = ⟪c (y k), X ((c' ^ j) v)⟫_ℂ - ⟪(c ^ j) (c (y k)), X v⟫_ℂ -
        (⟪y k, (c' * X - X * c') ((c' ^ j) v)⟫_ℂ - ⟪(c ^ j) (y k), (c' * X - X * c') v⟫_ℂ) - ⟪(c ^ j) (y k), (c' * X - X * c') v⟫_ℂ := by
      rw [pow_succ' c', pow_succ c, ad, LinearMap.sub_apply _ _ ((c' ^ j) v), inner_sub_right]
      simp only [Module.End.mul_apply]
      ring
    rw [e, add_mul, add_mul, mul_assoc]
    exact norm_sub_le_of_le (norm_sub_le_of_le (h₁ k v) (h₂ k v)) ((norm_inner_le_norm _ _).trans (mul_le_mul (hb k) (h₃ v) (norm_nonneg _) hBNonneg20))

theorem inner_pow_eq_inner_adjoint_pow (ad : ∀ u v, ⟪c u, v⟫_ℂ = ⟪u, c' v⟫_ℂ) (j : ℕ) (u v : S) : ⟪(c ^ j) u, v⟫_ℂ = ⟪u, (c' ^ j) v⟫_ℂ := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih => rw [pow_succ c, pow_succ' c', Module.End.mul_apply, Module.End.mul_apply, ih, ad]

theorem pow_mul_cutoff_eq_cutoff_sub_mul_pow (z : π 0 = 0) (s : ∀ k, c * π (k + 1) = π k * c) (j n : ℕ) : c ^ j * π n = π (n - j) * c ^ j := by
  have a : ∀ n, c * π n = π (n - 1) * c := fun n => by
    rcases n with _ | n
    · simp [z]
    · exact s n
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, a, mul_assoc, Nat.sub_sub]

theorem up (s : ∀ k, c' * π k = π (k + 1) * c') (j n : ℕ) : c' ^ j * π n = π (n + j) * c' ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, s, mul_assoc, add_assoc]

theorem prob {p : Module.End ℂ S} (hSelfAdj2 : ∀ u v, ⟪p u, v⟫_ℂ = ⟪u, p v⟫_ℂ) (id : p * p = p) (u : S) : ⟪p u, u⟫_ℂ = ⟪p u, p u⟫_ℂ := by
  rw [← hSelfAdj2, ← Module.End.mul_apply, id]

theorem norm_add_inner_self_eq_add_norm_sq (x y : S) : ‖⟪x, x⟫_ℂ + ⟪y, y⟫_ℂ‖ = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← RCLike.ofReal_add, RCLike.norm_of_nonneg (by positivity)]

theorem fin {v y : ℕ → S} {C C' : ℝ} (p : 0 ≤ C) (p' : 0 ≤ C') (h : ∀ k, ‖v k‖ ≤ C' * (1 + ‖Q (v k)‖ + ‖y k‖))
    (e : ∀ k, ‖Q (v k)‖ ^ 2 + ‖y k‖ ^ 2 ≤ C * (‖v k‖ + ‖Q (v k)‖)) : GraphBoundedSequence Q v := by
  have s : ∀ k, ‖Q (v k)‖ + ‖y k‖ ≤ 2 * (C * (C' + 1)) + 1 := fun k => by
    have a := norm_nonneg (Q (v k))
    have b := norm_nonneg (y k)
    have d : ‖Q (v k)‖ ^ 2 + ‖y k‖ ^ 2 ≤ C * (C' + 1) * (1 + ‖Q (v k)‖ + ‖y k‖) :=
      (e k).trans ((mul_le_mul_of_nonneg_left (by linarith [h k]) p).trans_eq (mul_assoc _ _ _).symm)
    have D : 0 ≤ C * (C' + 1) := by positivity
    generalize C * (C' + 1) = D' at d D
    by_contra! l
    nlinarith [sq_nonneg (‖Q (v k)‖ - ‖y k‖)]
  exact ⟨⟨C' * (1 + (2 * (C * (C' + 1)) + 1)), fun k => (h k).trans (mul_le_mul_of_nonneg_left (by linarith [s k]) p')⟩, _, fun k =>
    (le_add_of_nonneg_right (norm_nonneg _)).trans (s k)⟩

theorem graph_bounded_ladder_pow (h : GraphBoundedFamily Q B) (cl : ∀ X ∈ B, c * X - X * c ∈ B ∧ c' * X - X * c' ∈ B) (ad : ∀ u v, ⟪c u, v⟫_ℂ = ⟪u, c' v⟫_ℂ) (q : ∀ u v, ⟪Q u, v⟫_ℂ = ⟪u, Q v⟫_ℂ)
    (mQ : Q ∈ B) (hMem8 : c ∈ B) (hSelfAdj2 : ∀ k u v, ⟪π k u, v⟫_ℂ = ⟪u, π k v⟫_ℂ) (id : ∀ k, π k * π k = π k) (z : π 0 = 0) (s : ∀ k, c * π (k + 1) = π k * c)
    (s' : ∀ k, c' * π k = π (k + 1) * c') {m : ℕ} {f : S} {u : ℕ → S} (fx : ∀ k, π k (u k) = u k)
    (eq : ∀ k w, π k w = w → ⟪Q (Q (u k)) + π m (u k), w⟫_ℂ = ⟪f, w⟫_ℂ) (u0 : GraphBoundedSequence Q u) (j : ℕ) : GraphBoundedSequence Q fun k => (c ^ j) (u k) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  rcases j with _ | j
  · exact u0
  obtain ⟨b, hb⟩ : NormBoundedSequence fun k => (c ^ (j + 1)) (u k) := by simpa only [pow_succ', Module.End.mul_apply] using (ih j j.lt_succ_self).bounded_apply_of_mem h hMem8
  generalize j + 1 = j at ih hb
  obtain ⟨r, hr⟩ := bounded_pow_commutator h (fun X m => (cl X m).1) j Q mQ u ih
  obtain ⟨C, p, hC⟩ := adjoint_pow_commutator_bound h (fun X m => (cl X m).2) ad j Q mQ (fun k => Q (u k)) fun l w =>
    (bounded_pow_commutator h (fun X m => (cl X m).1) l Q mQ u fun l' w' => ih l' (w'.trans w)).add (ih l w).2 fun k => (sub_add_cancel _ _).symm
  have hBNonneg20 := (norm_nonneg _).trans (hb 0)
  have hRNonneg := (norm_nonneg _).trans (hr 0)
  refine fin (y := fun k => π (m - j) ((c ^ j) (u k))) (C := ‖(c ^ j) f‖ + C + r) (by positivity) hBNonneg20
    (fun k => (hb k).trans (le_mul_of_one_le_right hBNonneg20 (by linarith [norm_nonneg (Q ((c ^ j) (u k))), norm_nonneg (π (m - j) ((c ^ j) (u k)))]))) fun k => ?_
  have d : ∀ n x, (c ^ j) (π n x) = π (n - j) ((c ^ j) x) := fun n x => DFunLike.congr_fun (pow_mul_cutoff_eq_cutoff_sub_mul_pow z s j n) x
  have v1 := d k (u k)
  rw [fx] at v1
  have h1 := hC k ((c ^ j) (u k))
  have h2 : ‖(c ^ j) (Q (u k)) - Q ((c ^ j) (u k))‖ ≤ r := hr k
  have e := eq k ((c' ^ j) ((c ^ j) (u k))) (by
    rcases le_total k j with l | l
    · rw [v1, Nat.sub_eq_zero_of_le l, z]
      simp
    · have : (c' ^ j) (π (k - j) ((c ^ j) (u k))) = π (k - j + j) ((c' ^ j) ((c ^ j) (u k))) := DFunLike.congr_fun (up s' j (k - j)) _
      rw [← v1, Nat.sub_add_cancel l] at this
      exact this.symm)
  rw [inner_add_left, q, ← inner_pow_eq_inner_adjoint_pow ad j (π m (u k)), d, prob (hSelfAdj2 _) (id _), ← inner_pow_eq_inner_adjoint_pow ad j f] at e
  clear v1
  generalize (c ^ j) (u k) = v at *
  have e' : ⟪Q v, Q v⟫_ℂ + ⟪π (m - j) v, π (m - j) v⟫_ℂ = ⟪(c ^ j) f, v⟫_ℂ - (⟪Q (u k), Q ((c' ^ j) v)⟫_ℂ - ⟪(c ^ j) (Q (u k)), Q v⟫_ℂ) -
      ⟪(c ^ j) (Q (u k)) - Q v, Q v⟫_ℂ := by
    rw [← e, inner_sub_left]
    ring
  rw [← norm_add_inner_self_eq_add_norm_sq, e', add_mul, add_mul]
  exact norm_sub_le_of_le (norm_sub_le_of_le ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _))) h1)
    ((norm_inner_le_norm _ _).trans (mul_le_mul h2 (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _) hRNonneg))

theorem exists_cutoff_norm_bound {ι : Type} [Fintype ι] {c : ι → Module.End ℂ S} (h : GraphBoundedFamily Q B) (hMem8 : ∀ i, c i ∈ B) (g : ∀ (k : ℕ) u, k * ‖u - π k u‖ ^ 2 ≤ ∑ i, ‖c i u‖ ^ 2) :
    ∃ m, ∀ u, ‖u‖ ≤ 2 * (‖Q u‖ + ‖π m u‖) := by
  choose C p hC using fun i => h _ (hMem8 i)
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * ∑ i, C i ^ 2)
  have m0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  refine ⟨m, fun u => ?_⟩
  have a : ∑ i, ‖c i u‖ ^ 2 ≤ (∑ i, C i ^ 2) * (‖u‖ + ‖Q u‖) ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (hC i u) 2).trans_eq (mul_pow _ _ _)
  have b : (2 * ‖u - π m u‖) ^ 2 ≤ (‖u‖ + ‖Q u‖) ^ 2 := le_of_mul_le_mul_left (by
    nlinarith [g m u, mul_le_mul_of_nonneg_right hm.le (sq_nonneg (‖u‖ + ‖Q u‖))]) m0
  have d := le_of_sq_le_sq b (by positivity)
  linarith [norm_sub_norm_le u (π m u), norm_nonneg (Q u)]

theorem exists_projected_weak_solution {p T : Module.End ℂ S} [FiniteDimensional ℂ (LinearMap.range p)] (hSelfAdj2 : ∀ u v, ⟪p u, v⟫_ℂ = ⟪u, p v⟫_ℂ) (id : p * p = p)
    (pos : ∀ u, ⟪T u, u⟫_ℂ = 0 → u = 0) (f : S) : ∃ u, p u = u ∧ ∀ w, p w = w → ⟪T u, w⟫_ℂ = ⟪f, w⟫_ℂ := by
  have fx : ∀ u : LinearMap.range p, p u = u := fun ⟨_, x, rfl⟩ => DFunLike.congr_fun id x
  let L : Module.End ℂ (LinearMap.range p) := p.rangeRestrict ∘ₗ T ∘ₗ (LinearMap.range p).subtype
  have i : Function.Injective L := (injective_iff_map_eq_zero L).2 fun u z => Subtype.ext (pos u (by
    have : p (T u) = 0 := congrArg Subtype.val z
    rw [← congrArg (⟪T u, ·⟫_ℂ) (fx u), ← hSelfAdj2, this, inner_zero_left]))
  obtain ⟨u, e⟩ := LinearMap.injective_iff_surjective.1 i (p.rangeRestrict f)
  have e' : p (T u) = p f := congrArg Subtype.val e
  exact ⟨u, fx u, fun w k => by rw [← k, ← hSelfAdj2, e', hSelfAdj2]⟩

theorem apply_limit_eq_of_projected_equations {T : Module.End ℂ S} (t : ∀ u v, ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ) (id : ∀ j k, j ≤ k → π k * π j = π j) (l : ∀ u, Tendsto (fun k => π k u) atTop (𝓝 u))
    {f v : S} {u : ℕ → S} {σ : ℕ → ℕ} (eq : ∀ k w, π k w = w → ⟪T (u k), w⟫_ℂ = ⟪f, w⟫_ℂ) (s : StrictMono σ) (h : Tendsto (u ∘ σ) atTop (𝓝 v)) : T v = f := by
  refine ext_inner_right ℂ fun z => tendsto_nhds_unique (tendsto_const_nhds.inner (l z)) ((tendsto_const_nhds.inner (l z)).congr fun j => ?_)
  rw [t]
  refine tendsto_nhds_unique tendsto_const_nhds ((h.inner tendsto_const_nhds).congr' ((eventually_ge_atTop j).mono fun k w => ?_))
  exact (t _ _).symm.trans (eq _ _ (DFunLike.congr_fun (id j _ (w.trans (s.id_le k))) z))

end SmoothHypersurfaces2.OperatorModel.GraphBoundedness

open SmoothHypersurfaces2.OperatorModel.GraphBoundedness in
theorem SmoothHypersurfaces2.OperatorModel.exists_coercive_surjective_cutoff : SmoothHypersurfaces2.OperatorModel.CutoffCoerciveSurjectivity := by
  intro ι S _ _ _ _ c c' π Q B A T M q mQ hMem8 cl b
  have h : GraphBoundedFamily Q B := fun X m => (b X m).elim fun C hC => ⟨|C|, abs_nonneg C, fun u => (hC u).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩
  obtain ⟨m, hm⟩ := exists_cutoff_norm_bound h hMem8 T.cutoffTail
  have id := fun k => (A.idem k k le_rfl).1
  have e : ∀ u, ‖⟪(Q * Q + π m) u, u⟫_ℂ‖ = ‖Q u‖ ^ 2 + ‖π m u‖ ^ 2 := fun u => by
    rw [LinearMap.add_apply, Module.End.mul_apply, inner_add_left, q, prob (A.symm m) (id m), norm_add_inner_self_eq_add_norm_sq]
  refine ⟨m, 2, hm, fun f => ?_⟩
  choose u fx eq using fun k => @exists_projected_weak_solution S _ _ (π k) (Q * Q + π m) (T.fin k) (A.symm k) (id k) (fun u z => by
    have := e u
    rw [z, norm_zero] at this
    have a : ‖Q u‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖Q u‖, sq_nonneg ‖π m u‖])
    have a' : ‖π m u‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖Q u‖, sq_nonneg ‖π m u‖])
    exact norm_le_zero_iff.1 (by linarith [hm u])) f
  have u0 : GraphBoundedSequence Q u := fin (y := fun k => π m (u k)) (norm_nonneg f) zero_le_two (fun k => by linarith [hm (u k)]) fun k => by
    rw [← e, eq k _ (fx k)]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _))
  obtain ⟨v, σ, s, t⟩ := M u u0.1 fun i j =>
    (graph_bounded_ladder_pow h (fun X w => cl X w i) (A.adj i) q mQ (hMem8 i) A.symm id A.zero (A.shift i) (A.shift' i) fx eq u0 j).1
  refine ⟨v, apply_limit_eq_of_projected_equations (fun x y => ?_) (fun j k w => (A.idem j k w).2) T.lim eq s t⟩
  rw [LinearMap.add_apply, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, inner_add_left, inner_add_right, q, q, A.symm]
