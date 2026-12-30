import PCurvature.StepanovMethod.PairPolynomials
import PCurvature.StepanovMethod.RationalFunctionZeros

noncomputable section
namespace PCurvatureTheory.Stepanov
open Polynomial Submodule
open scoped PowerSeries

variable {O ι k E : Type} [CommRing O] [Field k] [Field E] [Algebra k E]

structure Fraction (Z : Matrix ι ι k⟦X⟧) (n : ℕ) where
  d : k[X]
  G : Matrix ι ι k[X]
  d_ne : d ≠ 0
  degree_d : d.natDegree ≤ n
  degree_G (i j) : (G i j).natDegree ≤ n
  eq (i j) : d * Z i j = G i j

variable (O ι) in
def linear : Submodule O[X] (Poly O ι) := span O[X] (insert 1 (Set.range fun k : ι × ι => .X (.z k.1 k.2)))

def bounded (g : O →+* k) (c j s : ℕ) : Submodule O[X] (Poly O ι) where
  carrier := {f | ∃ e, ∀ (Q Z) (F : Fraction Z (c * Q)), ∃ n : k[X],
    (F.d : k⟦X⟧) ^ j * ev (PowerSeries.C.comp g) .X (.X ^ Q - .X) Z f = n ∧ n.natDegree ≤ e + s * Q}
  zero_mem' := ⟨0, fun _ _ _ => ⟨0, by simp⟩⟩
  add_mem' := fun ⟨e, h⟩ ⟨e', h'⟩ => ⟨e + e', fun Q Z F => by
    obtain ⟨n, h1, h2⟩ := h Q Z F
    obtain ⟨n', h3, h4⟩ := h' Q Z F
    exact ⟨n + n', by simp [mul_add, h1, h3], natDegree_add_le_of_degree_le (by omega) (by omega)⟩⟩
  smul_mem' a _ := fun ⟨e, h⟩ => ⟨(a.map g).natDegree + e, fun Q Z F => by
    obtain ⟨n, h1, h2⟩ := h Q Z F
    refine ⟨a.map g * n, ?_, natDegree_mul_le.trans (by omega)⟩
    rw [Algebra.smul_def, map_mul, ev_coe, mul_left_comm, h1, Polynomial.coe_mul]⟩

variable {g : O →+* k} {c j s j' s' : ℕ} {U V : Submodule O[X] (Poly O ι)}

theorem mul_le_bounded (hU : U ≤ bounded g c j s) (hV : V ≤ bounded g c j' s') : U * V ≤ bounded g c (j + j') (s + s') := by
  refine mul_le.2 fun a ha b hb => ?_
  obtain ⟨e, h⟩ := hU ha
  obtain ⟨e', h'⟩ := hV hb
  refine ⟨e + e', fun Q Z F => ?_⟩
  obtain ⟨n, h1, h2⟩ := h Q Z F
  obtain ⟨n', h3, h4⟩ := h' Q Z F
  exact ⟨n * n', by rw [Polynomial.coe_mul, ← h1, ← h3, map_mul]; ring, natDegree_mul_le.trans (by linarith)⟩

theorem one_mem_bounded : (1 : Poly O ι) ∈ bounded g c 0 s := ⟨0, fun _ _ _ => ⟨1, by simp⟩⟩

theorem pow_le_bounded (hU : U ≤ bounded g c j s) : ∀ n, U ^ n ≤ bounded g c (j * n) (s * n)
  | 0 => one_le.2 one_mem_bounded
  | n + 1 => mul_le_bounded (pow_le_bounded hU n) hU

theorem le_bounded (g : O →+* k) (c b δ : ℕ) : span O[X] {1, .X .w} ^ b * linear O ι ^ δ ≤ bounded g c δ (b + c * δ) := by
  have h1 : span O[X] {(1 : Poly O ι), .X .w} ≤ bounded g c 0 1 := span_le.2 (Set.pair_subset one_mem_bounded
    ⟨1, fun Q _ _ => ⟨X ^ Q - X, by simp, (natDegree_sub_le _ _).trans (by simp)⟩⟩)
  have h2 : linear O ι ≤ bounded g c 1 c := span_le.2 (Set.insert_subset ⟨0, fun _ _ F => ⟨F.d, by simp [F.degree_d]⟩⟩
    (Set.range_subset_iff.2 fun k => ⟨0, fun _ _ F => ⟨F.G k.1 k.2, by simp [F.degree_G, F.eq]⟩⟩))
  simpa using mul_le_bounded (pow_le_bounded h1 b) (pow_le_bounded h2 δ)

theorem Fraction.value {Z : Matrix ι ι k⟦X⟧} {n} (F : Fraction Z n) {α : E} {Q : ℕ} (hα : α ^ Q = α) (hd : aeval α F.d ≠ 0) (g : O →+* k) (f) :
    Value α (ev (PowerSeries.C.comp g) .X (.X ^ Q - .X) Z f) (ev ((algebraMap k E).comp g) α 0 ((aeval α F.d)⁻¹ • F.G.map (aeval α)) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using Value.coe α (C (g a))
  | add f f' h h' => simpa using h.add h'
  | mul_X f v h =>
    rw [map_mul, map_mul]
    refine h.mul ?_
    cases v with
    | x => simpa using Value.coe α (X : k[X])
    | w => exact ⟨1, X ^ Q - X, by simp [hα]⟩
    | z i j => exact ⟨F.d, F.G i j, by simp [hd, F.eq]⟩

variable [Fintype ι] [DecidableEq ι]

def tr : Poly O ι := ∑ i, .X (.z i i)

omit [DecidableEq ι] in
theorem ev_tr {B : Type} [CommRing B] [Algebra ℤ B] (g : O →+* B) (x w) (Z : Matrix ι ι B) (u : ℤ[X]) :
    ev g x w Z (aeval tr u) = aeval Z.trace u := by
  rw [aeval_def, aeval_def, hom_eval₂]
  exact congrArg₂ (eval₂ · · u) (RingHom.ext_int _ _) (by simp [tr, Matrix.trace])

variable (E) in
def Kills (u : ℤ[X]) (Y : Matrix ι ι k⟦X⟧) (c p : ℕ) [Fact p.Prime] : Prop :=
  ∃ s : Finset E, ∃ᶠ n in .atTop, ∃ F : Fraction (Y * Y⁻¹.map (PowerSeries.expand (p ^ n) (NeZero.ne _))) (c * p ^ n),
    ∀ α ∉ s, α ^ p ^ n = α → aeval α F.d ≠ 0 ∧ aeval ((aeval α F.d)⁻¹ • F.G.map (aeval α)).trace u = 0

theorem Kills.eq_zero {p : ℕ} [Fact p.Prime] [CharP k p] [CharP E p] [IsAlgClosed E] {u} {Y : Matrix ι ι k⟦X⟧} (h : Kills E u Y c p)
    {q : O[X]} {A : Matrix ι ι O[X]} (hq : q.map g ≠ 0)
    (hY : ∀ i j, (q.map g : k[X]) * PowerSeries.derivative (Y i j) = ∑ l, ((A i l).map g : k[X]) * Y l j)
    {b δ : ℕ} {f} (hf : f ∈ span O[X] {1, .X .w} ^ b * linear O ι ^ δ) (hp : b + c * δ < p)
    (hJ : ∀ i ≤ b + c * δ, (der q A)^[i] f ∈ RingHom.ker (generic g Y) ⊔ .span {.X .w} ⊔ .span {aeval tr u}) :
    generic g Y f = 0 := by
  classical
  by_contra h0
  obtain ⟨s, hs⟩ := h
  obtain ⟨e, he⟩ := le_bounded g c b δ hf
  let t := s ∪ ((q.map g).aroots E).toFinset
  obtain ⟨n, ⟨F, hF⟩, hn, hne, hQ⟩ := (hs.and_eventually ((Filter.eventually_ne_atTop 0).and
    ((tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt).eventually
      ((pair_ne_zero h0).and (Filter.eventually_gt_atTop (e + t.card * (b + c * δ + 1))))))).exists
  obtain ⟨N, hN, hdeg⟩ := he _ _ F
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (pow_ne_zero _ (by simpa using F.d_ne)) 
      (by simpa only [pair, RingHom.id_comp, RingHom.coe_id, Matrix.map_id, id, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        PowerSeries.expand_X] using hne (NeZero.ne _)) (hN.trans Polynomial.coe_zero)
  have const (y : k⟦X⟧) : PowerSeries.derivative (PowerSeries.expand (p ^ n) (NeZero.ne _) y) = 0 := by
    ext i
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_expand]
    split_ifs with hi
    · rw [← Nat.cast_succ, (CharP.cast_eq_zero_iff k p _).2 ((dvd_pow_self p hn).trans hi)]; simp
    · simp
  have conj := ev_der (g := g) (q := q) (A := A) (z := .X ^ p ^ n) (Z := Y * Y⁻¹.map (PowerSeries.expand (p ^ n) (NeZero.ne _)))
    (by simpa only [PowerSeries.expand_X] using const .X) fun i j => by
      simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, Derivation.leibniz, const, smul_eq_mul, mul_zero, zero_add,
        Finset.mul_sum, mul_left_comm ((q.map g : k[X]) : k⟦X⟧), hY]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have := degree_ge p (map_ne_zero (f := algebraMap k E) hN0) (s := t) (M := b + c * δ + 1) hn fun α ht hα => by
    obtain ⟨hd, hu⟩ := hF α (fun h => ht (Finset.mem_union_left _ h)) hα
    refine pow_dvd_of_values (q := q.map g) (d := F.d ^ δ)
      (fun h => ht (Finset.mem_union_right _ (Multiset.mem_toFinset.2 (mem_aroots.2 ⟨hq, h⟩)))) (by simp [hd])
      (by rw [Polynomial.coe_pow]; exact hN)
      (fun i hi h0 h => h0 (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff E p i).1 h) (by omega))) fun i hi => ?_
    have val := F.value hα hd g
    rw [← Function.Semiconj.iterate_right (gb := fun y : k⟦X⟧ => (q.map g : k[X]) * PowerSeries.derivative y) conj i f]
    convert val ((der q A)^[i] f)
    refine Eq.symm (RingHom.mem_ker.1 (SetLike.le_def.1 (sup_le (sup_le (fun a ha => ?_) ?_) ?_) (hJ i (by omega))))
    · have h1 : ev (PowerSeries.C.comp g) .X (.X ^ p ^ n - .X) (Y * Y⁻¹.map (PowerSeries.expand (p ^ n) (NeZero.ne _))) a = (0 : k[X]) := by
        simpa [pair] using pair_eq_zero ha (.id k _) (PowerSeries.expand (p ^ n) (NeZero.ne _))
      exact (h1 ▸ val a).eq.symm.trans (map_zero _)
    · simp [Ideal.span_le]
    · rwa [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, ev_tr]
  rw [natDegree_map] at this
  linarith

end PCurvatureTheory.Stepanov
