import PCurvature.DifferentialEquations.Charts
import PCurvature.Hull.Statement

namespace PCurvatureTheory.Universal
open Filter Topology Real Metric Polynomial

variable {P : Finset ℂ} {ν : ℕ} {Γ : Type} [Group Γ]

structure Disc (P : Finset ℂ) (ν : ℕ) where
  c : ℂ
  r : ℝ
  pos : 0 < r
  le_one : r ≤ 1
  subset : closedBall c (6 * r) ⊆ (Chart.at P c).set
  weight : ∀ z ∈ closedBall c r, pole P z ^ (ν + 2) ≤ pole P c ^ (ν + 3) ∧ pole P c ^ (ν + 3) ≤ pole P z ^ (ν + 4)

namespace Disc

noncomputable abbrev chart (a : Disc P ν) : Chart P := .at P a.c

def set (a : Disc P ν) (k : ℝ) : Set ℂ := closedBall a.c (k * a.r)

theorem set_one (a : Disc P ν) : a.set 1 = closedBall a.c a.r := by rw [set, one_mul]

theorem mono (a : Disc P ν) {k l : ℝ} {z} (hz : z ∈ a.set k) (h : k ≤ l := by norm_num) : z ∈ a.set l :=
  closedBall_subset_closedBall (mul_le_mul_of_nonneg_right h a.pos.le) hz

theorem exists_centre (ν : ℕ) {c : ℂ} (h : c ∉ P) : ∃ a : Disc P ν, a.c = c := by
  have lt (n : ℕ) : pole P c ^ n < pole P c ^ (n + 1) := pow_lt_pow_right₀ (one_lt_two.trans_le (two_le_pole P c)) n.lt_succ_self
  have t (n : ℕ) := (continuousAt_pole h).tendsto.pow n
  obtain ⟨r, hr, H⟩ := nhds_basis_closedBall.eventually_iff.1
    ((((t _).eventually_le_const (lt (ν + 2))).and ((t _).eventually_const_le (lt (ν + 3)))).and (Chart.mem_nhds (Chart.mem_at h)))
  have := min_le_left (r / 6) 1
  exact ⟨⟨c, min (r / 6) 1, by positivity, min_le_right .., fun z hz => (H (closedBall_subset_closedBall (by linarith) hz)).2,
    fun z hz => (H (closedBall_subset_closedBall (by linarith) hz)).1⟩, rfl⟩

theorem exists_between (a b : Disc P ν) (h : (a.set 1 ∩ b.set 1).Nonempty) : ∃ d : Disc P ν, a.set 1 ∩ b.set 1 ⊆ d.set 1 ∧ d.set 1 ⊆ a.set 3 ∩ b.set 3 := by
  wlog le : a.r ≤ b.r generalizing a b
  · simpa only [Set.inter_comm] using this b a (Set.inter_comm .. ▸ h) (le_of_not_ge le)
  obtain ⟨y, ha, hb⟩ := h
  refine ⟨a, Set.inter_subset_left, fun z hz => ⟨a.mono hz, ?_⟩⟩
  simp only [set, mem_closedBall] at *
  linarith [dist_triangle4 z a.c y b.c, dist_comm y a.c]

end Disc

structure IsMember (s : Cochain P Γ) (Z : Finset (Disc P ν)) (W : Finset Γ) (k ε : ℝ) (N : ℕ) (f : Z → Γ → ℂ[X]) : Prop where
  zero (a) : ∀ g ∉ W, f a g = 0
  le (a : Z) : ∀ g ∈ W, ∀ z ∈ a.1.set 1, ‖(f a g).eval z‖ ≤ (pole P a.1.c ^ (ν + 3)) ^ N
  near (a b : Z) (g) : ∀ z ∈ a.1.set k ∩ b.1.set k, ‖(f a (s a.1.chart b.1.chart * g)).eval z - (f b g).eval z‖ ≤ ε ^ N

def Short (m N : ℕ) (p : ℂ[X]) : Prop := p.natDegree ≤ m * N ∧ ∀ k, ‖p.coeff k‖ ≤ (m : ℝ) ^ N

theorem short_zero (m N : ℕ) : Short m N 0 := by simp [Short]

theorem exists_border (s : Cochain P Γ) (W : Finset Γ) : ∃ T : Finset Γ, W ⊆ T ∧ ∀ i j g, s i j * g ∈ W → g ∈ T := by
  classical
  exact ⟨W ∪ Finset.univ.biUnion fun p : _ × _ => W.image ((s p.1 p.2)⁻¹ * ·), Finset.subset_union_left,
    fun i j g h => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _, Finset.mem_image.2 ⟨_, h, by simp⟩⟩)⟩

theorem exists_box {W I J : Type} [Finite I] [Fintype J] (out : W → J) (m : ℕ) (d : I → Disc P ν) (β : I → NNReal) (A : I → J → ℤ) :
    ∃ (B : Hull.Box W Unit) (A' : B.I → B.J → ℤ), ∀ n N (b : W → Fin n → ℂ), (fun k => b k.1 (k.2 ())) ∈ B.body (fun i j => A' i j) n N ↔
      ∃ f : J → ℂ[X], (∀ j, Short m N (f j)) ∧ (∀ i, ∀ z ∈ (d i).set 1, ‖∑ j, A i j * (f j).eval z‖ ≤ (β i : ℝ) ^ N) ∧ ∀ g k, b g k = (f (out g)).coeff k := by
  have := Fintype.ofFinite I
  refine ⟨⟨I, J, out, fun _ _ => m, m, fun i _ => (d i).c, fun i _ => (d i).r, fun i _ => (d i).pos, β⟩, A, fun n N b => ?_⟩
  obtain ⟨q, onto, coeff, eval⟩ : ∃ q : ℂ[X] → MvPolynomial Unit ℂ, q.Surjective ∧ (∀ p k, (q p).coeff k = p.coeff (k ())) ∧ ∀ p z, (q p).eval z = p.eval (z ()) :=
    ⟨_, (MvPolynomial.uniqueAlgEquiv ℂ Unit).symm.surjective, MvPolynomial.coeff_uniqueAlgEquiv_symm ℂ, fun _ _ => MvPolynomial.eval₂_uniqueAlgEquiv_symm⟩
  have all (Q : ℕ → Prop) : (∀ k : Unit →₀ ℕ, Q (k ())) ↔ ∀ k, Q k := ⟨fun h k => by simpa using h (.single () k), fun h _ => h _⟩
  have deg (p) : (q p).degreeOf () ≤ (m : ℝ) * N ↔ p.natDegree ≤ m * N := by
    norm_cast
    simp only [MvPolynomial.degreeOf_le_iff, MvPolynomial.mem_support_iff, coeff, natDegree_le_iff_coeff_eq_zero]
    exact (all fun k => p.coeff k ≠ 0 → k ≤ m * N).trans (forall_congr' fun k => by rw [not_imp_comm, not_le])
  refine onto.comp_left.exists.trans (exists_congr fun f => ?_)
  simp only [Function.comp_apply, coeff, eval, NNReal.coe_natCast, Disc.set_one, mem_closedBall]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨fun j => ⟨(deg _).1 (h₁ j ()), (all _).1 (h₂ j)⟩, fun i z h => h₃ i (fun _ => z) fun _ => h, fun g k => h₄ g fun _ => k⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨fun j _ => (deg _).2 (h₁ j).1, fun j _ => (h₁ j).2 _, fun i z h => h₂ i _ (h ()), fun g k => h₃ g _⟩⟩

theorem exists_box_members (s : Cochain P Γ) (Z : Finset (Disc P ν)) (o : Z) (W : Finset Γ) {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) :
    ∃ (B : Hull.Box W Unit) (A : B.I → B.J → ℤ), ∀ n N (b : W → Fin n → ℂ),
      ((fun k => b k.1 (k.2 ())) ∈ B.body (fun i j => A i j) n N → ∃ f, IsMember s Z W 1 ε N f ∧ ∀ g k, b g k = (f o g).coeff k) ∧
      ∀ f, IsMember s Z W 3 ε N f → (∀ a g, Short m N (f a g)) → (∀ g k, b g k = (f o g).coeff k) →
        (fun k => b k.1 (k.2 ())) ∈ B.body (fun i j => A i j) n N := by
  classical
  obtain ⟨T, hW, hT⟩ := exists_border s W
  let Pair := {p : Z × Z // (p.1.1.set 1 ∩ p.2.1.set 1).Nonempty}
  choose d hd using fun p : Pair => Disc.exists_between _ _ p.2
  let δ (a : Z) (g : Γ) (j : Z × W) : ℤ := if h : g ∈ W then if j = (a, ⟨g, h⟩) then 1 else 0 else 0
  let ext (f : Z × W → ℂ[X]) (a : Z) (g : Γ) := if h : g ∈ W then f (a, ⟨g, h⟩) else 0
  have sum (f : Z × W → ℂ[X]) (a g z) : ∑ j, (δ a g j : ℂ) * (f j).eval z = (ext f a g).eval z := by by_cases h : g ∈ W <;> simp [δ, ext, h]
  obtain ⟨B, A, H⟩ := exists_box (I := Z × W ⊕ Pair × T) (fun g : W => (o, g)) m (Sum.elim (·.1.1) (d ·.1))
    (Sum.elim (fun i => .mk (pole P i.1.1.c ^ (ν + 3)) (pow_nonneg (pole_pos ..).le _)) fun _ => .mk ε hε)
    (Sum.elim (fun i => δ i.1 i.2) fun i j => δ i.1.1.1 (s i.1.1.1.1.chart i.1.1.2.1.chart * i.2) j - δ i.1.1.2 i.2 j)
  refine ⟨B, A, fun n N b => ?_⟩
  simp only [H, Sum.forall, Sum.elim_inl, Sum.elim_inr, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, sum, NNReal.coe_mk]
  constructor
  · rintro ⟨f, -, ⟨h₁, h₂⟩, h₃⟩
    refine ⟨ext f, ⟨fun a g h => dite_eq_right h, fun a g h => h₁ (a, ⟨g, h⟩), fun a b g z hz => ?_⟩, by simpa [ext] using h₃⟩
    by_cases h : g ∈ T
    · exact h₂ (⟨(a, b), z, hz⟩, ⟨g, h⟩) z ((hd _).1 hz)
    · simp [ext, mt (hT _ _ g) h, mt (@hW g) h, hε]
  · intro f hf short eq
    have : ext (fun j => f j.1 j.2) = f := by funext a g; by_cases h : g ∈ W <;> simp [ext, h, hf.zero]
    refine ⟨fun j => f j.1 j.2, fun _ => short _ _, ?_, eq⟩
    rw [this]
    exact ⟨fun i => hf.le _ _ i.2.2, fun i z hz => hf.near _ _ _ z ((hd _).2 hz)⟩

end PCurvatureTheory.Universal
