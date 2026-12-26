import Conjectures.PlanarPathPairableRoutingStepsA
import Conjectures.PlanarPathPairableRoutingStepsB

namespace PlanarPathPairableFourRouting

theorem step_exists (S D : V → V → ℕ) (h : Inv S D) (a b : V) (hab : a < b) (hD : 0 < D a b) :
    ∃ p : List V, p.Nodup ∧ p.head? = some a ∧ p.getLast? = some b ∧
      (∀ u v, u ≠ v → edgeUse p u v ≤ S u v) ∧ Inv (upd S p) (updD D a b) := by
  fin_cases a <;> fin_cases b <;> simp at hab <;> simp only [Fin.isValue, Fin.reduceFinMk] at hD ⊢
  · exact step01 S D h hD
  · exact step02 S D h hD
  · exact step03 S D h hD
  · exact step12 S D h hD
  · exact step13 S D h hD
  · exact step23 S D h hD

theorem toInv (S D : V → V → ℕ) (hS : ∀ u v, S u v = S v u) (hSl : ∀ v, S v v = 0)
    (hD : ∀ u v, D u v = D v u) (hDl : ∀ v, D v v = 0)
    (hcut : ∀ X : V → Bool, cut D X ≤ cut S X)
    (heven : ∀ v, Even (∑ u, (S v u + D v u))) : Inv S D := by
  have c0 := hcut (fun v => decide (v = 0))
  have c1 := hcut (fun v => decide (v = 1))
  have c2 := hcut (fun v => decide (v = 2))
  have c3 := hcut (fun v => decide (v = 3))
  have c4 := hcut (fun v => decide (v = 0 ∨ v = 1))
  have c5 := hcut (fun v => decide (v = 0 ∨ v = 2))
  have c6 := hcut (fun v => decide (v = 0 ∨ v = 3))
  have e0 := heven 0
  have e1 := heven 1
  have e2 := heven 2
  have e3 := heven 3
  simp [cut, Fin.sum_univ_four, Nat.even_iff] at c0 c1 c2 c3 c4 c5 c6 e0 e1 e2 e3
  have s0 := hSl 0
  have s1 := hSl 1
  have s2 := hSl 2
  have s3 := hSl 3
  have d0 := hDl 0
  have d1 := hDl 1
  have d2 := hDl 2
  have d3 := hDl 3
  have sy1 := hS 1 0
  have sy2 := hS 2 0
  have sy3 := hS 3 0
  have sy4 := hS 2 1
  have sy5 := hS 3 1
  have sy6 := hS 3 2
  have dy1 := hD 1 0
  have dy2 := hD 2 0
  have dy3 := hD 3 0
  have dy4 := hD 2 1
  have dy5 := hD 3 1
  have dy6 := hD 3 2
  refine ⟨hS, hSl, hD, hDl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold CI; omega
  · omega
  · omega
  · omega
  · omega

/-- Total demand. -/
def total (D : V → V → ℕ) : ℕ := ∑ x : V × V, D x.1 x.2

theorem total_upd_lt {D : V → V → ℕ} (a b : V) (hab : a < b) (hD : 0 < D a b) :
    total (updD D a b) < total D := by
  unfold total
  apply Finset.sum_lt_sum
  · intro x _
    simp only [updD]
    omega
  · refine ⟨(a, b), Finset.mem_univ _, ?_⟩
    simp only [updD]
    have : ¬ (b = a) := by intro h; subst h; exact lt_irrefl _ hab
    simp [this]
    omega

theorem isPair_eq (p : List V) (a b x y : V) (hab : a < b) (hxy : x < y)
    (h1 : p.head? = some a) (h2 : p.getLast? = some b) :
    isPair p x y = decide (x = a ∧ y = b) := by
  unfold isPair
  rw [h1, h2]
  by_cases hx : x = a ∧ y = b
  · obtain ⟨rfl, rfl⟩ := hx; simp
  · simp only [Option.some.injEq]
    have h5 : ¬ (a = y ∧ b = x) := by
      rintro ⟨h3, h4⟩
      subst h3; subst h4
      exact absurd (lt_trans hab hxy) (lt_irrefl _)
    have h6 : ¬ (a = x ∧ b = y) := fun h => hx ⟨h.1.symm, h.2.symm⟩
    simp [h5, h6, hx]

theorem route_aux : ∀ n : ℕ, ∀ S D : V → V → ℕ, Inv S D → total D = n →
    ∃ P : List (List V), (∀ p ∈ P, p.Nodup ∧ 2 ≤ p.length) ∧
      (∀ a b, a < b → pairCount P a b = D a b) ∧
      (∀ u v, u ≠ v → totalUse P u v ≤ S u v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S D h hn
  by_cases hz : ∀ x : V × V, D x.1 x.2 = 0
  · refine ⟨[], by simp, ?_, ?_⟩
    · intro a b _
      simp [pairCount, hz (a, b)]
    · intro u v _
      simp [totalUse]
  · simp only [not_forall] at hz
    obtain ⟨⟨x, y⟩, hxy⟩ := hz
    simp only at hxy
    have hne : x ≠ y := by
      rintro rfl; exact hxy (h.loopD x)
    obtain ⟨a, b, hab, hDab⟩ : ∃ a b : V, a < b ∧ 0 < D a b := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨x, y, hlt, Nat.pos_of_ne_zero hxy⟩
      · exact ⟨y, x, hgt, by rw [h.symD]; exact Nat.pos_of_ne_zero hxy⟩
    obtain ⟨p, hnd, hh, hl, hle, hI⟩ := step_exists S D h a b hab hDab
    obtain ⟨P', hP1, hP2, hP3⟩ := ih (total (updD D a b)) (hn ▸ total_upd_lt a b hab hDab)
      (upd S p) (updD D a b) hI rfl
    refine ⟨p :: P', ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · refine ⟨hnd, ?_⟩
        by_contra hlen
        replace hlen := not_le.mp hlen
        match q, hh, hl, hlen with
        | [], hh, _, _ => simp at hh
        | [z], hh, hl, _ =>
          simp at hh hl
          subst hh; subst hl
          exact absurd hab (lt_irrefl _)
      · exact hP1 q hq
    · intro x y hxy
      have hip := isPair_eq p a b x y hab hxy hh hl
      have := hP2 x y hxy
      simp only [pairCount, List.filter_cons, hip] at this ⊢
      have hupd : updD D a b x y = D x y - (if x = a ∧ y = b then 1 else 0) := by
        simp only [updD]
        have : ¬ (x = b ∧ y = a) := by
          rintro ⟨rfl, rfl⟩; exact absurd (lt_trans hab hxy) (lt_irrefl _)
        simp [this]
      by_cases hc : x = a ∧ y = b
      · obtain ⟨hx, hy⟩ := hc
        subst hx; subst hy
        simp at this ⊢
        rw [hupd] at this
        simp at this
        omega
      · simp [hc] at this ⊢
        rw [hupd] at this
        simpa [hc] using this
    · intro u v huv
      have := hP3 u v huv
      have h2 := hle u v huv
      simp only [totalUse, List.map_cons, List.sum_cons] at this ⊢
      simp only [upd] at this
      omega

/-- **Four-vertex routing fact.**  Let `S` (supply) and `D` (demand) be loopless
multigraphs on four vertices, given by symmetric multiplicity matrices with zero diagonal.
If every cut has supply at least demand and every vertex has even combined degree, then the
demands can be met by edge-disjoint paths in the supply graph: there is a list of simple
paths such that, for every pair `a < b`, exactly `D a b` of them join `a` and `b`, and every
edge `{u, v}` is used at most `S u v` times in total. -/
theorem four_vertex_routing (S D : V → V → ℕ) (hS : ∀ u v, S u v = S v u)
    (hSl : ∀ v, S v v = 0) (hD : ∀ u v, D u v = D v u) (hDl : ∀ v, D v v = 0)
    (hcut : ∀ X : V → Bool, cut D X ≤ cut S X)
    (heven : ∀ v, Even (∑ u, (S v u + D v u))) :
    ∃ P : List (List V), (∀ p ∈ P, p.Nodup ∧ 2 ≤ p.length) ∧
      (∀ a b, a < b → pairCount P a b = D a b) ∧
      (∀ u v, u ≠ v → totalUse P u v ≤ S u v) :=
  route_aux _ S D (toInv S D hS hSl hD hDl hcut heven) rfl

end PlanarPathPairableFourRouting
