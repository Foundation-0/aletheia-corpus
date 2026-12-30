import AbcConjecture.NumberFields.Effective.Representatives.StatementPrerequisites
import AbcConjecture.Foundations.HadamardValuedLattices.ConeLemmas
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
import AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums
import AbcConjecture.Foundations.Places.Words

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Rep.RepresentativeProofs.RepMetric
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E AbcNumberFields.E.Rep

section Most
variable {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n)

theorem most_and {m m' : ℝ} {q q' : Nat.Primes → Prop} (h : S.Most m q) (h' : S.Most m' q') :
    S.Most (m + m') fun P => q P ∧ q' P := by
  obtain ⟨B, hB, hq⟩ := h
  obtain ⟨B', hB', hq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP hn => ⟨hq P hP fun hb => hn (Finset.mem_union_left _ hb),
    hq' P hP fun hb => hn (Finset.mem_union_right _ hb)⟩⟩
  have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le B B'
  linarith

theorem most_exists {m : ℝ} {q : Nat.Primes → Prop} (h : S.Most m q) (hlt : m < S.W.card) : ∃ P ∈ S.W, q P := by
  obtain ⟨B, hB, hq⟩ := h
  by_contra hne
  push_neg at hne
  have hsub : S.W ⊆ B := fun P hP => by
    by_contra hn
    exact hne P hP (hq P hP hn)
  have hc : (S.W.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hsub
  linarith

end Most

theorem repBox_of : RepBox_of := by
  intro _ _ hTB A d n S σ _ _ Z a b y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hT⟩ := hTB S Z _ y e p m _ y' e' m' h h' hy hy'
  refine ⟨B, hB, fun P hP hn E hE => ?_⟩
  have hU : Unif (fun ω α => E α ω) := hE.1
  have t := hT P hP hn E hE
  simp only at t
  show dist (A.reduceFiltration P (y ⊞₂ y')) (S.ζ P E (a + b)) ≤ _
  rw [(S.isZeta P hP).add E a b hU]
  exact t

theorem repNrmMean_of : RepNrmMean_of := by
  intro _ _ hDZ A d n S σ _ _ Z a y e p m m'' h hF hlt
  obtain ⟨P, hP, hT, E, hE⟩ := most_exists S (most_and S h hF) hlt
  have hd : dist (A.reduceFiltration P y) (S.ζ P E a) ≤ e := hT E hE
  have hU : Unif (fun ω α => E α ω) := hE.1
  obtain ⟨-, hn, -⟩ := hDZ S P E a a hP hU
  have hm : (S.ζ P E a).mean = 0 := (S.isZeta P hP).mean E a hU
  have key : ∀ x z : (A.res P).M.F, |nrm x - nrm z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  refine ⟨?_, ?_, ?_⟩
  · rw [← Arith.norm_reduceFil P y, ← hn]
    exact (key _ _).trans hd
  · have hc : A.reduceFiltration P y.ctr = (A.reduceFiltration P y).ctr := by
      rw [show y.ctr = y.addConst (-y.mean) from rfl, Arith.reduceFil_addConst, ← Arith.reduceFil_mean P y]
      rfl
    have hz : (S.ζ P E a).ctr = S.ζ P E a := by
      rw [show (S.ζ P E a).ctr = (S.ζ P E a).addConst (-(S.ζ P E a).mean) from rfl, hm, neg_zero]
      simp
    rw [← Arith.norm_reduceFil P y.ctr, hc, ← hn, ← hz]
    exact (key _ _).trans ((Fil.dist_centered_le₂ (L := (A.res P).M.Sub Unit) (A.res P).mass _ _).trans hd)
  · have t := Fil.abs_mean_sub_le (L := (A.res P).M.Sub Unit) (A.res P).mass (A.reduceFiltration P y) (S.ζ P E a)
    rw [Arith.reduceFil_mean, hm, sub_zero] at t
    exact t.trans hd

theorem repDistIp_of : RepresentativeDistInnerOf := by
  intro _ _ hTr hDZ _ A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  obtain ⟨P, hP, ⟨⟨h1, h2⟩, E, hE⟩, hX⟩ :=
    most_exists S (most_and S (most_and S (most_and S h h') hF) (hTr S y y' hy hy')) hlt
  obtain ⟨-, -, hd, hip⟩ := hX
  have d1 : dist (A.reduceFiltration P y) (S.ζ P E a) ≤ e := h1 E hE
  have d2 : dist (A.reduceFiltration P y') (S.ζ P E b) ≤ e' := h2 E hE
  have hU : Unif (fun ω α => E α ω) := hE.1
  obtain ⟨hdist, -, descentField2⟩ := hDZ S P E a b hP hU
  obtain ⟨-, hnb, -⟩ := hDZ S P E b a hP hU
  have lip : dist (A.reduceFiltration P y) (A.reduceFiltration P y') ≤ dist y y' := by
    simpa using (Arith.lipschitz_reduceFil (A := A) P).dist_le_mul y y'
  have ipl := Arith.inner_le_inner_reduceFil (A := A) P y y'
  constructor
  · rw [← hdist]
    have q := dist_dist_dist_le (A.reduceFiltration P y) (A.reduceFiltration P y') (S.ζ P E a) (S.ζ P E b)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · rw [← descentField2]
    have i1 := abs_coneInner_sub_le (A.reduceFiltration P y) (A.reduceFiltration P y') (S.ζ P E b)
    have i2 := abs_coneInner_sub_le (S.ζ P E b) (A.reduceFiltration P y) (S.ζ P E a)
    rw [coneInner_comm (S.ζ P E b) (A.reduceFiltration P y), coneInner_comm (S.ζ P E b) (S.ζ P E a), hnb] at i2
    rw [Arith.norm_reduceFil] at i1
    have hg : 0 ≤ gd S b 0 := Real.sqrt_nonneg _
    have m1 : nrm y * dist (A.reduceFiltration P y') (S.ζ P E b) ≤ e' * nrm y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (nrm_nonneg _)
    have m2 : gd S b 0 * dist (A.reduceFiltration P y) (S.ζ P E a) ≤ e * gd S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have j1 := abs_le.1 i1
    have j2 := abs_le.1 i2
    rw [abs_le]
    constructor <;> linarith [j1.1, j1.2, j2.1, j2.2]

end AbcNumberFields.E.Rep.RepresentativeProofs.RepMetric
