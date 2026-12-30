module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.BlockLift.Blocks

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.BlockLift
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]
  {F : Fam K A (Var dep → ℕ)} {D : ℕ} {n : Var dep → ℕ → A}

variable (p c) in
structure TowerGenerators (F : Fam K A (Var dep → ℕ)) (D : ℕ) (n : Var dep → ℕ → A) (M : ℕ) (ν : ι → ℕ → A) : Prop where
  le : ∀ l, dep l ≤ M
  mem : ∀ l i, ν l i ∈ (F.comap (shift p D)).G (Tow p (Pi.single l (p ^ i)))
  nil : ∀ l i, ν l i ^ p ^ dep l = 0
  eq : chr p c D n = ∏ l, ∏ i ∈ Finset.range M, fac p dep c l i (ν l i)

omit [DecidableEq ι] in
theorem exists_bound [DecidableEq ι] (T : O A dep) :
    ∃ M, (∀ l, dep l ≤ M) ∧ ∀ I l, p ^ M ≤ tw p I l → T.coeff I = 0 := by
  obtain ⟨M₁, h₁⟩ := Finite.exists_le dep
  obtain ⟨M₂, h₂⟩ := Finite.exists_le fun q : T.support × ι => tw p q.1.1 q.2
  refine ⟨max M₁ M₂, fun l => (h₁ l).trans (le_max_left _ _), fun I l hI => ?_⟩
  by_contra h0
  have h3 := h₂ (⟨I, mem_support_iff.2 h0⟩, l)
  have h4 : max M₁ M₂ < p ^ max M₁ M₂ := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have h5 := le_max_right M₁ M₂
  dsimp only at h3
  omega

theorem Blk.exists_tower_of_block (h : Blk p F D n) (hc : IsArtinHasseCoeff p c) : ∃ M ν, TowerGenerators p c F D n M ν := by
  obtain ⟨M, hM, hM'⟩ := exists_bound (p := p) (chr p c D n)
  obtain ⟨ν, h1, h2, h3⟩ := (h.isCharacter_chr hc).exists_gen hc K M hM'
  exact ⟨M, ν, hM, fun l i => h.coeffSpanOfDegree_chr_le _ (h1 l i), h2, h3⟩

variable {M : ℕ} {ν : ι → ℕ → A}

theorem TowerGenerators.gen_sub (g : TowerGenerators p c F D n M ν) (h : Blk p F D n) (hc : IsArtinHasseCoeff p c) (β : Var dep) :
    ν β.1.1 (dep β.1.1 - 1 - β.1.2) - n β D ∈ (F.comap (shift p D)).G (Ld' p (Finsupp.single β 1)) := by
  have hβ := β.2
  have hM := g.le β.1.1
  have hl : 0 < dep β.1.1 := by omega
  have h1 := coeff_prod_fac_sub hc (p_eq_zero K) addRel_tow tow₂_add (Finset.univ ×ˢ Finset.range M)
    (L := fun a => a.1) (e := fun a => a.2) (ν := fun a => ν a.1 a.2) (fun a _ => g.mem a.1 a.2)
    (fun a _ => g.nil a.1 a.2) hl (dep β.1.1 - 1 - β.1.2)
  rw [Finset.prod_product, ← g.eq, Finset.sum_eq_single (β.1.1, dep β.1.1 - 1 - β.1.2)
    (fun a _ ha => ite_eq_right fun e => ha (Prod.ext e.1 e.2))
    (fun ha => absurd (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (by dsimp only; omega)⟩) ha),
    ite_eq_left ⟨rfl, rfl⟩] at h1
  refine (F.comap _).mono (fun _ => Tow₂.ld') ?_
  simpa using sub_mem (h.coeff_chr_sub hc β hl) h1

theorem TowerGenerators.lead (g : TowerGenerators p c F D n M ν) (h : Blk p F D n) (hc : IsArtinHasseCoeff p c) (a : Mon dep) :
    ∏ β : Var dep, ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β - ∏ β, n β D ^ a β ∈
      (F.comap (shift p D)).G (Ld' p a) := by
  have hle : ∀ a s : Mon dep, Ld' p a s → SameDegreeHigher p a s := fun _ _ h => ⟨h.1, h.2.le⟩
  have hn : ∀ β, n β D ∈ (F.comap (shift p D)).G (SameDegreeHigher p (Finsupp.single β 1)) := fun β =>
    (F.comap _).mono (by rintro _ rfl; rw [pow_zero]; exact ⟨fun _ => rfl, le_rfl⟩) (h.mem_shift β 0)
  have := (F.comap (shift p D)).lead_prod addRel_sameDegreeHigher hle ld'_add Finset.univ
    (fun β _ => (F.comap _).pow_mem addRel_sameDegreeHigher (hn β) (a β))
    fun β _ => (F.comap _).lead_pow addRel_sameDegreeHigher hle ld'_add (hn β) (g.gen_sub h hc β) (a β)
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.univ_sum_single] using this

omit [DecidableEq ι] in
theorem prod_var {R : Type} [CommMonoid R] (g : ι → ℕ → R) :
    ∏ β : Var dep, g β.1.1 β.1.2 = ∏ l, ∏ k ∈ Finset.range (dep l), g l k := by
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun β _ => ⟨β.1.1, β.1.2⟩) (fun β _ => by simpa using β.2) (fun β _ γ _ e => ?_)
    (fun a ha => ⟨vr a.1 a.2 (by simpa using ha), Finset.mem_univ _, rfl⟩) fun _ _ => rfl
  exact Subtype.ext (Prod.ext (congrArg (·.1) e) (congrArg (·.2) e))

theorem TowerGenerators.point (g : TowerGenerators p c F D n M ν) (h : Blk p F D n) (hc : IsArtinHasseCoeff p c) (z : ι → ℤ) :
    ∏ β : Var dep, truncArtinHassePairing c (dep β.1.1) (z β.1.1 : WittVector p A) (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) -
      ∏ β : Var dep, ∏ k ∈ Finset.range (β.1.2 + 1), truncArtinHassePairing c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := p_pos (p := p)
  have hup : ∀ w w' : Var dep → ℕ, (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) →
      (p : ℝ) ≤ ∑ β, ((w + w') β : ℝ) / (p : ℝ) ^ (D + β.1.2) := fun w w' hw =>
    hw.trans (Finset.sum_le_sum fun β _ => by gcongr; exact Nat.le_add_right _ _)
  have htop : ∀ l i, ν l i ∈ F.G fun _ => True := fun l i => F.mono (fun _ _ => trivial) (g.mem l i)
  set e : ι → ℕ → A := fun l i => truncArtinHassePairing c (dep l) (z l : WittVector p A) (ν l i) with he
  have h1 : ∏ β : Var dep, e β.1.1 (dep β.1.1 - 1 - β.1.2) = ∏ l, ∏ i ∈ Finset.range (dep l), e l i := by
    rw [prod_var fun l k => e l (dep l - 1 - k)]
    exact Finset.prod_congr rfl fun l _ => Finset.prod_range_reflect _ _
  have h2 : ev A dep (auxiliaryPoint p A z) (chr p c D n) =
      (∏ l, ∏ i ∈ Finset.range (dep l), e l i) * ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i := by
    rw [g.eq, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.prod_range_mul_prod_Ico _ (g.le l), map_prod]
    exact Finset.prod_congr rfl fun i _ => ev_fac_int (p_eq_zero K) z l i _
  have h3 : ∏ l, ∏ i ∈ Finset.range (dep l), e l i ∈ F.G fun _ => True :=
    F.prod_mem_top _ fun l _ => F.prod_mem_top _ fun i _ =>
      truncArtinHassePairing_intCast_mem hc.zero (F.pow_mem_top (htop l i)) _ _
  have h4 : ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i - 1 ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    refine F.prod_sub_one_mem hup _ fun l _ => F.prod_sub_one_mem hup _ fun i hi => ?_
    refine truncArtinHassePairing_intCast_sub_one_mem hc.zero (fun s => ?_) _ _
    rw [pow_succ']
    refine F.mul ?_ (g.mem l i) (F.pow_mem_top (htop l i) s)
    rintro _ w' ⟨s, hs, rfl⟩ -
    exact hup _ _ (hs.le_sum (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Finset.mem_Ico.1 hi).1) D)
  rw [← h.ev_chr hc, h2, h1, ← neg_mem_iff, neg_sub, ← mul_sub_one, mul_comm]
  exact F.mul (fun w w' hw _ => hup w w' hw) h4 h3

end AbcFoundations.WittJets.WittPolynomials.BlockLift
