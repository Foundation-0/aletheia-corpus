module
public import AbcConjecture.NumberFields.Vojta.Taylor.EliminationWeights

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Taylor.Affine
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.V.Taylor.AffineWeights
open AbcNumberFields.SharpDiscriminant.Rat (Jet)

section affine
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s n : ℕ}

variable (p K s n) in
def affinePt : Pt p (Option (Fin s)) (Jet K n (Fin s)) := fun o => o.elim 1 (uni p _ K)

variable (K s n) in
abbrev IncrRing : Type := O (Jet K n (Fin s)) fun _ : Option (Fin s) => n

variable (p K s n) in
abbrev incrFil : WittJetsTheory.Fil (IncrRing K s n) := WittJetsTheory.filLe _ fun v => -levelWeight p v

variable (p K s n) in
abbrev jetFil : WittJetsTheory.Fil (IncrRing K s n) :=
  coeffFil K (levelWeight p) fun v : Var (fun _ : Option (Fin s) => n) =>
    if v.1.1 = none then 0 else levelWeight p v

variable (K s) in
def dehom : MvPolynomial (Option (Fin s)) K →ₐ[K] MvPolynomial (Fin s) K := aeval fun o => o.elim 1 X

theorem neg_weight_levelWeight {ι : Type} {dep : ι → ℕ} (a : Mon dep) :
    Finsupp.weight (fun v => -levelWeight p v) a = -Finsupp.weight (levelWeight p) a := by
  have h := weight_const_mul (-1) (levelWeight p) a
  simp only [neg_one_mul] at h
  exact h

theorem mem_incrFil_zero (f : IncrRing K s n) : f ∈ (incrFil p K s n).F 0 := by
  refine WittJetsTheory.mem_filLe.2 fun a _ => ?_
  rw [neg_weight_levelWeight]
  linarith [weight_levelWeight_nonneg (p := p) a]

theorem le_weight_of_mem_incrFil {f : IncrRing K s n} {x : ℤ} (hf : f ∈ (incrFil p K s n).F x)
    {a : Mon fun _ : Option (Fin s) => n} (ha : a ∈ f.support) : -x ≤ Finsupp.weight (levelWeight p) a := by
  have h1 := WittJetsTheory.mem_filLe.1 hf a ha
  rw [neg_weight_levelWeight] at h1
  linarith

theorem algebraMap_mem_incrFil (c : K) : algebraMap K (IncrRing K s n) c ∈ (incrFil p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply]
  exact WittJetsTheory.C_mem_filLe _ _

theorem algebraMap_mem_jetFil (c : K) : algebraMap K (IncrRing K s n) c ∈ (jetFil p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  exact C_mem_coeffFil (WittJetsTheory.C_mem_filLe _ _)

theorem increment_inFiltration_incrFil (o : Option (Fin s)) (m : ℕ) :
    WittJetsTheory.ComponentsInFiltration (incrFil p K s n) (-1) m (uni p (fun _ : Option (Fin s) => n) (Jet K n (Fin s)) o) :=
  universal_inFiltration_of_X_mem _ o m fun v _ => by
    rw [neg_one_mul]
    exact WittJetsTheory.X_mem_filLe _ v

theorem increment_none_inFiltration_jetFil (m : ℕ) :
    WittJetsTheory.ComponentsInFiltration (jetFil p K s n) 0 m (uni p (fun _ : Option (Fin s) => n) (Jet K n (Fin s)) none) :=
  universal_inFiltration_of_X_mem _ none m fun v hv => by
    have h := X_mem_coeffFil (K := K) (wz := levelWeight (dep := fun _ : Fin s => n) p)
      (ws := fun v : Var (fun _ : Option (Fin s) => n) => if v.1.1 = none then 0 else levelWeight p v) v
    simp only [hv, if_true] at h
    rw [zero_mul]
    exact h

theorem increment_some_inFiltration_jetFil (l : Fin s) (m : ℕ) :
    WittJetsTheory.ComponentsInFiltration (jetFil p K s n) 1 m (uni p (fun _ : Option (Fin s) => n) (Jet K n (Fin s)) (some l)) :=
  universal_inFiltration_of_X_mem _ (some l) m fun v hv => by
    have h := X_mem_coeffFil (K := K) (wz := levelWeight (dep := fun _ : Fin s => n) p)
      (ws := fun v : Var (fun _ : Option (Fin s) => n) => if v.1.1 = none then 0 else levelWeight p v) v
    simp only [hv, reduceCtorEq, if_false] at h
    rw [one_mul]
    exact h

theorem map_C_inFiltration_incrFil (w : WittVector p (Jet K n (Fin s))) (m : ℕ) :
    WittJetsTheory.ComponentsInFiltration (incrFil p K s n) 0 m (WittVector.map (C : Jet K n (Fin s) →+* IncrRing K s n) w) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WittJetsTheory.C_mem_filLe _ _

theorem map_C_universal_inFiltration_jetFil (l : Fin s) (m : ℕ) :
    WittJetsTheory.ComponentsInFiltration (jetFil p K s n) 1 m
      (WittVector.map (C : Jet K n (Fin s) →+* IncrRing K s n) (uni p (fun _ : Fin s => n) K l)) := by
  intro j _
  rw [WittVector.map_coeff, one_mul]
  refine C_mem_coeffFil ?_
  by_cases hj : j < n
  · have hc : (uni p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [uni, hj]
    rw [hc]
    exact WittJetsTheory.X_mem_filLe (levelWeight p) _
  · have hc : (uni p (fun _ : Fin s => n) K l).coeff j = 0 := by simp [uni, hj]
    rw [hc]
    exact zero_mem _

theorem ev_affinePt_mem_dLe (hn : 0 < n) {A : Jet K n (Option (Fin s))} {c : ℕ} (hA : A ∈ weightedDegreeLE p _ K 1 c) :
    ev K _ (affinePt p K s n) A ∈ weightedDegreeLE p _ K 1 c := by
  refine mem_dLe_of_mem_filLe hn ?_ le_rfl
  unfold ev
  refine WittJetsTheory.Fil.aeval_le _ (WittJetsTheory.filLe_mono _) (fun a => ?_) (levelWeight p) _ _ A (fun v _ => ?_)
    fun a ha => weight_le_of_deg_le hn (mem_dLe.1 hA a ha)
  · rw [MvPolynomial.algebraMap_eq]
    exact WittJetsTheory.C_mem_filLe _ _
  · rcases v with ⟨⟨o, j⟩, hj⟩
    cases o with
    | none =>
      show (1 : WittVector p (Jet K n (Fin s))).coeff j ∈ _
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [WittVector.one_coeff_zero]
        exact WittJetsTheory.filLe_mono _ (by simp [levelWeight]) (WittJetsTheory.filLe K (levelWeight p)).one
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    | some l =>
      show (uni p (fun _ : Fin s => n) K l).coeff j ∈ _
      have hc : (uni p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [uni, hj]
      rw [hc]
      exact WittJetsTheory.X_mem_filLe (levelWeight p) _

theorem ev_affinePt_bar (hn : 0 < n) (f : MvPolynomial (Option (Fin s)) K) :
    ev K _ (affinePt p K s n) (bar p (fun _ : Option (Fin s) => n) K f) =
      bar p (fun _ : Fin s => n) K (dehom K s f) := by
  have h : (ev K _ (affinePt p K s n)).comp (bar p (fun _ : Option (Fin s) => n) K) =
      (bar p (fun _ : Fin s => n) K).comp (dehom K s) := by
    refine algHom_ext fun o => ?_
    have hv : (uni p (fun _ : Option (Fin s) => n) K o).coeff 0 = X (Elimination.bot (fun _ => hn) o) := by
      rw [← Elimination.uni_coeff (p := p) (A := K) (Elimination.bot (fun _ => hn) o)]
      rfl
    rw [AlgHom.comp_apply, AlgHom.comp_apply, bar, aeval_X, map_pow, hv, ev_X]
    cases o with
    | none => simp [Elimination.bot, affinePt, dehom]
    | some l => simp [Elimination.bot, affinePt, dehom, bar]
  exact DFunLike.congr_fun h f

theorem dehom_eq (f : MvPolynomial (Option (Fin s)) K) :
    dehom K s f = Polynomial.aeval (1 : MvPolynomial (Fin s) K) (optionEquivLeft K (Fin s) f) := by
  have h : dehom K s = ((Polynomial.aeval (R := MvPolynomial (Fin s) K) (1 : MvPolynomial (Fin s) K)).restrictScalars K).comp
      (optionEquivLeft K (Fin s)).toAlgHom := by
    refine algHom_ext fun o => ?_
    cases o <;> simp [dehom, optionEquivLeft_apply]
  rw [h, AlgHom.comp_apply]
  rfl

theorem coeff_dehom (f : MvPolynomial (Option (Fin s)) K) (m : Fin s →₀ ℕ) :
    (dehom K s f).coeff m = ∑ i ∈ (optionEquivLeft K (Fin s) f).support, f.coeff (m.optionElim i) := by
  rw [dehom_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [optionEquivLeft_coeff_coeff]

theorem weight_one_optionElim (d : Fin s →₀ ℕ) (i : ℕ) :
    Finsupp.weight 1 (d.optionElim i) = i + Finsupp.weight 1 d := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option,
    Finsupp.optionElim_apply_none]
  simp only [Finsupp.optionElim_apply_some]

theorem dehom_ne_zero {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ} (hf : f.IsHomogeneous δ) (h0 : f ≠ 0) :
    dehom K s f ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero h0
  have hae : a.some.optionElim (a none) = a := Finsupp.optionElim_some a
  intro hz
  have hc : (dehom K s f).coeff a.some = 0 := by simp [hz]
  rw [coeff_dehom] at hc
  rw [Finset.sum_eq_single (a none)] at hc
  · rw [hae] at hc
    exact ha hc
  · intro i _ hi
    by_contra hne
    have h1 := hf hne
    have h2 := hf ha
    rw [← hae, weight_one_optionElim] at h2
    rw [weight_one_optionElim] at h1
    omega
  · intro hnot
    have h3 : ((optionEquivLeft K (Fin s) f).coeff (a none)).coeff a.some =
        f.coeff (a.some.optionElim (a none)) := by simp [optionEquivLeft_coeff_coeff]
    rw [← h3, Polynomial.notMem_support_iff.1 hnot] <;> simp

theorem totalDegree_dehom_le {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    (dehom K s f).totalDegree ≤ δ := by
  classical
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  have hc := mem_support_iff.1 hm
  rw [coeff_dehom] at hc
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have h1 := hf hi
  rw [weight_one_optionElim] at h1
  have h2 : (m.sum fun _ e => e) = Finsupp.weight 1 m := by simp [Finsupp.weight_apply]
  omega

theorem affine_taylor_coeff {k N : ℕ} (hN : 0 < N) {Q : Jet K n (Fin s)} {Qs : Jet K n (Option (Fin s))}
    (hcl : ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : Pt p (Fin s) S),
      ev K _ (fun o : Option (Fin s) => o.elim 1 y * x) Qs = (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y Q)
    (I : Mon fun _ : Option (Fin s) => n) (hI : Finsupp.weight (levelWeight p) I < N) :
    ∃ (t : Finset (Mon fun _ : Fin s => n)) (c : (Mon fun _ : Fin s => n) → Jet K n (Fin s)),
      ev K _ (affinePt p K s n) (D p K I Qs) = ∑ J ∈ t, c J * D p K J Q ∧
      ∀ J, c J ≠ 0 → Finsupp.weight (levelWeight p) J ≤ Finsupp.weight (levelWeight p) I ∧
        c J ∈ (WittJetsTheory.filLe K (levelWeight p)).F (Finsupp.weight (levelWeight p) J) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : Pt p (Option (Fin s)) (IncrRing K s n), e = uni p _ _ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Pt p (Fin s) (IncrRing K s n), z = Pt.map C (uni p _ K) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : WittVector p (IncrRing K s n), u = ∑ i ∈ Finset.range (M + 1), (-e none) ^ i :=
    ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : WittVector p (IncrRing K s n), x = 1 + e none := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Pt p (Fin s) (IncrRing K s n), y = fun j => (z j + e (some j)) * u := ⟨_, rfl⟩
  obtain ⟨pt, hpt⟩ : ∃ pt : Pt p (Option (Fin s)) (IncrRing K s n), pt = fun o => o.elim 1 y * x := ⟨_, rfl⟩
  have m1 : Monotone (incrFil p K s n).F := WittJetsTheory.filLe_mono _
  have he1 : ∀ o, WittJetsTheory.ComponentsInFiltration (incrFil p K s n) (-1) (n - 1) (e o) := fun o => by
    rw [he]; exact increment_inFiltration_incrFil o _
  have hz0 : ∀ j, WittJetsTheory.ComponentsInFiltration (incrFil p K s n) 0 (n - 1) (z j) := fun j => by
    rw [hz]; exact map_C_inFiltration_incrFil _ _
  have he0J : WittJetsTheory.ComponentsInFiltration (jetFil p K s n) 0 (n - 1) (e none) := by
    rw [he]; exact increment_none_inFiltration_jetFil _
  have heJ : ∀ j, WittJetsTheory.ComponentsInFiltration (jetFil p K s n) 1 (n - 1) (e (some j)) := fun j => by
    rw [he]; exact increment_some_inFiltration_jetFil j _
  have hzJ : ∀ j, WittJetsTheory.ComponentsInFiltration (jetFil p K s n) 1 (n - 1) (z j) := fun j => by
    rw [hz]; exact map_C_universal_inFiltration_jetFil j _
  have hu1 : WittJetsTheory.ComponentsInFiltration (incrFil p K s n) (-1) (n - 1) (u - 1) := by
    rw [hu, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    refine WittJetsTheory.ComponentsInFiltration.sum fun i _ => WittJetsTheory.ComponentsInFiltration.mono m1 ((he1 none).neg.pow (i + 1)) ?_
    have : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    push_cast
    linarith
  have hu0 : WittJetsTheory.ComponentsInFiltration (incrFil p K s n) 0 (n - 1) u := by
    have h := (WittJetsTheory.ComponentsInFiltration.one (Φ := incrFil p K s n) (m := n - 1)).add (hu1.mono m1 (by norm_num))
    have h2 : (1 : WittVector p (IncrRing K s n)) + (u - 1) = u := by ring
    rwa [h2] at h
  have huJ : WittJetsTheory.ComponentsInFiltration (jetFil p K s n) 0 (n - 1) u := by
    rw [hu]
    exact WittJetsTheory.ComponentsInFiltration.sum fun i _ => (he0J.neg.pow i).of_eq (mul_zero _)
  have hxJ : WittJetsTheory.ComponentsInFiltration (jetFil p K s n) 0 (n - 1) x := by
    rw [hx]
    exact (WittJetsTheory.ComponentsInFiltration.one (Φ := jetFil p K s n) (m := n - 1)).add he0J
  have hη1 : ∀ j, WittJetsTheory.ComponentsInFiltration (incrFil p K s n) (-1) (n - 1) ((y - z) j) := fun j => by
    have h : (y - z) j = z j * (u - 1) + e (some j) * u := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact (((hz0 j).mul hu1).of_eq (by norm_num)).add (((he1 (some j)).mul hu0).of_eq (by norm_num))
  have hηJ : ∀ j, WittJetsTheory.ComponentsInFiltration (jetFil p K s n) 1 (n - 1) ((y - z) j) := fun j => by
    have h : (y - z) j = (z j + e (some j)) * u + -z j := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact ((((hzJ j).add (heJ j)).mul huJ).of_eq (add_zero _)).add (hzJ j).neg
  have hgeom : u * x = 1 - (-e none) ^ (M + 1) := by
    rw [hu, hx]
    have h := geom_sum_mul_neg (-e none) (M + 1)
    rwa [sub_neg_eq_add] at h
  obtain ⟨d, hd⟩ : ∃ d : Pt p (Option (Fin s)) (IncrRing K s n), d = Pt.map C (affinePt p K s n) + e - pt :=
    ⟨_, rfl⟩
  have hdI : ∀ o, WittJetsTheory.ComponentsInFiltration (incrFil p K s n) (-((M + 1 : ℕ) : ℤ)) (n - 1) (d o) := by
    intro o
    cases o with
    | none =>
      have h0 : d none = 0 := by
        simp only [hd, hpt, hx, Pi.sub_apply, Pi.add_apply, Option.elim_none, one_mul, Pt.map, affinePt, map_one]
        ring
      rw [h0]
      exact WittJetsTheory.ComponentsInFiltration.zero
    | some j =>
      have hzj : Pt.map C (affinePt p K s n) (some j) = z j := by rw [hz]; rfl
      have h0 : d (some j) = (z j + e (some j)) * (-e none) ^ (M + 1) := by
        simp only [hd, hpt, Pi.sub_apply, Pi.add_apply, Option.elim_some, hzj, hy]
        linear_combination (-(z j + e (some j))) * hgeom
      rw [h0]
      exact (((hz0 j).add ((he1 (some j)).mono m1 (by norm_num))).mul ((he1 none).neg.pow (M + 1))).of_eq
        (by push_cast; ring)
  have h1 : ev K _ (affinePt p K s n) (D p K I Qs) = (ev K _ (pt + d) Qs).coeff I := by
    have hs : pt + d = Pt.map C (affinePt p K s n) + e := by rw [hd]; abel
    rw [hs, he, coeff_ev_add_uni]
  have h2 : (ev K _ (pt + d) Qs).coeff I = (ev K _ pt Qs).coeff I := by
    have hs : (cop p _ K Qs).support ⊆ insert 0 (cop p _ K Qs).support := Finset.subset_insert _ _
    have h10 : ev K _ d (monomial (0 : Mon fun _ : Option (Fin s) => n) (1 : K)) = 1 := by
      simp [ev, aeval_monomial]
    rw [taylor pt d Qs hs, ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _), MvPolynomial.coeff_add, D_zero,
      Module.End.one_apply, h10, mul_one]
    have hmem : (∑ J ∈ (insert 0 (cop p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)) ∈ (incrFil p K s n).F (-((M + 1 : ℕ) : ℤ)) := by
      refine sum_mem fun J hJ => ?_
      have hm := ev_monomial_mem (incrFil p K s n) m1 algebraMap_mem_incrFil hdI J
      have hle : -((M + 1 : ℕ) : ℤ) * Finsupp.weight (levelWeight p) J ≤ -((M + 1 : ℕ) : ℤ) := by
        have := one_le_weight_levelWeight (p := p) (Finset.ne_of_mem_erase hJ)
        nlinarith
      have h := (incrFil p K s n).mul (mem_incrFil_zero (ev K _ pt (D p K J Qs))) (m1 hle hm)
      rwa [zero_add] at h
    have hz0 : (∑ J ∈ (insert 0 (cop p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)).coeff I = 0 := by
      by_contra hne
      have := le_weight_of_mem_incrFil hmem (mem_support_iff.2 hne)
      push_cast at this hI
      omega
    rw [hz0, add_zero]
  have h4 : ev K _ y Q = ∑ J ∈ (cop p _ K Q).support, C (D p K J Q) * ev K _ (y - z) (monomial J 1) := by
    have hyz : y = z + (y - z) := by abel
    conv_lhs => rw [hyz]
    rw [taylor z (y - z) Q subset_rfl]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hz, ev_map_C, ev_uni]
  refine ⟨(cop p _ K Q).support,
    fun J => ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ (y - z) (monomial J 1)).coeff I, ?_, ?_⟩
  · rw [h1, h2, hpt, hcl, h4, Finset.mul_sum, coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, coeff_C_mul, mul_comm]
  · intro J hc
    have hXJ : (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) ∈ (jetFil p K s n).F 0 := by
      have h0 : x.coeff 0 ∈ (jetFil p K s n).F 0 := by
        have := hxJ 0 (Nat.zero_le _)
        rwa [zero_mul] at this
      have := WittJetsTheory.Fil.pow _ (WittJetsTheory.Fil.pow _ h0 (p ^ (n - 1))) (n * k)
      rwa [mul_zero, mul_zero] at this
    have hEJ := ev_monomial_mem (jetFil p K s n) coeffFil_mono algebraMap_mem_jetFil hηJ J
    have hEI := ev_monomial_mem (incrFil p K s n) m1 algebraMap_mem_incrFil hη1 J
    have hprodJ := (jetFil p K s n).mul hXJ hEJ
    have hprodI := (incrFil p K s n).mul (mem_incrFil_zero ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k))) hEI
    refine ⟨?_, ?_⟩
    · have := le_weight_of_mem_incrFil hprodI (mem_support_iff.2 hc)
      linarith
    · have hc' := hprodJ I
      refine WittJetsTheory.filLe_mono _ ?_ hc'
      have : 0 ≤ Finsupp.weight (fun v : Var (fun _ : Option (Fin s) => n) =>
          if v.1.1 = none then 0 else levelWeight p v) I := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        exact Finset.sum_nonneg fun v _ => by
          split_ifs <;> simp only [levelWeight, nsmul_eq_mul] <;> positivity
      linarith

end affine

end AbcNumberFields.V.Taylor.Affine

namespace AbcNumberFields.V.Taylor
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.V.Taylor.AffineWeights AbcNumberFields.V.Taylor.Affine
open AbcNumberFields.SharpDiscriminant.Rat (Jet)

theorem affineEliminationOf : AffineEliminationOf := by
  intro clear s n k hn
  obtain ⟨κ, hκ⟩ := exists_elim ((s + 1) * (n - 1)) (n * k)
  refine ⟨κ + 2 * (s + 1) * n, fun p _ hp K _ _ _ Q hQ0 hQk => ?_⟩
  classical
  obtain ⟨Qs, hQsd, hcl⟩ := clear p K (Fin s) n k Q hn hQk
  have hσQ : ev K _ (affinePt p K s n) Qs = Q := by
    have h1 := hcl (Jet K n (Fin s)) 1 (uni p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, ev_uni] at h1
    exact h1
  have hQs0 : Qs ≠ 0 := fun h => hQ0 (by rw [← hσQ, h, map_zero])
  obtain ⟨h, δ, hh0, hhom, hδκ, hDI⟩ := hκ p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K (Option (Fin s))
    (fun _ => n) Qs ((n * k : ℕ) : ℝ) (fun _ => hn) (by simp) hQs0 hQsd le_rfl
  have hspan := mem_span_cofactor_degree_le_of_mem_DI hQsd (bar_mem_dEq (fun _ => hn) hhom) hDI
  obtain ⟨G, hG⟩ : ∃ G : Set (Jet K n (Fin s)), G = {x | ∃ J : Mon fun _ : Fin s => n,
      deg p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ weightedDegreeLE p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q} := ⟨_, rfl⟩
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    have := Nat.sub_le n 1
    nlinarith
  have key : ∀ I : Mon fun _ : Option (Fin s) => n, deg p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ) →
      ∀ A ∈ weightedDegreeLE p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ),
      ev K _ (affinePt p K s n) (D p K I Qs * A) ∈ Submodule.span K G := by
    intro I hI A hA
    have hI' : deg p 1 I ≤ ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hI
    have hw := weight_le_of_deg_le (p := p) hn hI'
    obtain ⟨t, c, hexp, hc⟩ := affine_taylor_coeff (k := k) (N := 2 * ((s + 1) * (n - 1)) * p ^ (n - 1) + 1)
      (Nat.succ_pos _) hcl I (by push_cast at hw ⊢; linarith)
    rw [map_mul, hexp, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases hcJ : c J = 0
    · rw [hcJ, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hc J hcJ
    have hA' : A ∈ weightedDegreeLE p _ K 1 (κ : ℝ) := mem_dLe.2 fun a ha => (mem_dLe.1 hA a ha).trans (by exact_mod_cast hδκ)
    have h1 : c J ∈ weightedDegreeLE p _ K 1 ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := mem_dLe_of_mem_filLe hn hcF (hJI.trans hw)
    have h2 := dLe_mul h1 (ev_affinePt_mem_dLe hn hA')
    refine Submodule.subset_span ?_
    rw [hG]
    refine ⟨J, (deg_le_of_weight_le hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      c J * ev K _ (affinePt p K s n) A, mem_dLe.2 fun a ha => (mem_dLe.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : ev K _ (affinePt p K s n) (bar p (fun _ : Option (Fin s) => n) K h) ∈ Submodule.span K G := by
    refine (Submodule.span_le
      (p := (Submodule.span K G).comap (ev K _ (affinePt p K s n)).toLinearMap)).2 ?_ hspan
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [ev_affinePt_bar hn] at hσ
  subst hG
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : Mon fun _ : Fin s => n, deg p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ weightedDegreeLE p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ),
        (g i : Jet K n (Fin s)) = A * D p K J Q := by
    intro i
    exact (g i).2
  choose J hJ A hA hgA using hg
  refine ⟨m, J, fun i => f i • A i, dehom K s h, dehom_ne_zero hhom hh0,
    (totalDegree_dehom_le hhom).trans (hδκ.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨hJ i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end AbcNumberFields.V.Taylor
