import GaussianModel.Foundations.CodesAndCurves.Symmetry.MeanCrossingRule
import GaussianModel.Foundations.CodesAndCurves.Symmetry.Group
import GaussianModel.Foundations.Flag.CompleteLattice
import GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.Integers.Symmetry
open Lin.Sub Filter Topology MeasureTheory Galois
open Function (surjInv surjInv_eq)
open _root_.GaussianFoundations.Flag (lub le_lub lub_le tendsto_lub)
variable {L : Lin} [World L] {ι : Type} [Finite ι] {Z Z' : Flow} {A : Z → L.Sub Unit}

theorem lub_mem {P : Class L} (c : P.Closed) {X : ℕ → L.Sub Unit} (h : ∀ n, P (X n)) : P (lub X) :=
  c.of_tendsto (tendsto_lub X) (.of_forall fun _ => P.finsetSup fun n _ => h n)

theorem exists_parts {S : Set Site} (c : S.Countable) : ∃ Q : ℕ → L.Sub Unit, (∀ n, Neutral (Q n)) ∧ (∀ n, On Sᶜ (Q n)) ∧ (∀ s, ∑ n ∈ s, rk (Q n) ≤ 1) ∧
    ∀ (X : ℕ → L.Sub Unit) (F : SubField L), constants L ≤ F → (∀ n, On S (X n)) → F (lub fun n => X n ⊓ Q n) → ∀ n, F (X n) := by
  obtain ⟨E, scale, neutral, T, t, -, on⟩ := (ample (L := L) le_rfl).exists_scale c
  obtain ⟨g, copies, off⟩ := exists_copies ℕ Set.countable_empty t c (by simp)
  obtain ⟨r, pos, sum⟩ := (Set.countable_univ (α := ℕ)).exists_pos_forall_sum_le one_half_pos
  simp only [Set.subset_univ, forall_const] at sum
  let Q n := perm (g n) (E (r n))
  have rank n : rk (Q n) = r n := (Emb.rk_eq ..).trans (scale.rk_eq (pos n).le (by simpa using (sum {n}).trans one_half_lt_one.le))
  have neutral n : Neutral (Q n) := (neutral_perm _).2 (neutral _)
  have on n : On (g n '' T) (Q n) := On.image (on _) _
  refine ⟨Q, neutral, fun n => On.compl (on n) (off n), fun s => by simp only [rank]; linarith [sum s], fun X F k x h n => ?_⟩
  let R := lub fun m => if m = n then ⊥ else Q m
  have mem {P : Class L} (c : P.Closed) (h : ∀ m ≠ n, P (Q m)) : P R := lub_mem c fun m => by split; exacts [P.bot, h m ‹_›]
  have small : rk R ≤ 1 / 2 := le_of_tendsto' ((continuous_rk.tendsto _).comp (tendsto_lub _)) fun s =>
    le_trans (by simp) <| (exc_finsetSup_le_sum s (fun m => if m = n then ⊥ else Q m) fun _ => ⊥).trans <|
      (Finset.sum_le_sum fun m _ => by split <;> simp [rank, (pos m).le]).trans (sum s)
  have e : (lub fun n => X n ⊓ Q n) ⊔ R = X n ⊓ Q n ⊔ R := by
    refine le_antisymm (sup_le (lub_le fun m => ?_) le_sup_right) (sup_le_sup_right (le_lub (fun n => X n ⊓ Q n) n) _)
    obtain rfl | ne := eq_or_ne m n
    exacts [le_sup_left, le_sup_of_le_right (le_trans (by simp [ne]) (le_lub _ m))]
  have i : Indep (X n ⊓ Q n) R := ⟨S ∪ g n '' T, (On _).inf (On.inl (x n)) (On.inr (on n)),
    mem (On.closed _) fun m ne => On.compl (on m) ((off m).union_left (copies.pairwise ne.symm))⟩
  refine (ample k).of_inf_pow (On.indep (x n) (on n) (off n)) (fun b => (pos n).ne' (by rw [← rank, b, rk_bot])) ?_
  rw [pow_unit]
  refine (ample k).of_sup_pow i (fun b => by norm_num [b] at small) ?_
  rw [pow_unit, ← e]; exact F.sup h (k (mem closed_neutral fun m _ => neutral m))

def stabiliser (A : Z → L.Sub Unit) : Subgroup Z where
  carrier := {u | ∀ z, A (z * u) = A z}
  one_mem' := by simp
  mul_mem' a b z := by rw [← mul_assoc, b, a]
  inv_mem' {u} a z := by simpa using (a (z * u⁻¹)).symm

theorem stabiliser_le (f : FiniteHeight A) {z} (n : ¬Neutral (A z)) : stabiliser A ≤ Z.ker := by
  obtain ⟨C, f⟩ := f
  have le u (m : u ∈ stabiliser A) : 0 ≤ Z.pos u := not_lt.1 fun l => n <| neutral_iff_le.2 ⟨(f z).1, by
    have t := ((tendsto_pow_atTop_nhds_zero_of_lt_one (Z.exp_pos u).le (Real.exp_lt_one_iff.2 l)).const_mul (Z.exp z)).const_mul C
    rw [mul_zero, mul_zero] at t
    exact ge_of_tendsto' t fun n => by simpa [pow_mem m n z, Flow.exp, Z.pos_mul, Real.exp_nat_mul, Real.exp_add] using (f (z * u ^ n)).2⟩
  exact fun u m => Z.mem_ker.2 (le_antisymm (by simpa using le _ (inv_mem m)) (le u m))

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {θ : Classes D Z} {θ' : Classes D Z'}

theorem exists_generator (c : θ.IsCode A) (f : FiniteHeight A) {i} (m : Moved θ i θ') (ρ : Acts Z' (fieldOf A)) (gen : ∀ u z, ρ u (A z) = A (z * i u))
    (code : ∀ B : L.Sub Unit, fieldOf A B → θ'.IsCode fun u => ρ u B) :
    ∃ B : L.Sub Unit, fieldOf A B ∧ (∀ F : SubField L, constants L ≤ F → F B → ∀ g, Z.pos g = 0 → F (A g)) ∧ FiniteHeight (fun u => ρ u B) ∧
      (θ.Lipschitz A → θ'.Lipschitz fun u => ρ u B) := by
  have cont := c.1.continuous
  obtain ⟨S, s, on⟩ := exists_on_of_continuous cont
  obtain ⟨Q, neutral, off, sum, parts⟩ := exists_parts (L := L) s
  obtain ⟨g, dense⟩ := TopologicalSpace.exists_dense_seq Z.ker
  let X n := A (g n) ⊓ Q n
  have ind z n := On.indep_compl (on z) (off n)
  have q n := constants_le_fieldOf A (neutral n)
  have x n : fieldOf A (X n) := (fieldOf A).inf (by simp) (q n)
  have xs (s : Finset ℕ) : fieldOf A (s.sup X) := (fieldOf A).finsetSup fun n _ => x n
  have b := lub_mem (fieldOf A).closed x
  have e u n : ρ u (X n) = A (g n * i u) ⊓ Q n := by rw [(ρ u).map_inf (fieldOf_self A _) (q n), gen, ρ.const u (neutral n)]
  obtain ⟨C, f⟩ := f
  refine ⟨lub X, b, fun F k h z p => dense.induction_on (p := fun z : Z.ker => F (A z)) ⟨z, p⟩ ((F.closed _).preimage (by fun_prop))
    (parts _ F k (fun _ => on _) h), ⟨C, fun u => ?_⟩, fun l => ?_⟩
  · refine bdl_and_height_le_of_tendsto (((ρ u).tendsto_iff (.of_forall xs) b).2 (tendsto_lub X)) tendsto_const_nhds (.of_forall fun s => ?_)
    have bdl n (_ : n ∈ s) : Bdl (ρ u (X n)) := e u n ▸ Bdl.inf (f _).1 (neutral n).1
    rw [(ρ u).map_finsetSup fun n _ => x n, ← m.exp]
    refine ⟨Bdl.finsetSup bdl, (ht_finsetSup_le bdl).trans (le_trans ?_ (mul_le_of_le_one_left ((ht_nonneg (f _).1).trans (f _).2) (sum s)))⟩
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [e, (ind _ n).ht_inf (f _).1 (neutral n).1, (neutral n).2, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left ((f _).2.trans_eq (by simp [Flow.exp, Z.mem_ker.1 (g n).2])) (rk_nonneg _)
  · obtain ⟨C, p, l⟩ := (lipschitz_iff cont).1 l
    have lip (s : Finset ℕ) : Lip θ' ((∑ n ∈ s, rk (Q n)) * C) fun u => ρ u (s.sup X) := by
      induction s using Finset.cons_induction with
      | empty => simpa using .const ⊥
      | cons n s _ ih =>
        simp only [Finset.sum_cons, Finset.sup_cons, add_mul, (ρ _).map_sup (x n) (xs s)]
        exact .sup (by simpa only [e] using (l.moved c.1 m (g n).2).inf (fun _ => (f _).1) (neutral n).1 fun _ => (ind ..).symm) ih
          (code _ (x n)) (code _ (xs s))
    refine (lipschitz_iff (ρ.continuous b)).2 ⟨C, p, .of_near fun ε e => ?_⟩
    obtain ⟨s, d⟩ := (Metric.tendsto_nhds.1 (tendsto_lub X) ε e).exists
    exact ⟨_, (lip s).mono (mul_le_of_le_one_left p.le (sum s)), fun u => by rw [(ρ u).dist_eq b (xs s), dist_comm]; exact d.le⟩

@[simps] def push (θ : Classes D Z) (q : Z.Hom Z') : Classes D Z' :=
  { θ with cls x := q (θ.cls x), measurable := (map_continuous q).measurable.comp θ.measurable, pos_cls := by simp [θ.pos_cls] }

theorem isCode_push {A : Z' → L.Sub ι} (q : Z.Hom Z') (c : θ.IsCode fun z => A (q z)) (u : UniformContinuous A) : (push θ q).IsCode A :=
  ⟨u, by simpa only [SubspaceFamilyCondition, q.surjective.forall, q.exp_map] using c.cheap, by simpa [Classes.Crosses, q.surjective.forall] using c.crosses⟩

theorem lipschitz_push {A : Z' → L.Sub ι} (q : Z.Hom Z') (l : θ.Lipschitz fun z => A (q z)) : (push θ q).Lipschitz A := by
  simpa [Classes.Lipschitz, q.surjective.forall] using l

theorem reducedFamilies [PrimeNumbers] [CodesHaveTestExtension] : ReducedFamilies := by
  refine ⟨fun {L} _ _ _ D Z θ A c f ⟨_, high⟩ => ?_⟩
  obtain ⟨Z', i, ρ, θ', inj, range, gen, m, code⟩ := exists_symmetries c
  obtain ⟨B, b, parts, height, lip⟩ := exists_generator c f m ρ gen (code _)
  have k := constants_le_fieldOf A
  have split z : ∃ g t, Z.pos g = 0 ∧ z = g * i (Z'.real t) := ⟨z * (i (Z'.real (Z.pos z)))⁻¹, Z.pos z, by simp [m.pos]⟩
  let N := (stabiliser A).comap (i : Z' →* Z)
  have fix u (h : u ∈ N) {X : L.Sub Unit} (x : fieldOf A X) : ρ u X = X :=
    fieldOf_ext (ρ u) ((SitedFieldEmbedding.id L).toPartialFieldEmb ⊤) le_rfl le_top (ρ.const u) (fun z => (gen u z).trans (h z)) x
  have mem u (h : ρ u B = B) : u ∈ N := fun z => by
    obtain ⟨g, t, p, rfl⟩ := split z
    have e : ρ u (A g) = A g :=
      (parts (agree (ρ u) ((SitedFieldEmbedding.id L).toPartialFieldEmb ⊤)) (fun _ _ _ n => ⟨⟨k n, trivial⟩, ρ.const u n⟩) ⟨⟨b, trivial⟩, h⟩ g p).2
    refine (gen u _).symm.trans ?_
    rw [← gen, ρ.apply_apply _ _ (fieldOf_self A g), Z'.real_comm, ρ.mul_apply _ _ (fieldOf_self A g), e]
  have : N.Normal := ⟨fun u h g => mem _ (by rw [ρ.mul_apply _ _ b, ρ.mul_apply _ _ b, fix u h (ρ.mem g b)]; simp [b])⟩
  have closed : IsClosed (N : Set Z') := by
    convert isClosed_eq (ρ.continuous b) (continuous_const (y := B)); exact Set.ext fun u => ⟨fun h => fix u h b, mem u⟩
  have le : N ≤ Z'.ker := fun u h => (m.pos u).symm.trans (stabiliser_le f high h)
  let q := Z'.toQuotient N closed le
  have eq u u' : q u = q u' ↔ ρ u B = ρ u' B := by
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, Flow.toQuotient_eq_one]
    exact ⟨fun h => by simpa [b] using congrArg (ρ u' ·) (fix _ h b), fun h => mem _ (by rw [ρ.mul_apply _ _ b, h]; simp [b])⟩
  obtain ⟨A', e⟩ : ∃ A' : _ → L.Sub Unit, ∀ u, A' (q u) = ρ u B := ⟨fun z => ρ (surjInv q.surjective z) B, fun u => (eq ..).1 (surjInv_eq ..)⟩
  have gen' u : ∀ z, ρ u (A' z) = A' (z * q u) := q.surjective.forall.2 fun z => by rw [← map_mul, e, e, ρ.mul_apply _ _ b]
  have field : fieldOf A' = fieldOf A := by
    refine le_antisymm (fieldOf_le.2 ⟨k, q.surjective.forall.2 fun u => e u ▸ ρ.mem u b⟩) (fieldOf_le.2 ⟨constants_le_fieldOf _, fun z => ?_⟩)
    obtain ⟨g, t, p, rfl⟩ := split z
    exact gen .. ▸ (parts (into (ρ (Z'.real t)) (fieldOf A')) (fun _ _ _ n => ⟨k n, by simpa only [ρ.const _ n] using constants_le_fieldOf A' n⟩)
      ⟨b, by simp [← e]⟩ g p).2
  have cont : UniformContinuous A' := Metric.uniformContinuous_iff.2 fun ε p => by
    obtain ⟨δ, d, H⟩ := Metric.uniformContinuous_iff.1 (ρ.uniformContinuous b) ε p
    refine ⟨δ, d, fun z z' l => ?_⟩
    obtain ⟨u, rfl⟩ := q.surjective z
    obtain ⟨u', rfl, h⟩ := Flow.exists_lift u z'
    rw [e, e]; exact H (h.trans_lt l)
  have sym : symmetries A' = .univ := Set.eq_univ_of_forall <| q.surjective.forall.2 fun u => ⟨(ρ u).restrict field.le, fun _ _ _ => ρ.const u, gen' u⟩
  have code := code _ B b
  simp only [← e] at code height lip eq
  obtain ⟨L', _, φ, keeps, swaps, all⟩ := CodesHaveTestExtension.out L
  obtain ⟨b, rich, sym, l⟩ := all _ (isCode_push q code cont)
    (by simpa only [FiniteHeight, q.surjective.forall, q.exp_map] using height) sym
  exact ⟨Z', _, i, q, ρ, A', inj, m.pos, range, fun _ => Flow.toQuotient_eq_one, gen, gen', field, q.surjective.forall₂.2 fun _ _ => (eq ..).2,
    L', _, φ, b, rich, sym, keeps, swaps, fun h => l (lipschitz_push q (lip h))⟩

end GaussianFoundations.Integers.Symmetry
