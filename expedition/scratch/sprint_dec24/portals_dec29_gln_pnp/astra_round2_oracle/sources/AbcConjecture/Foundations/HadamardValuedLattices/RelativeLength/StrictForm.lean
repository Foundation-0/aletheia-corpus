module

public import AbcConjecture.Foundations.HadamardValuedLattices.RelativeLength.Distance
public import AbcConjecture.Foundations.HadamardValuedLattices.Strictification

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.RelLength
universe u

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

def congr (M : PreLen.{u} R) : M.toPP.Congr where
  le A B := M.rel A B = 0
  of_le := M.rel_of_le
  trans {_ _ A B C} h h' := le_zero_iff.1 ((rel_triangle M A B C).trans (by rw [h, h', add_zero]))
  inf C h := le_zero_iff.1 ((rel_inf_le M _ _ C).trans h.le)
  sup C h := le_zero_iff.1 ((rel_sup_le M _ _ C).trans h.le)
  map t _ _ h := le_zero_iff.1 ((rel_map_le M t _ _).trans h.le)
  comap t _ _ h := le_zero_iff.1 ((rel_comap_le M t _ _).trans h.le)

theorem rel_le_of_null {M : PreLen.{u} R} {A A' B B' : M.toPP.Sub ι} (hA : M.rel A A' = 0) (hB : M.rel B' B = 0) :
    M.rel A B ≤ M.rel A' B' := by
  simpa [hA, hB] using (rel_triangle M A A' B).trans (add_le_add le_rfl (rel_triangle M A' B' B))

theorem isPreLen_of_surjective {M : PreLen.{u} R} {N : PP.{u} R} (φ : M.toPP.Hom N)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    {r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞}
    (hr : ∀ ι [Fintype ι] A B, r (φ.app ι A) (φ.app ι B) = M.rel A B) : IsPreLen N r where
  rel_of_le {ι _ X Y} h := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← inf_eq_left.2 h, ← φ.app_inf, hr, M.rel_of_le inf_le_right]
  rel_inf {ι _} X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← φ.app_inf, hr, hr, M.rel_inf]
  rel_add {ι _ X Y Z} h h' := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    obtain ⟨C, rfl⟩ := hs ι Z
    rw [← inf_eq_right.2 h, ← inf_eq_right.2 h', ← φ.app_inf, ← φ.app_inf, hr, hr, hr,
      M.rel_add inf_le_left inf_le_left]
  rel_map {ι κ _ _} t X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs κ Y
    rw [← φ.app_map, ← φ.app_sup, ← φ.app_comap, hr, hr, M.rel_map]

theorem complete_of_surjective {M N : PreLen.{u} R} (hM : M.Complete) (φ : M.toPP.Hom N.toPP)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hr : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : N.Complete :=
  complete_of_lim fun ι _ X hX => by
    choose A hA using fun n => hs ι (X n)
    obtain ⟨B, hB⟩ := exists_lim hM (A := A) (by simpa only [cauchySeq_iff, ← hA, hr] using hX)
    exact ⟨φ.app ι B, by simpa only [tendsto_iff, ← hA, hr] using hB⟩

theorem exists_len (M : PreLen.{u} R) (h : M.Complete) : ∃ (N : Len.{u} R) (φ : M.toPP.Hom N.toPP),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toPP.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hs, hle⟩ := M.toPP.exists_strictification (congr M)
  choose σ hσ using hs
  have hr : ∀ ι [Fintype ι] (A B : M.toPP.Sub ι), M.rel (σ ι (φ.app ι A)) (σ ι (φ.app ι B)) = M.rel A B :=
    fun ι _ A B => le_antisymm (rel_le_of_null ((hle ι _ _).1 (hσ ι _).le) ((hle ι _ _).1 (hσ ι _).ge))
      (rel_le_of_null ((hle ι _ _).1 (hσ ι _).ge) ((hle ι _ _).1 (hσ ι _).le))
  have hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι) := fun ι _ X => ⟨_, hσ ι X⟩
  let P : PreLen.{u} R := .of N (fun {ι} _ X Y => M.rel (σ ι X) (σ ι Y)) (isPreLen_of_surjective φ hs hr)
  refine ⟨⟨P, fun {ι _ X Y} h₀ => ?_, complete_of_surjective (N := P) h φ hs hr⟩, φ, hs, hr⟩
  rw [← hσ ι X, ← hσ ι Y]
  exact (hle ι _ _).2 h₀

section Extend
variable {M : PP.{u} R} {N : PreLen.{u} R} {P : Len.{u} R} {φ : M.Hom N.toPP} {ψ : M.Hom P.toPP} {c : ℝ≥0}

theorem exists_seq_of_dense (hφ : ∀ B : N.toPP.Sub ι, ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) (B : N.toPP.Sub ι) :
    ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) := by
  have h : B ∈ closure (Set.range (φ.app ι)) := EMetric.mem_closure_iff.2 fun ε hε =>
    (hφ B ε hε).elim fun A hA => ⟨_, ⟨A, rfl⟩, by rwa [edist_comm]⟩
  obtain ⟨X, hX, lim⟩ := mem_closure_iff_seq_limit.1 h
  choose A hA using hX
  exact ⟨A, by simpa only [hA] using lim⟩

theorem tendsto_mul {α : Type*} {l : Filter α} {a : α → ℝ≥0∞} {b : ℝ≥0∞} (c : ℝ≥0) (h : Tendsto a l (𝓝 b)) :
    Tendsto (fun x => c * a x) l (𝓝 (c * b)) := ENNReal.Tendsto.const_mul h (.inr ENNReal.coe_ne_top)

theorem exists_extend_point (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    {B : N.toPP.Sub ι} (hB : ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B)) :
    ∃ C : P.toPP.Sub ι, ∀ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) →
      Tendsto (fun n => ψ.app ι (A n)) atTop (𝓝 C) := by
  obtain ⟨A₀, h₀⟩ := hB
  have cauchy : CauchySeq fun n => ψ.app ι (A₀ n) := cauchySeq_iff.2 fun ε hε => by
    have lim := tendsto_mul c (tendsto_rel (h₀.comp tendsto_fst) (h₀.comp (tendsto_snd (f := atTop))))
    rw [rel_self, mul_zero, prod_atTop_atTop_eq] at lim
    obtain ⟨k, hk⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 lim ε hε)
    exact ⟨max k.1 k.2, fun m hm n hn => (h _ _).trans_le (hk (m, n) ⟨le_of_max_le_left hm, le_of_max_le_right hn⟩)⟩
  obtain ⟨C, hC⟩ := exists_lim P.complete cauchy
  refine ⟨C, fun A hA => tendsto_iff.2 ?_⟩
  have near : Tendsto (fun n => edist (ψ.app ι (A n)) (ψ.app ι (A₀ n))) atTop (𝓝 0) := by
    simpa only [edist_self, edist_def, h, ← mul_add, rel_self, add_zero, mul_zero] using tendsto_mul c (hA.edist h₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [edist_def] using near.add (tendsto_iff.1 hC)) (fun _ => zero_le)
    fun n => edist_triangle (ψ.app ι (A n)) (ψ.app ι (A₀ n)) C

theorem exists_extend (hφ : ∀ ι [Fintype ι] (B : N.toPP.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toPP.Hom P.toPP, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  have seq := fun ι [Fintype ι] => exists_seq_of_dense (hφ ι)
  choose f hf using fun ι [Fintype ι] B => exists_extend_point (h ι) (seq ι B)
  have ext : ∀ ι [Fintype ι] A, f ι (φ.app ι A) = ψ.app ι A := fun ι _ A =>
    eq_of_tendsto (hf ι _ (fun _ => A) tendsto_const_nhds) tendsto_const_nhds
  let χ : N.toPP.Hom P.toPP :=
    { app ι _ :=
        { toFun := f ι
          map_sup' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine eq_of_tendsto (hf ι _ (fun n => A n ⊔ B n) (by simpa using tendsto_sup hA hB)) ?_
            simpa using tendsto_sup (hf ι X A hA) (hf ι Y B hB)
          map_inf' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine eq_of_tendsto (hf ι _ (fun n => A n ⊓ B n) (by simpa using tendsto_inf hA hB)) ?_
            simpa using tendsto_inf (hf ι X A hA) (hf ι Y B hB)
          map_top' := by simpa using ext ι ⊤
          map_bot' := by simpa using ext ι ⊥ }
      app_map {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq ι X
        refine eq_of_tendsto (hf κ _ (fun n => (A n).map t) (by simpa only [φ.app_map] using tendsto_map t hA)) ?_
        simp only [ψ.app_map]
        exact tendsto_map t (hf ι X A hA)
      app_comap {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq κ X
        refine eq_of_tendsto (hf ι _ (fun n => (A n).comap t)
          (by simpa only [φ.app_comap] using tendsto_comap t hA)) ?_
        simp only [ψ.app_comap]
        exact tendsto_comap t (hf κ X A hA) }
  refine ⟨χ, ⟨ext, fun ι _ X Y => ?_⟩, fun χ' ⟨ext', scale⟩ => PP.Hom.ext fun ι _ X => ?_⟩
  · obtain ⟨A, hA⟩ := seq ι X
    obtain ⟨B, hB⟩ := seq ι Y
    refine tendsto_nhds_unique (tendsto_rel (hf ι X A hA) (hf ι Y B hB)) ?_
    simpa only [h] using tendsto_mul c (tendsto_rel hA hB)
  · obtain ⟨A, hA⟩ := seq ι X
    refine eq_of_tendsto ?_ (hf ι X A hA)
    simpa only [tendsto_iff, ← ext', scale, ← mul_add, mul_zero] using tendsto_mul c (tendsto_iff.1 hA)
end Extend

end AbcFoundations.RelLength
