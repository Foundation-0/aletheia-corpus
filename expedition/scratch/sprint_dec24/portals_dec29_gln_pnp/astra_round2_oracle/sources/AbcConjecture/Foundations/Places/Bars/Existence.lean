module

public import AbcConjecture.Foundations.Places.Bars.NormalForm
public import AbcConjecture.Foundations.Places.Bars.PureLattice
public import AbcConjecture.Foundations.Places.JoinDegree

@[expose] public section

noncomputable section
namespace AbcFoundations
namespace BarExtension
open PP PP.Sub Matrix Closed

variable {M : FiniteLengthSystem.{0} ℚ} {T : Closed} {A : Type} {U : A → M.Sub Unit} {V : A → T.Sub Unit}
  {ι κ : Type} [Fintype ι] [Fintype κ]

section
variable (pure : ∀ a, T.Pure (V a))
include pure

theorem span_mem {ρ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (a : κ → A) :
    (span v fun i => V (a i)) ∈ T.C ρ ∧ (span v fun i => V (a i)) ≤ T.o.pow ρ :=
  ⟨span_mem_C v fun _ => (pure _).1, span_le_pow v fun _ => (pure _).2.1.trans (PP.Sub.pow_unit _).le⟩

omit pure in
theorem eval_int (d : Nf A ι) : d.eval V = ((span d.v fun i => V (d.a i)) ⊓ comap d.k ⊥).map d.p := by
  rw [Nf.eval, intCastMatrix_int, intCastMatrix_int, intCastMatrix_int]

theorem eval_mem (d : Nf A ι) : d.eval V ∈ T.C ι ∧ d.eval V ≤ T.o.pow ι := by
  have h := span_mem pure d.v d.a
  rw [eval_int]
  exact ⟨T.map_mem'' _ _ (T.inf_comap _ _ h.1 _ (T.bot_mem' _)), map_le_o _ (inf_le_left.trans h.2)⟩

theorem rk_eval (d : Nf A ι) : T.rk (T.sat (d.eval V)) =
    T.rk (T.sat (span (fromRows d.k d.p * d.v) fun i => V (d.a i))) -
      T.rk (T.sat (span (d.k * d.v) fun i => V (d.a i))) := by
  obtain ⟨hX, ho⟩ := span_mem pure d.v d.a
  have h₁ := rk_sat_map d.k hX ho
  have h₂ := rk_sat_map (fromRows d.k d.p) hX ho
  have h₃ := rk_sat_map d.p (T.inf_comap d.k _ hX _ (T.bot_mem' _)) (inf_le_left.trans ho)
  rw [inf_assoc, ← ker_fromRows] at h₃
  rw [← map_span, ← map_span, eval_int]
  linarith

def barNf (d : Nf A ι) : PureSub T ι := pureSaturation (d.eval V) (eval_mem pure d).1 (eval_mem pure d).2

theorem barNf_gen (a : A) : (barNf pure (Nf.gen a)).1 = V a := by
  change T.sat _ = _
  rw [Nf.eval_gen, sat_eq (pure a)]

theorem barNf_inf (d d' : Nf A ι) : barNf pure (d.inf d') = barNf pure d ⊓ barNf pure d' := by
  refine Subtype.ext ?_
  change T.sat _ = T.sat _ ⊓ T.sat _
  rw [Nf.eval_inf, sat_inf (eval_mem pure d).1 (eval_mem pure d).2 (eval_mem pure d').1 (eval_mem pure d').2]

theorem barNf_map (t : Matrix κ ι ℤ) (d : Nf A ι) : barNf pure (d.map t) = saturatedImage t (barNf pure d) := by
  refine Subtype.ext ?_
  change T.sat _ = T.sat (Sub.map t (T.sat _))
  rw [Nf.eval_map, intCastMatrix_int, sat_map_sat t (eval_mem pure d).1 (eval_mem pure d).2]
end

theorem d1_map_le (t : Matrix κ ι ℚ) (S S' : M.Sub ι) :
    ValLat.d1 (S.map t : M.Sub κ) (S'.map t) ≤ ValLat.d1 S S' :=
  (le_add_of_nonneg_right (ValLat.d1_nonneg _ _)).trans (FiniteLengthSystem.d1_map_add_d1_ker t S S')

theorem exists_bar (gen : ∀ (ι : Type) [Fintype ι], M.WordClosure (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.Pure (V a)) (top : ∃ a, U a = ⊤)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.rk (T.sat (span v fun i => V (a i))) = FiniteLengthSystem.lg (colSpan v fun i => U (a i))) :
    ∃ f : ∀ (ι : Type) [Fintype ι], M.Sub ι → PureSub T ι, (∀ a, (f Unit (U a)).1 = V a) ∧
      (∀ (ι : Type) [Fintype ι] (S : M.Sub ι), T.rk (f ι S).1 = FiniteLengthSystem.lg S) ∧
      (∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), f ι (S ⊓ S') = f ι S ⊓ f ι S') ∧
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
        f κ (S.map (intCastMatrix₂ ℚ t)) = saturatedImage t (f ι S) := by
  let P : ∀ (ι : Type) [Fintype ι], M.Sub ι → PureSub T ι → Prop := fun ι _ S X =>
    ∃ d : Nf A ι, d.eval U = S ∧ barNf pure d = X
  have val_eq : ∀ (ι : Type) [Fintype ι] {S X}, P ι S X → val X = val S := by
    rintro ι _ _ _ ⟨d, rfl, rfl⟩
    change T.rk (T.sat (d.eval V)) = FiniteLengthSystem.lg (M := M) (d.eval U)
    rw [rk_eval pure, Nf.length_eval_normalForm, rk, rk, colSpan_eq_span, colSpan_eq_span]
  have inf : ∀ (ι : Type) [Fintype ι] {S X S' X'}, P ι S X → P ι S' X' → P ι (S ⊓ S') (X ⊓ X') := by
    rintro ι _ _ _ _ _ ⟨d, rfl, rfl⟩ ⟨d', rfl, rfl⟩
    exact ⟨d.inf d', Nf.eval_inf U d d', barNf_inf pure d d'⟩
  have dense : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), S ∈ ValLat.cl {B | ∃ X, P ι B X} := fun ι _ S ε hε => by
    obtain ⟨B, hB, near⟩ := (Set.eq_univ_iff_forall.1 (gen ι) S) ε hε
    obtain ⟨d, rfl⟩ := Nf.exists_eval_eq top hB
    exact ⟨_, ⟨_, d, rfl, rfl⟩, near⟩
  choose f ext val_f inf_f using fun (ι : Type) [Fintype ι] => ValLat.exists_extend (val_eq ι) (inf ι) (dense ι)
  have lip : ∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), ValLat.d1 (f ι S) (f ι S') ≤ ValLat.d1 S S' := fun ι _ =>
    ValLat.d1_map_le (Monotone.of_map_inf (inf_f ι)) (val_f ι)
  refine ⟨f, fun a => ?_, val_f, inf_f, fun ι κ _ _ t => ?_⟩
  · rw [ext Unit _ _ ⟨Nf.gen a, Nf.eval_gen U a, rfl⟩, barNf_gen]
  · refine ValLat.eq_of_dense (dense ι) (fun _ _ => (lip κ _ _).trans (d1_map_le ..))
      (fun _ _ => (d1_saturatedImage_le ..).trans (lip ι _ _)) ?_
    rintro _ ⟨_, d, rfl, rfl⟩
    rw [ext ι _ _ ⟨d, rfl, rfl⟩, ext κ _ _ ⟨d.map t, Nf.eval_map U t d, rfl⟩, barNf_map]

end BarExtension
end AbcFoundations
