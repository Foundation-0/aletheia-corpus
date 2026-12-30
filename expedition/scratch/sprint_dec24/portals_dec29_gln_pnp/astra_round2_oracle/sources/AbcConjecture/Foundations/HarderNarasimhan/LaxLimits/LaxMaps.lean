module

public import AbcConjecture.Foundations.HarderNarasimhan.LaxMaps
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Endomorphisms

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.HarderNarasimhan
variable {K : Type} [Field K] {M N P : FiniteLengthSystem.{0} K}

theorem directSumSub_unit_eq (A : M.Sub Unit) : (directSumSub fun _ : Unit => A) = A :=
  PP.Sub.ext fun x => (mem_directSumSub _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem act_compLeft {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] (f : W →ₗ[K] W')
    {ι κ : Type} [Fintype ι] (t : Matrix κ ι K) :
    act W' t ∘ₗ f.compLeft ι = f.compLeft κ ∘ₗ act W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [act_apply, map_sum]

def Lax.ofLinear (f : M.W →ₗ[K] N.W)
    (mem : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), A.1.map (f.compLeft ι) ∈ N.D ι)
    (rel : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), B ≤ A → N.rel ⟨_, mem ι A⟩ ⟨_, mem ι B⟩ ≤ M.rel A B) :
    Lax M N where
  app ι _ := ⟨fun A => ⟨_, mem ι A⟩, fun _ _ h => Submodule.map_mono h⟩
  app_sup A B := Subtype.ext (Submodule.map_sup _ _ _)
  app_map t A := Subtype.ext <| by
    change (A.1.map _).map _ = (A.1.map _).map _
    rw [← Submodule.map_comp, ← Submodule.map_comp, act_compLeft]
  lip {ι} _ A B h := by
    rw [← FiniteLengthSystem.toReal_rel_of_le h, ← FiniteLengthSystem.toReal_rel_of_le (M := N) (Submodule.map_mono h)]
    exact ENNReal.toReal_mono (FiniteLengthSystem.rel_ne_top _ _) (rel ι A B h)
  app_bot ι _ := Subtype.ext (Submodule.map_bot _)

section Sq
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

omit [Fintype κ] in
theorem liftSq_le_iff {A B : M.Sub κ} {ι : Type} {S T : Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    PP.liftSq A B S ≤ PP.liftSq A B T ↔ S ≤ T := by
  refine ⟨fun h q hq => ?_, fun h x ⟨hx, hS⟩ => ⟨hx, h hS⟩⟩
  choose y hy using fun i => Submodule.Quotient.mk_surjective _ (q i)
  obtain rfl : q = fun i => Submodule.Quotient.mk (y i) := funext fun i => (hy i).symm
  exact (h (show (fun p : ι × κ => (y p.1).1 p.2) ∈ PP.liftSq A B S from ⟨fun i => (y i).2, hq⟩)).2

theorem mem_liftSq_bot {A B : M.Sub κ} (h : B ≤ A) {ι : Type} {x : ι × κ → M.W} :
    x ∈ PP.liftSq A B (⊥ : Submodule K (ι → _)) ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 := by
  constructor
  · rintro ⟨hx, h0⟩ i
    exact (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun (show _ = 0 from h0) i)
  · exact fun hx => ⟨fun i => h (hx i), funext fun i => (Submodule.Quotient.mk_eq_zero _).2 (hx i)⟩

open Classical in
def rowMat (ι : Type) (t : Matrix κ' κ K) : Matrix (ι × κ') (ι × κ) K :=
  fun p q => if q.1 = p.1 then t p.2 q.2 else 0
omit [Fintype κ'] in
theorem act_rowMat {ι : Type} [Fintype ι] (t : Matrix κ' κ K) (x : ι × κ → M.W) (i : ι) :
    (fun k => act M.W (rowMat ι t) x (i, k)) = act M.W t fun k => x (i, k) := by
  funext k
  rw [act_apply, Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ hj => by simp [rowMat, hj]) (by simp)]
  simp [act_apply, rowMat]

theorem exists_lax_sq {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    ∃ ρ : Lax (M.toLen.sq A B hBA (FiniteLengthSystem.rel_ne_top _ _)) (M.toLen.sq P Q hQP (FiniteLengthSystem.rel_ne_top _ _)),
      ∀ (T) (x : Unit × κ' → M.W), x ∈ PP.liftSq P Q (ρ.app Unit T).1 ↔
        ∃ y ∈ PP.liftSq A B T.1, ((fun k => x ((), k)) - act M.W t fun k => y ((), k)) ∈ Q.1 := by
  let g : A.1 →ₗ[K] P.1 := ((act M.W t).domRestrict A.1).codRestrict P.1 fun a => hA ⟨a.1, a.2, rfl⟩
  let f : (A.1 ⧸ B.1.comap A.1.subtype) →ₗ[K] (P.1 ⧸ Q.1.comap P.1.subtype) :=
    Submodule.mapQ _ _ g fun a ha => hB ⟨a.1, ha, rfl⟩
  have key : ∀ (ι : Type) [Fintype ι] (T : Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)),
      PP.liftSq P Q (T.map (f.compLeft ι)) = (PP.liftSq A B T).map (act M.W (rowMat ι t)) ⊔ PP.liftSq P Q ⊥ := by
    intro ι _ T
    refine le_antisymm ?_ (sup_le ?_ (liftSq_le_iff.2 bot_le))
    · rintro x ⟨hx, q, hq, e⟩
      choose y hy using fun i => Submodule.Quotient.mk_surjective _ (q i)
      obtain rfl : q = fun i => Submodule.Quotient.mk (y i) := funext fun i => (hy i).symm
      refine Submodule.mem_sup.2 ⟨_, ⟨fun p => (y p.1).1 p.2, ⟨fun i => (y i).2, hq⟩, rfl⟩,
        x - act M.W (rowMat ι t) fun p => (y p.1).1 p.2, (mem_liftSq_bot hQP).2 fun i => ?_, add_sub_cancel _ _⟩
      have := (Submodule.Quotient.eq _).1 (show Submodule.Quotient.mk _ = Submodule.Quotient.mk (g (y i)) from
        (congrFun e i).symm)
      have e' := act_rowMat t (fun p => (y p.1).1 p.2) i
      change ((fun k => x (i, k)) - fun k => act M.W (rowMat ι t) (fun p => (y p.1).1 p.2) (i, k)) ∈ Q.1
      rw [e']
      exact this
    · rintro _ ⟨y, ⟨hy, hT⟩, rfl⟩
      refine ⟨fun i => act_rowMat t y i ▸ hA ⟨_, hy i, rfl⟩, _, hT, funext fun i => ?_⟩
      exact congrArg Submodule.Quotient.mk (Subtype.ext (act_rowMat t y i).symm)
  have mem : ∀ (ι : Type) [Fintype ι] (T : (M.toLen.sq A B hBA (FiniteLengthSystem.rel_ne_top _ _)).Sub ι),
      T.1.map (f.compLeft ι) ∈ (M.toLen.sq P Q hQP (FiniteLengthSystem.rel_ne_top _ _)).D ι := fun ι _ T => by
    have := M.sup_mem (M.map_mem (rowMat ι t) T.2) ((PP.sq P Q hQP).bot_mem ι)
    exact (congrArg (· ∈ M.D (ι × κ')) (key ι T.1)).mpr this
  refine ⟨Lax.ofLinear f mem fun ι _ T T' _ => ?_, fun T x => ?_⟩
  · let O : M.Sub (ι × κ') := ⟨PP.liftSq P Q ⊥, (PP.sq P Q hQP).bot_mem ι⟩
    have := (M.rel_sup_le _ _ O).trans (M.rel_map_le (rowMat ι t) ⟨PP.liftSq A B T.1, T.2⟩ ⟨PP.liftSq A B T'.1, T'.2⟩)
    refine le_of_eq_of_le ?_ this
    exact congrArg₂ M.rel (Subtype.ext (key ι T.1)) (Subtype.ext (key ι T'.1))
  · refine (iff_of_eq (congrArg (x ∈ ·) (key Unit T.1))).trans ⟨fun hx => ?_, fun ⟨y, hy, hx⟩ => ?_⟩
    · obtain ⟨_, ⟨y, hy, rfl⟩, c, hc, rfl⟩ := Submodule.mem_sup.1 hx
      refine ⟨y, hy, ?_⟩
      rw [← act_rowMat]
      convert (mem_liftSq_bot hQP).1 hc () using 1
      funext k
      simp
    · refine Submodule.mem_sup.2 ⟨_, ⟨y, hy, rfl⟩, x - act M.W (rowMat Unit t) y,
        (mem_liftSq_bot hQP).2 fun i => ?_, add_sub_cancel _ _⟩
      rw [← act_rowMat] at hx
      exact hx
end Sq

end AbcFoundations.HarderNarasimhan
