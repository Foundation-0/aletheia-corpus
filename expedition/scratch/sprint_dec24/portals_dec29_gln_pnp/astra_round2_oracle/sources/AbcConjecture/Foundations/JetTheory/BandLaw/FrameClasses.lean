module

public import AbcConjecture.Foundations.JetTheory.HyperplanePoints

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ}

namespace BandLaw

theorem two_le_q : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem digit_natCast (n : ℕ) (hn : n < p) : dig p 0 ((n : ℕ) : ZMod (p ^ (j + 1))) = n := by
  have : n < p ^ (j + 1) := hn.trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [dig, ZMod.val_cast_of_lt this, pow_zero, Nat.div_one]

theorem digit_val (c : ZMod p) : dig p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  rw [digit_natCast _ (ZMod.val_lt c), ZMod.natCast_zmod_val]

theorem reduceVecModP_eA (l : ℕ) : reduceVecModP (eA l : AA p j) = Finsupp.single l 1 := by
  have one : dig p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
    simpa using digit_natCast (j := j) 1 (Fact.out : p.Prime).one_lt
  rw [reduceVecModP, Finsupp.mapRange_single, one]

theorem reduceVecModP_add (a b : AA p j) : reduceVecModP (a + b) = reduceVecModP a + reduceVecModP b :=
  Finsupp.ext fun l => digit_zero_add (a l) (b l)

theorem reduceVecModP_smul (c : ZMod (p ^ (j + 1))) (a : AA p j) : reduceVecModP (c • a) = dig p 0 c • reduceVecModP a :=
  Finsupp.ext fun l => digit_zero_mul c (a l)

theorem exists_reduceVecModP (d : Vec p) : ∃ a : AA p j, reduceVecModP a = d :=
  ⟨d.mapRange (fun c => ((c.val : ℕ) : ZMod (p ^ (j + 1)))) (by simp), Finsupp.ext fun l => digit_val (d l)⟩

theorem exists_class (g : FinitaryGLZModPow p j) : ∃ c : FinitaryGL p, ∀ a, c.1 (reduceVecModP a) = reduceVecModP (g.1 a) :=
  let ⟨b, _, hb, _⟩ := exists_finitaryGL_reduction (p := p) (n := j)
  ⟨⟨(b g).1, (b g).2⟩, hb g⟩

omit [Fact p.Prime] in
theorem fr_one (l : ℕ) : fr (1 : FinitaryGLZModPow p j) l = eA l := rfl

theorem reduceVecModP_fr_ne (g : FinitaryGLZModPow p j) (i : ℕ) : reduceVecModP (fr g i) ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_class g
  rw [← hc, reduceVecModP_eA]
  simp

theorem indep_single {i i' : ℕ} (h : i ≠ i') :
    LinearIndependent (ZMod p) ![(Finsupp.single i 1 : Vec p), Finsupp.single i' 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  have e₁ := DFunLike.congr_fun e i
  have e₂ := DFunLike.congr_fun e i'
  simp [h, h.symm] at e₁ e₂
  exact ⟨e₁, e₂⟩

theorem exists_fr {i : ℕ} {a : AA p j} (ha : ¬ InInitialSpan p i (reduceVecModP a)) :
    ∃ g : FinitaryGLZModPow p j, fr g i = a ∧ ∀ l < i, fr g l = eA l := by
  have ind : LinearIndependent (ZMod p) fun l : Fin (i + 1) =>
      reduceVecModP ((Fin.snoc (fun l : Fin i => eA l) a : Fin (i + 1) → AA p j) l) := by
    have e := Fin.comp_snoc (reduceVecModP : AA p j → Vec p) (fun l : Fin i => eA l) a
    rw [← Function.comp_def reduceVecModP, e, linearIndependent_finSnoc]
    simp only [Function.comp_def, reduceVecModP_eA]
    refine ⟨(Finsupp.basisSingleOne (R := ZMod p)).linearIndependent.comp Fin.val Fin.val_injective, fun h => ha ?_⟩
    have le : Submodule.span (ZMod p) (Set.range fun l : Fin i => (Finsupp.single l 1 : Vec p)) ≤ SubspaceAtIndex p i := by
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact Finsupp.single_mem_supported _ _ (by simp)
    exact Finset.coe_subset.1 (le h)
  obtain ⟨g, hg⟩ := exists_frame _ ind Fin.valEmbedding
  exact ⟨g, by simpa using hg (Fin.last i), fun l hl =>
    (hg (Fin.castSucc ⟨l, hl⟩)).trans (by rw [Fin.snoc_castSucc])⟩

theorem inInitialSpan_zero {d : Vec p} : InInitialSpan p 0 d ↔ d = 0 := by simp [InInitialSpan]

theorem ne_zero_of_not_inInitialSpan {i : ℕ} {d : Vec p} (h : ¬ InInitialSpan p i d) : d ≠ 0 := by
  rintro rfl
  exact h (by simp [InInitialSpan])

theorem exists_fr_zero {a : AA p j} (ha : reduceVecModP a ≠ 0) : ∃ g : FinitaryGLZModPow p j, fr g 0 = a :=
  (exists_fr (i := 0) (by rwa [inInitialSpan_zero])).imp fun _ h => h.1

theorem eventually_support {R : Type} [Zero R] (a : ℕ →₀ R) : ∀ᶠ n in atTop, a.support ⊆ Finset.range n :=
  (eventually_gt_atTop (a.support.sup id)).mono fun _ hn _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hn)

theorem span_le_Ad {d : Vec p} {n : ℕ} (h : d.support ⊆ Finset.range n) : Submodule.span (ZMod p) {d} ≤ SubspaceAtIndex p n := by
  rw [Submodule.span_singleton_le_iff_mem]
  exact Finset.coe_subset.2 h

theorem eventually_span_le (d : Vec p) : ∀ᶠ n in atTop, Submodule.span (ZMod p) {d} ≤ SubspaceAtIndex p n :=
  (eventually_support d).mono fun _ => span_le_Ad

theorem exists_form {d : Vec p} (hd : d ≠ 0) : ∃ φ : Form p, FinForm p φ ∧ φ d ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd
  refine ⟨Finsupp.lapply i, ⟨fun e => hi ?_, (eventually_gt_atTop i).mono fun n hn => ?_⟩, hi⟩
  · exact DFunLike.congr_fun e d
  · simp [e, hn.ne']

theorem finForm_lapply (i : ℕ) : FinForm p (Finsupp.lapply i) := by
  refine ⟨fun e => ?_, (eventually_gt_atTop i).mono fun n hn => by simp [e, hn.ne']⟩
  simpa using DFunLike.congr_fun e (Finsupp.single i 1)

theorem FinForm.eventually {φ : Form p} (hφ : FinForm p φ) :
    ∀ᶠ d in atTop, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 :=
  let ⟨n, hn⟩ := eventually_atTop.1 hφ.2
  (eventually_ge_atTop n).mono fun _ hd i hi => hn i (hd.trans hi)

theorem comp_class {g : FinitaryGLZModPow p j} {i : ℕ} (hg : FinitaryGLRing.MemFiniteLevel g i) {c : FinitaryGL p} (hc : ∀ a, c.1 (reduceVecModP a) = reduceVecModP (g.1 a))
    {φ : Form p} (hφ : VanishesOnInitialSpan p i φ) : φ ∘ₗ c.1.symm.toLinearMap = φ := by
  have van : ∀ d : Vec p, d.support ⊆ Finset.range i → φ d = 0 := fun d hd => by
    rw [← d.sum_single, map_finsuppSum]
    refine Finset.sum_eq_zero fun l hl => ?_
    beta_reduce
    rw [← Finsupp.smul_single_one, φ.map_smul, hφ l (Finset.mem_range.1 (hd hl)), smul_eq_mul, mul_zero]
  have e : φ ∘ₗ c.1.toLinearMap = φ := by
    refine Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_
    change φ (c.1 (Finsupp.single l 1)) = φ (Finsupp.single l 1)
    rw [← reduceVecModP_eA (j := j), hc]
    rcases lt_or_ge l i with hl | hl
    · rw [van (reduceVecModP (fr g l)) (Finsupp.support_mapRange.trans (hg.2 l hl)), reduceVecModP_eA, hφ l hl]
    · rw [hg.1 l hl]
  refine LinearMap.ext fun d => ?_
  simpa using (DFunLike.congr_fun e (c.1.symm d)).symm

def lineA (j : ℕ) : OnePoint (ZMod p) → AA p j
  | OnePoint.infty => eA 1
  | (s : ZMod p) => eA 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • eA 1
def colineVector (j : ℕ) : OnePoint (ZMod p) → AA p j
  | OnePoint.infty => eA 0
  | (_ : ZMod p) => eA 1

omit [Fact p.Prime] in
theorem fE_lineA_eq_lineV (v : OnePoint (ZMod p)) : fE (lineA j v) = planeLine (fE (eA 0)) (fE (eA 1)) v := by
  cases v with
  | infty => rfl
  | coe s => exact (form_add ιE _ _).trans (by rw [form_smul]; rfl)

omit [Fact p.Prime] in
theorem fE_colineVector_eq_colineVar (v : OnePoint (ZMod p)) : fE (colineVector j v) = colineVar (fE (eA 0)) (fE (eA 1)) v := by
  cases v <;> rfl

theorem reduceVecModP_lineA (v : OnePoint (ZMod p)) :
    reduceVecModP (lineA j v) = planeLine₂ p (Finsupp.single 0 1) (Finsupp.single 1 1) v := by
  cases v with
  | infty => exact reduceVecModP_eA 1
  | coe s => exact (reduceVecModP_add _ _).trans (by rw [reduceVecModP_smul, digit_val, reduceVecModP_eA, reduceVecModP_eA]; rfl)

omit [Fact p.Prime] in
theorem support_lineVector_subset (v : OnePoint (ZMod p)) :
    (lineA j v).support ⊆ Finset.range 2 ∧ (colineVector j v).support ⊆ Finset.range 2 := by
  have s : ∀ l < 2, (eA l : AA p j).support ⊆ Finset.range 2 := fun l hl =>
    Finsupp.support_single_subset.trans (by simpa using hl)
  cases v with
  | infty => exact ⟨s 1 one_lt_two, s 0 two_pos⟩
  | coe c =>
    exact ⟨Finsupp.support_add.trans (Finset.union_subset (s 0 two_pos) (Finsupp.support_smul.trans (s 1 one_lt_two))),
      s 1 one_lt_two⟩

theorem exists_fr_line (v : OnePoint (ZMod p)) : ∃ g : FinitaryGLZModPow p j, fr g 0 = lineA j v ∧ fr g 1 = colineVector j v ∧
    Submodule.span (ZMod (p ^ (j + 1))) (fr g '' (({0, 1} : Finset ℕ) : Set ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (fr (1 : FinitaryGLZModPow p j) '' (({0, 1} : Finset ℕ) : Set ℕ)) := by
  have ind : LinearIndependent (ZMod p) fun l : Fin 2 => reduceVecModP ((![lineA j v, colineVector j v] : Fin 2 → AA p j) l) := by
    have e : (fun l : Fin 2 => reduceVecModP ((![lineA j v, colineVector j v] : Fin 2 → AA p j) l)) =
        ![reduceVecModP (lineA j v), reduceVecModP (colineVector j v)] := by
      ext1 l; fin_cases l <;> rfl
    rw [e, reduceVecModP_lineA]
    cases v with
    | infty => simpa [planeLine₂, colineVector, reduceVecModP_eA] using indep_single (p := p) (one_ne_zero (α := ℕ))
    | coe s =>
      rw [LinearIndependent.pair_iff]
      intro a b e
      have e₁ := DFunLike.congr_fun e 0
      have e₂ := DFunLike.congr_fun e 1
      simp [planeLine₂, colineVector, reduceVecModP_eA] at e₁ e₂
      exact ⟨e₁, by simpa [e₁] using e₂⟩
  obtain ⟨g, hg⟩ := exists_frame _ ind Fin.valEmbedding
  have h₀ : fr g 0 = lineA j v := hg 0
  have h₁ : fr g 1 = colineVector j v := hg 1
  refine ⟨g, h₀, h₁, ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_pair, h₀, h₁, fr_one]
  cases v with
  | infty => rw [Set.pair_comm]; rfl
  | coe s =>
    refine Submodule.ext fun x => ?_
    simp only [Submodule.mem_span_pair, lineA, colineVector]
    constructor <;> rintro ⟨a, b, rfl⟩
    · exact ⟨a, a * s.val + b, by module⟩
    · exact ⟨a, b - a * s.val, by module⟩

end BandLaw

end AbcFoundations.JetTheory
