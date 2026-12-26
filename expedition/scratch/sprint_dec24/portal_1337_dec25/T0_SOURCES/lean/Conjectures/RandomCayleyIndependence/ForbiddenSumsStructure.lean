import Conjectures.RandomCayleyIndependence.ForbiddenSumsChain
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Data.ZMod.QuotientRing

/-!
# Forbidden sums: structure

Structure of finite abelian groups: a large mixed-radix quotient with small exponent kernel, and chains over elementary quotients.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace RandomCayleyIndependence.ForbiddenSums

/-- Structure of a product of cyclic prime-power groups: a top block of large cyclic factors
(with an integer embedding) and a kernel of small exponent. -/
theorem struct_pi (w : ℕ) : ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (q e : ι → ℕ),
    Fintype.card ι = n → (∀ i, (q i).Prime) →
    ∃ (k : ℕ) (Q : Type) (_ : AddCommGroup Q) (_ : Finite Q)
      (φ : (∀ i, ZMod (q i ^ e i)) →+ Q), Function.Surjective φ ∧ Emb Q k ∧
      2 ^ (w * k) ≤ Nat.card Q ∧
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2 ^ w ∧ ∀ x, φ x = 0 → m • x = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ _ q e hn hq
  classical
  -- the key making a canonical chosen index per prime
  set key : ι → ℕ := fun i => e i * (Fintype.card ι + 1) + (Fintype.equivFin ι i).val with hkey
  have hkey_lt : ∀ i j, e i < e j → key i < key j := by
    intro i j h
    have hi := (Fintype.equivFin ι i).2
    have h1 : (e i + 1) * (Fintype.card ι + 1) ≤ e j * (Fintype.card ι + 1) :=
      Nat.mul_le_mul_right _ h
    simp only [hkey]
    nlinarith
  have hkey_inj : ∀ i j, key i = key j → i = j := by
    intro i j h
    have hi := (Fintype.equivFin ι i).2
    have hj := (Fintype.equivFin ι j).2
    have h1 : e i = e j := by
      rcases lt_trichotomy (e i) (e j) with hlt | heq | hgt
      · have := hkey_lt _ _ hlt; omega
      · exact heq
      · have := hkey_lt _ _ hgt; omega
    have h2 : (Fintype.equivFin ι i).val = (Fintype.equivFin ι j).val := by
      simp only [hkey] at h
      rw [h1] at h
      omega
    exact (Fintype.equivFin ι).injective (Fin.ext h2)
  set ch : ι → Prop := fun i => ∀ j, q j = q i → key j ≤ key i with hch
  have hch_ex : ∀ i, ∃ i0, ch i0 ∧ q i0 = q i ∧ e i ≤ e i0 := by
    intro i
    obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (univ.filter fun j => q j = q i) key
      ⟨i, by simp⟩
    rw [Finset.mem_filter] at hi0
    refine ⟨i0, ?_, hi0.2, ?_⟩
    · intro j hj
      exact hmax j (by simp [hj, hi0.2])
    · by_contra hlt
      push Not at hlt
      have := hkey_lt _ _ hlt
      have := hmax i (by simp)
      omega
  have hch_uniq : ∀ i j, ch i → ch j → q i = q j → i = j := by
    intro i j hi hj hij
    exact hkey_inj _ _ (le_antisymm (hj i hij) (hi j hij.symm))
  set a : {i // ch i} → ℕ := fun i => q i.1 ^ e i.1 with ha
  set N1 : ℕ := ∏ i : {i // ch i}, a i with hN1
  have hapos : ∀ i, 0 < a i := fun i => Nat.pow_pos (hq i.1).pos
  have hN1pos : 0 < N1 := Finset.prod_pos fun i _ => hapos i
  have hdvd : ∀ i : ι, q i ^ e i ∣ N1 := by
    intro i
    obtain ⟨i0, h0, hq0, he0⟩ := hch_ex i
    refine (pow_dvd_pow (q i) he0).trans ?_
    have : q i ^ e i0 = a ⟨i0, h0⟩ := by simp [ha, hq0]
    rw [this]
    exact Finset.dvd_prod_of_mem a (mem_univ _)
  by_cases hbig : N1 ≤ 2 ^ w
  · refine ⟨0, PUnit, inferInstance, inferInstance, 0, fun _ => ⟨0, Subsingleton.elim _ _⟩,
      ?_, ?_, ?_⟩
    · simpa using emb_unit
    · simp
    · refine ⟨N1, hN1pos, hbig, fun x _ => ?_⟩
      funext i
      simp only [Pi.smul_apply, Pi.zero_apply]
      rw [nsmul_eq_mul]
      have : ((N1 : ℕ) : ZMod (q i ^ e i)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (hdvd i)
      rw [this, zero_mul]
  · push Not at hbig
    have hne : ∃ i0, ch i0 := by
      by_contra hno
      push Not at hno
      have : IsEmpty {i // ch i} := ⟨fun i => hno i.1 i.2⟩
      have h1 : N1 = 1 := by simp [hN1]
      have := Nat.one_le_two_pow (n := w)
      omega
    obtain ⟨i0, hi0⟩ := hne
    have hcard : Fintype.card {i // ¬ ch i} < n := by
      rw [← hn]
      exact Fintype.card_subtype_lt (p := fun i => ¬ ch i) (x := i0) (by simpa using hi0)
    obtain ⟨k', Q', _, _, φ', hsurj', hemb', hcardQ', m, hm1, hm2, hm3⟩ :=
      ih _ hcard {i // ¬ ch i} (fun i => q i.1) (fun i => e i.1) rfl (fun i => hq i.1)
    have hcop : Pairwise (Function.onFun Nat.Coprime a) := by
      intro i j hij
      have hqij : q i.1 ≠ q j.1 := by
        intro h
        exact hij (Subtype.ext (hch_uniq _ _ i.2 j.2 h))
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hq _) (hq _)).2 hqij)
    have : NeZero N1 := ⟨hN1pos.ne'⟩
    set ψ : (∀ i : {i // ch i}, ZMod (a i)) ≃+* ZMod N1 := (ZMod.prodEquivPi a hcop).symm with hψ
    let resC : (∀ i, ZMod (q i ^ e i)) →+ ∀ i : {i // ch i}, ZMod (a i) :=
      { toFun := fun x i => x i.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
    let resR : (∀ i, ZMod (q i ^ e i)) →+ ∀ i : {i // ¬ ch i}, ZMod (q i.1 ^ e i.1) :=
      { toFun := fun x i => x i.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine ⟨k' + 1, ZMod N1 × Q', inferInstance, inferInstance,
      AddMonoidHom.prod (ψ.toAddEquiv.toAddMonoidHom.comp resC) (φ'.comp resR), ?_,
      emb_prod N1 Q' k' hemb', ?_, m, hm1, hm2, ?_⟩
    · rintro ⟨z, b⟩
      obtain ⟨y, hy⟩ := hsurj' b
      obtain ⟨xC, hxC⟩ := ψ.surjective z
      refine ⟨fun i => if h : ch i then xC ⟨i, h⟩ else y ⟨i, h⟩, ?_⟩
      have h1 : resC (fun i => if h : ch i then xC ⟨i, h⟩ else y ⟨i, h⟩) = xC := by
        funext i
        simp [resC, i.2]
      have h2 : resR (fun i => if h : ch i then xC ⟨i, h⟩ else y ⟨i, h⟩) = y := by
        funext i
        simp [resR, i.2]
      refine Prod.ext ?_ ?_
      · simp only [AddMonoidHom.prod_apply, AddMonoidHom.coe_comp, Function.comp_apply]
        rw [h1]; exact hxC
      · simp only [AddMonoidHom.prod_apply, AddMonoidHom.coe_comp, Function.comp_apply]
        rw [h2]; exact hy
    · rw [Nat.card_prod, Nat.card_zmod, pow_mul, pow_succ]
      calc (2 ^ w) ^ k' * 2 ^ w = 2 ^ w * (2 ^ w) ^ k' := by ring
        _ ≤ N1 * Nat.card Q' := by
          refine Nat.mul_le_mul hbig.le ?_
          rwa [← pow_mul]
    · intro x hx
      simp only [AddMonoidHom.prod_apply, AddMonoidHom.coe_comp, Function.comp_apply,
        Prod.mk_eq_zero] at hx
      have hC : resC x = 0 := by
        have := hx.1
        exact (map_eq_zero_iff ψ.toAddEquiv.toAddMonoidHom ψ.injective).1 this
      have hR := hm3 (resR x) hx.2
      funext i
      simp only [Pi.smul_apply, Pi.zero_apply]
      by_cases h : ch i
      · have : x i = 0 := congrFun hC ⟨i, h⟩
        rw [this, smul_zero]
      · exact congrFun hR ⟨i, h⟩

/-- Structure of a finite abelian group for threshold `2^w`. -/
theorem struct_group (w : ℕ) (G : Type) [AddCommGroup G] [Finite G] :
    ∃ (k : ℕ) (Q : Type) (_ : AddCommGroup Q) (_ : Finite Q) (φ : G →+ Q),
      Function.Surjective φ ∧ Emb Q k ∧ 2 ^ (w * k) ≤ Nat.card Q ∧
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2 ^ w ∧ ∀ x, φ x = 0 → m • x = 0 := by
  classical
  obtain ⟨ι, hι, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let g : G ≃+ ∀ i, ZMod (p i ^ e i) :=
    f.trans (DirectSum.linearEquivFunOnFintype ℤ ι (fun i => ZMod (p i ^ e i))).toAddEquiv
  obtain ⟨k, Q, _, _, φ, hs, hE, hc, m, hm1, hm2, hm3⟩ :=
    struct_pi w (Fintype.card ι) ι p e rfl hp
  refine ⟨k, Q, inferInstance, inferInstance, φ.comp g.toAddMonoidHom, ?_, hE, hc,
    m, hm1, hm2, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := hs y
    exact ⟨g.symm x, by simpa using hx⟩
  · intro x hx
    have := hm3 (g x) hx
    apply g.injective
    rw [map_nsmul, this, map_zero]

lemma exists_elem_quot (H : Type) [AddCommGroup H] [Finite H] (p : ℕ) [Fact p.Prime] :
    ∃ (d : ℕ) (π : H →+ (Fin d → ZMod p)), Function.Surjective π ∧
      ∀ h, π h = 0 → ∃ x : H, p • x = h := by
  classical
  have hpne : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set P : AddSubgroup H := (nsmulAddMonoidHom (α := H) p).range with hP
  have hV : ∀ v : H ⧸ P, p • v = 0 := by
    intro v
    induction v using QuotientAddGroup.induction_on with
    | H x =>
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      exact ⟨x, rfl⟩
  letI inst : Module (ZMod p) (H ⧸ P) := AddCommGroup.zmodModule hV
  have hfin : Module.Finite (ZMod p) (H ⧸ P) := Module.Finite.of_finite
  have hfree : Module.Free (ZMod p) (H ⧸ P) := Module.Free.of_divisionRing (ZMod p) (H ⧸ P)
  have hs : StrongRankCondition (ZMod p) := inferInstance
  let b : Module.Basis (Fin (Module.finrank (ZMod p) (H ⧸ P))) (ZMod p) (H ⧸ P) :=
    @Module.finBasis (ZMod p) (H ⧸ P) _ _ inst hfree hs hfin
  refine ⟨Module.finrank (ZMod p) (H ⧸ P),
    b.equivFun.toLinearMap.toAddMonoidHom.comp (QuotientAddGroup.mk' P), ?_, ?_⟩
  · intro y
    obtain ⟨v, hv⟩ := b.equivFun.surjective y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective v
    exact ⟨x, hv⟩
  · intro h hh
    have h2 : (QuotientAddGroup.mk h : H ⧸ P) = 0 :=
      (AddEquiv.map_eq_zero_iff b.equivFun.toAddEquiv).1 hh
    rw [QuotientAddGroup.eq_zero_iff] at h2
    obtain ⟨x, hx⟩ := h2
    exact ⟨x, hx⟩

/-- Cost of an elementary layer over `F_p` in a group of size at most `2^Lg`. -/
def kel (p Lg : ℕ) : ℕ := 10 + 3 * Nat.clog 2 (Lg + 1) + 3 * Nat.clog 2 p + seedBits p Lg

/-- Total cost of the elementary chain for a list of primes. -/
def costList (Lg : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: l => kel p Lg + costList Lg l

lemma seedBits_mono (p : ℕ) {d d' : ℕ} (h : d ≤ d') : seedBits p d ≤ seedBits p d' := by
  unfold seedBits ell
  have h1 : Nat.clog 2 (2 ^ 16 * (d + 1) ^ 5 * p ^ 4) ≤ Nat.clog 2 (2 ^ 16 * (d' + 1) ^ 5 * p ^ 4) :=
    Nat.clog_mono_right 2 (by gcongr)
  have h2 : Nat.log 2 d ≤ Nat.log 2 d' := Nat.log_mono_right h
  gcongr

lemma elem_hκ (p d Lg : ℕ) (hp : 2 ≤ p) (hd : d ≤ Lg) :
    1024 * (d + 1) ^ 3 * p ^ 3 * 2 ^ seedBits p d * ({0} : Finset (Fin d → ZMod p)).card * p ^ d
      ≤ p ^ d * 2 ^ kel p Lg := by
  have h1 : d + 1 ≤ 2 ^ Nat.clog 2 (Lg + 1) := (by omega : d + 1 ≤ Lg + 1).trans (Nat.le_pow_clog (by norm_num) _)
  have h2 : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog (by norm_num) _
  have h3 : 2 ^ seedBits p d ≤ 2 ^ seedBits p Lg :=
    Nat.pow_le_pow_right (by norm_num) (seedBits_mono p hd)
  have h4 : (d + 1) ^ 3 ≤ (2 ^ Nat.clog 2 (Lg + 1)) ^ 3 := by gcongr
  have h5 : p ^ 3 ≤ (2 ^ Nat.clog 2 p) ^ 3 := by gcongr
  simp only [Finset.card_singleton, mul_one, kel]
  calc 1024 * (d + 1) ^ 3 * p ^ 3 * 2 ^ seedBits p d * p ^ d
      ≤ 2 ^ 10 * (2 ^ Nat.clog 2 (Lg + 1)) ^ 3 * (2 ^ Nat.clog 2 p) ^ 3 * 2 ^ seedBits p Lg * p ^ d := by
        gcongr
        norm_num
    _ = p ^ d * 2 ^ (10 + 3 * Nat.clog 2 (Lg + 1) + 3 * Nat.clog 2 p + seedBits p Lg) := by
        rw [← pow_mul, ← pow_mul]
        rw [pow_add, pow_add, pow_add]
        ring

/-- The elementary chain for a group killed by a product of primes. -/
theorem good_elementary (Lg : ℕ) : ∀ (l : List ℕ), (∀ p ∈ l, p.Prime) →
    ∀ (H : Type) [AddCommGroup H] [Finite H], (∀ x : H, l.prod • x = 0) →
      Nat.card H ≤ 2 ^ Lg → ∃ c d, Good H c d ∧ d ≤ l.length ∧ c ≤ costList Lg l := by
  intro l
  induction l with
  | nil =>
    intro _ H _ _ hH _
    refine ⟨0, 0, Good.triv H (fun x => ?_), le_rfl, le_rfl⟩
    simpa using hH x
  | cons p l' ih =>
    intro hl H _ _ hH hcard
    have hp : p.Prime := hl p List.mem_cons_self
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : 2 ≤ p := hp.two_le
    obtain ⟨d', π, hπ, hker⟩ := exists_elem_quot H p
    have hQcard : Nat.card (Fin d' → ZMod p) = p ^ d' := by
      rw [Nat.card_eq_fintype_card]; simp [ZMod.card]
    have hd' : d' ≤ Lg := by
      have h1 : p ^ d' ≤ Nat.card H := hQcard ▸ Nat.card_le_card_of_surjective π hπ
      have h2 : 2 ^ d' ≤ p ^ d' := Nat.pow_le_pow_left hp2 _
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (h2.trans (h1.trans hcard))
    obtain ⟨T, hit, hsz⟩ := layer_T p d' (fun x => x) (fun x y h => h) {0}
      (by intro x y c; simp only [Finset.mem_singleton]; abel) (kel p Lg) (by
        rw [hQcard]; exact elem_hκ p d' Lg hp2 hd')
    have hKcard : Nat.card π.ker ≤ 2 ^ Lg :=
      (Nat.card_le_card_of_injective (Subtype.val) Subtype.val_injective).trans hcard
    obtain ⟨c'', d'', hG, hd'', hc''⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) π.ker
      (by
        intro y
        obtain ⟨x, hx⟩ := hker y.1 (AddMonoidHom.mem_ker.1 y.2)
        apply Subtype.ext
        simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]
        rw [← hx, smul_smul, mul_comm]
        have := hH x
        rwa [List.prod_cons] at this) hKcard
    refine ⟨c'' + kel p Lg, d'' + 1, ?_, by simp; omega, ?_⟩
    · exact Good.step H (Fin d' → ZMod p) π hπ T (kel p Lg) c'' d'' hit
        hsz hG
    · simp only [costList]; omega

end RandomCayleyIndependence.ForbiddenSums
