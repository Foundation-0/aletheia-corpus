import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.LeafOffIndexStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

namespace LeafOrdersOfStandardOff

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def selectMatrix {A : Type} [DecidableEq A] (a b : A) : Matrix Bool A ℤ :=
  Matrix.of fun β k => if k = (bif β then b else a) then 1 else 0

omit [Fact p.Prime] [NeZero p] in
theorem select_vars {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} (Z : A → NameSampleSpace → ZMod (p ^ n)) (a b : A) :
    (fun β ω => ∑ k, ((selectMatrix a b β k : ℤ) : ZMod (p ^ n)) * Z k ω) = pairVars (Z a) (Z b) 0 := by
  funext β ω
  cases β <;> simp [selectMatrix, pairVars]

omit [NeZero p] in
theorem pairRow_mul_select {A : Type} [Fintype A] [DecidableEq A] {a b : A} (hab : a ≠ b) (y : Witt p)
    (w : Matrix Unit A (Witt p)) (ha : w () a = 1) (hb : w () b = y) (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) :
    pairRow y * (selectMatrix a b).map (Int.cast : ℤ → Witt p) = w := by
  ext u k
  obtain rfl : u = () := rfl
  by_cases hka : k = a
  · subst hka
    simp [Matrix.mul_apply, pairRow, selectMatrix, hab, ha]
  · by_cases hkb : k = b
    · subst hkb
      simp [Matrix.mul_apply, pairRow, selectMatrix, hka, hb]
    · simp [Matrix.mul_apply, pairRow, selectMatrix, hka, hkb, h0 k hka hkb]

omit [NeZero p] in
theorem isFrame_pairRow (y : Witt p) : IsFrame (pairRow y) := by
  refine linearIndependent_unique_iff.2 fun h0 => ?_
  simpa [pairRow] using congrFun h0 false

omit [Fact p.Prime] in
theorem unif_select {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {Z : A → NameSampleSpace → ZMod (p ^ n)}
    (hZ : Unif fun ω α => Z α ω) {a b : A} (hab : a ≠ b) : Unif fun ω β => pairVars (Z a) (Z b) 0 β ω := by
  have h := hZ.comp (JetTheory.balanced_hom (AddMonoidHom.pi fun β : Bool =>
    Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (bif β then b else a)) fun c =>
      ⟨fun k => if k = b then c true else if k = a then c false else 0, by
        funext β
        cases β <;> simp [hab]⟩)
  convert h using 1
  funext ω β
  cases β <;> simp [pairVars]

def digitLift (o m : ℕ) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) : ZMod (p ^ (m + 1)) :=
  ((x.val + p ^ (o + 1) * v.val : ℕ) : ZMod (p ^ (m + 1)))

omit [Fact p.Prime] in
theorem digitLift_lt {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    x.val + p ^ (o + 1) * v.val < p ^ (m + 1) := by
  have hx := ZMod.val_lt x
  have hv : v.val + 1 ≤ p ^ (m - o) := ZMod.val_lt v
  calc x.val + p ^ (o + 1) * v.val < p ^ (o + 1) * (v.val + 1) := by rw [mul_add, mul_one]; omega
    _ ≤ p ^ (o + 1) * p ^ (m - o) := Nat.mul_le_mul_left _ hv
    _ = p ^ (m + 1) := by rw [← pow_add]; congr 1; omega

omit [Fact p.Prime] in
theorem val_digitLift {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    (digitLift o m x v).val = x.val + p ^ (o + 1) * v.val := by
  rw [digitLift, ZMod.val_natCast, Nat.mod_eq_of_lt (digitLift_lt h x v)]

theorem digitLift_bijective {o m : ℕ} (h : o ≤ m) :
    Function.Bijective fun xv : ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o)) => digitLift o m xv.1 xv.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b e => ?_, ?_⟩
  · have e' := congrArg ZMod.val e
    simp only [val_digitLift h] at e'
    have pos : 0 < p ^ (o + 1) := pow_pos (Fact.out : p.Prime).pos _
    have h1 : a.1.val = b.1.val := by
      have := congrArg (· % p ^ (o + 1)) e'
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
    have h2 : a.2.val = b.2.val := by
      rw [h1] at e'
      exact Nat.eq_of_mul_eq_mul_left pos (by omega)
    exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)
  · rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← pow_add]
    congr 1
    omega

omit [NeZero p] in
theorem red_digitLift {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    JetTheory.red p (o + 1) (digitLift o m x v) = x := by
  rw [JetTheory.red, val_digitLift h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val]

def stdVar (p o m : ℕ) : NameSampleSpace → ZMod (p ^ (m + 1)) := fun ω =>
  digitLift o m (JetTheory.coord (p ^ (o + 1)) 0 ω)
    (ZMod.castHom (pow_dvd_pow p (by omega : m - o ≤ m + 1)) (ZMod (p ^ (m - o))) (JetTheory.coord (p ^ (m + 1)) 2 ω))

omit [Fact p.Prime] [NeZero p] in
theorem stdVar_dependsOn (o m : ℕ) :
    DependsOn (stdVar p o m) (({JetTheory.nm (p ^ (o + 1)) 0, JetTheory.nm (p ^ (m + 1)) 2} : Finset Name) : Set Name) :=
  fun x y e => by
    simp only [stdVar, JetTheory.coord]
    rw [e _ (by simp), e _ (by simp)]

theorem coord_dependsOn (q l : ℕ) :
    DependsOn (JetTheory.coord q l) (({JetTheory.nm q l} : Finset Name) : Set Name) :=
  fun x y e => by
    simp only [JetTheory.coord]
    rw [e _ (by simp)]

theorem disjoint_singleton_names_of_ne {q q' l l' : ℕ} (h : l ≠ l') :
    Disjoint ({JetTheory.nm q l} : Finset Name) {JetTheory.nm q' l'} :=
  Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)

theorem unif_stdVar {o m : ℕ} (h : o ≤ m) :
    Unif fun ω b => pairVars (stdVar p o m) (JetTheory.coord (p ^ (m + 1)) 1) 0 b ω := by
  have two : ∀ k, 2 ≤ p ^ (k + 1) := fun k =>
    (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero k) p)
  have uc : ∀ k l : ℕ, Unif (JetTheory.coord (p ^ (k + 1)) l) := fun k l =>
    (JetTheory.unif_pi_iff.1 (JetTheory.unif_coord (two k) (σ := Unit) ⟨fun _ => l, fun _ _ _ => rfl⟩)).1 ()
  have h02 : Unif (JetTheory.pair (JetTheory.coord (p ^ (o + 1)) 0) (JetTheory.coord (p ^ (m + 1)) 2)) :=
    JetTheory.unif_pair_iff.2 ⟨uc o 0, uc m 2,
      JetTheory.indep_of_disjoint (coord_dependsOn _ _) (coord_dependsOn _ _) (disjoint_singleton_names_of_ne (by decide))⟩
  have hall : Unif (JetTheory.pair (JetTheory.pair (JetTheory.coord (p ^ (o + 1)) 0) (JetTheory.coord (p ^ (m + 1)) 2))
      (JetTheory.coord (p ^ (m + 1)) 1)) :=
    JetTheory.unif_pair_iff.2 ⟨h02, uc m 1, JetTheory.indep_of_disjoint
      (JetTheory.FiniteVariables.dependsOn_pair (coord_dependsOn _ _) (coord_dependsOn _ _)) (coord_dependsOn _ _)
      (Finset.disjoint_union_left.2 ⟨disjoint_singleton_names_of_ne (by decide), disjoint_singleton_names_of_ne (by decide)⟩)⟩
  have hd : p ^ (m - o) ∣ p ^ (m + 1) := pow_dvd_pow p (by omega)
  let φ : (ZMod (p ^ (o + 1)) × ZMod (p ^ (m + 1))) × ZMod (p ^ (m + 1)) →+
      (ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o))) × ZMod (p ^ (m + 1)) :=
    ((AddMonoidHom.id _).prodMap (ZMod.castHom hd (ZMod (p ^ (m - o)))).toAddMonoidHom).prodMap (AddMonoidHom.id _)
  have hφ : Function.Surjective φ := by
    rintro ⟨⟨x, v⟩, w⟩
    obtain ⟨u, rfl⟩ := ZMod.castHom_surjective hd v
    exact ⟨((x, u), w), rfl⟩
  let e : (ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o))) × ZMod (p ^ (m + 1)) ≃ (Bool → ZMod (p ^ (m + 1))) :=
    ((Equiv.ofBijective _ (digitLift_bijective h)).prodCongr (Equiv.refl _)).trans (Equiv.boolArrowEquivProd _).symm
  have hu := (hall.comp (JetTheory.balanced_hom φ hφ)).comp (JetTheory.balanced_equiv e)
  convert hu using 1
  funext ω b
  cases b <;> simp [pairVars, stdVar, φ, e]

end LeafOrdersOfStandardOff

open LeafOrdersOfStandardOff in
theorem leafOrdersOfStandardOff : LeafOrdersOfStandardOff := by
  intro hS p _ _ W _ D S U lam m hU hI ok o ho ξ ξ' hξ hξ' A _ _ Z w hZ _ hleaf
  obtain ⟨a, b, c, t, hab, ha, hb, h0⟩ := hleaf
  set y := (p : Witt p) ^ c * WittVector.teichmuller p t
  have hm : o + 1 ≤ m + 1 := ho
  have hom : o ≤ m := Nat.lt_succ_iff.mp ho
  have hsel := pairRow_mul_select hab y w ha hb h0
  have hV : Unif fun ω β => pairVars (Z a) (Z b) 0 β ω := unif_select hZ hab
  have hZr : Unif fun ω α => JetTheory.red p (o + 1) (Z α ω) := unif_red_pi hZ (k := fun _ => o + 1) fun _ => hm
  have hVr : Unif fun ω β => JetTheory.red p (o + 1) (pairVars (Z a) (Z b) 0 β ω) :=
    unif_red_pi hV (k := fun _ => o + 1) fun _ => hm
  have e1 : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) = ξ (pairVars (Z a) (Z b) 0) (pairRow y) (Pi.single ((), ⟨o, ho⟩) 1) := by
    have e := hξ.2.pull Z (selectMatrix a b) (pairRow y) (Pi.single ((), ⟨o, ho⟩) 1) hZ
      (by convert hV using 1; funext ω β; exact congrFun (congrFun (select_vars Z a b) β) ω) (isFrame_pairRow y)
    rw [select_vars, hsel] at e
    exact e.symm
  have e2 : ξ' (fun α ω => JetTheory.red p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      ξ' (fun β ω => JetTheory.red p (o + 1) (pairVars (Z a) (Z b) 0 β ω)) (pairRow y)
        (Pi.single ((), Fin.last o) 1) := by
    have hr : pairVars (fun ω => JetTheory.red p (o + 1) (Z a ω)) (fun ω => JetTheory.red p (o + 1) (Z b ω)) 0 =
        fun β ω => JetTheory.red p (o + 1) (pairVars (Z a) (Z b) 0 β ω) := by
      funext β ω
      cases β <;> simp [pairVars]
    have e := hξ'.2.pull (fun α ω => JetTheory.red p (o + 1) (Z α ω)) (selectMatrix a b) (pairRow y)
      (Pi.single ((), Fin.last o) 1) hZr
      (by
        convert hVr using 1
        funext ω β
        exact (congrFun (congrFun (select_vars (fun α ω => JetTheory.red p (o + 1) (Z α ω)) a b) β) ω).trans
          (congrFun (congrFun hr β) ω))
      (isFrame_pairRow y)
    rw [select_vars, hsel, hr] at e
    exact e.symm
  rw [e1, e2]
  let ι : ℕ ↪ ℕ := Function.Embedding.refl ℕ
  have f0 : fm ι (eA 0 : AA p o) = JetTheory.coord (p ^ (o + 1)) 0 := JetTheory.form_single ι 0
  have f1 : fm ι (eA 1 : AA p m) = JetTheory.coord (p ^ (m + 1)) 1 := JetTheory.form_single ι 1
  have H2 : Unif fun ω β => pairVars (stdVar p o m) (fm ι (eA 1 : AA p m)) 0 β ω := by
    rw [f1]
    exact unif_stdVar hom
  obtain ⟨g, hg⟩ := JetTheory.conj' H2.1 hV.1 (JetTheory.FiniteVariables.sameLaw_of_unif H2 hV)
  have back : ∀ β ω, pairVars (stdVar p o m) (fm ι (eA 1 : AA p m)) 0 β (g.1.symm ω) = pairVars (Z a) (Z b) 0 β ω :=
    fun β ω => congrFun (congrFun hg ω) β
  have H1 : (fun ω => JetTheory.red p (o + 1) (stdVar p o m ω)) = fm ι (eA 0 : AA p o) := by
    funext ω
    rw [f0]
    exact red_digitLift hom _ _
  have Hoff : ∃ I : Finset Name, nam p m ι 1 ∉ I ∧ DependsOn (stdVar p o m) (I : Set Name) :=
    by
    refine ⟨_, fun hmem => ?_, stdVar_dependsOn o m⟩
    rcases Finset.mem_insert.1 hmem with e | e
    · have e' : (1 : ℕ) = 0 := congrArg Prod.snd e
      omega
    · have e' : (1 : ℕ) = 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
      omega
  have H2r : Unif fun ω β => JetTheory.red p (o + 1) (pairVars (stdVar p o m) (fm ι (eA 1 : AA p m)) 0 β ω) :=
    unif_red_pi H2 (k := fun _ => o + 1) fun _ => hm
  have q1 := hξ.2.frameRuleEquivariant (pairVars (stdVar p o m) (fm ι (eA 1 : AA p m)) 0) (pairRow y) (Pi.single ((), ⟨o, ho⟩) 1) g H2
    (isFrame_pairRow y)
  have q2 := hξ'.2.frameRuleEquivariant (fun β ω => JetTheory.red p (o + 1) (pairVars (stdVar p o m) (fm ι (eA 1 : AA p m)) 0 β ω))
    (pairRow y) (Pi.single ((), Fin.last o) 1) g H2r (isFrame_pairRow y)
  have v1 : (fun β => variableMap₂ g (pairVars (stdVar p o m) (fm ι (eA 1 : AA p m)) 0 β)) = pairVars (Z a) (Z b) 0 := by
    funext β ω
    exact back β ω
  have v2 : (fun β => variableMap₂ g fun ω => JetTheory.red p (o + 1) (pairVars (stdVar p o m) (fm ι (eA 1 : AA p m)) 0 β ω)) =
      fun β ω => JetTheory.red p (o + 1) (pairVars (Z a) (Z b) 0 β ω) := by
    funext β ω
    exact congrArg (JetTheory.red p (o + 1)) (back β ω)
  rw [v1] at q1
  rw [v2] at q2
  refine (q2.symm.trans ?_).trans q1
  exact congrArg (g • ·) (hS p W D S U lam m hU hI ok o ho ξ ξ' ι (stdVar p o m) c t hξ hξ' H1 Hoff H2)

end AbcNumberFields.DegreeFree.Continued
