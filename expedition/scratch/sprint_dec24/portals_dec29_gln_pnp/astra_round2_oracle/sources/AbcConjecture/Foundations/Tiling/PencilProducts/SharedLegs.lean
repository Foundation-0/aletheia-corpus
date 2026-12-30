module

public import AbcConjecture.Foundations.Tiling.PencilProducts.LinkProducts

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.PencilProducts
open End
variable {A B ι : Type} [Fintype ι] {c : ι → End A} {e : End (ι × A)}

theorem shared_loc_blk (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, chi (x = n ω.1 y) * (c ω.1).T ω.2 y) (hw : ∀ i y, e.tot (n i y) ≤ (c i).tot y)
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2) (r : ∀ q, (c q.1).X q.2 → e.X (g q))
    (hr : ∀ i y l, n i y (g ⟨i, l⟩) = r ⟨i, l⟩ (y l)) (bl : ∀ l, ι → e.X l)
    (hbl : ∀ l, e.d l = 0 ∨ ∀ i j, bl l i = bl l j) (hn : ∀ i y l, (∀ l', g ⟨i, l'⟩ ≠ l) → n i y l = bl l i) :
    e.Loc (blk c) := by
  refine Loc.of_blk n hT hw (J := (Σ i, (c i).L) ⊕ e.L) (Sum.elim (fun q => e.d (g q)) e.d)
    (Sum.elim (fun q x x' => ∀ v, x' (some q) = some v → x (g q) = r q v)
      fun l x x' => (∀ q, g q = l → x' (some q) = none) → x l = bl l (x' none)) ?_
    fun i y x => ⟨fun h => funext fun l => ?_, ?_⟩
  · rintro (q | l) x₁ x₂ x₁' x₂' h h'
    · exact congrArg₂ (fun (a : e.X (g q)) (o : Option _) => ∀ v, o = some v → a = r q v) (h (g q) rfl)
        (h' (some q) (hd q).symm)
    · refine congrArg₂ (· → ·) (forall_congr fun q => propext (imp_congr_right fun hq => ?_))
        (congrArg₂ (· = ·) (h l rfl) ?_)
      · rw [h' (some q) ((hd q).symm.trans (congrArg e.d hq))]
      · exact (hbl l).elim (fun h0 => congrArg (bl l) (h' none h0.symm)) fun hb => hb _ _
  · by_cases hl : ∃ l', g ⟨i, l'⟩ = l
    · obtain ⟨l', rfl⟩ := hl
      exact (h (.inl ⟨i, l'⟩) _ (emb_self y l')).trans (hr i y l').symm
    · refine (h (.inr l) fun ⟨j, l'⟩ hq => emb_ne y ?_ l').trans (hn i y l (not_exists.1 hl)).symm
      rintro rfl
      exact hl ⟨l', hq⟩
  · rintro rfl (⟨j, l⟩ | l)
    · intro v hv
      by_cases hj : j = i
      · subst hj
        obtain rfl : y l = v := Option.some.inj ((emb_self y l).symm.trans hv)
        exact hr j y l
      · cases (emb_ne y hj l).symm.trans hv
    · intro h
      exact hn i y l fun l' hl => by cases (emb_self y l').symm.trans (h ⟨i, l'⟩ hl)

theorem blk_loc_of_basis (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, chi (x = n ω.1 y) * (c ω.1).T ω.2 y) (hw : ∀ i y, (c i).tot y ≤ e.tot (n i y))
    (φ : (∀ l, e.X l) → ∀ o, (blk c).X o)
    (hφ : ∀ o x x', (∀ l, e.d l = (blk c).d o → x l = x' l) → φ x o = φ x' o)
    (hn : ∀ i y, φ (n i y) = emb c i y) : (blk c).Loc e := by
  refine Loc.of_basis (fun ω => n ω.1) (fun ω => (c ω.1).T ω.2) hT
    (indicator_mem_localKernelSubmonoid (blk c).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_) fun _ _ => funext_iff)
    (fun ω x => by simp only [hn, blk_T]) fun ω x y _ h => ?_
  · simp only [hφ o x x' h', h o rfl]
  · obtain rfl := (chi_ne_zero.1 h).trans (hn _ _)
    exact (tot_emb y).trans_le (hw _ y)

theorem blk_loc_label_of_shared_legs (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, chi (x = n ω.1 y) * (c ω.1).T ω.2 y) (hw : ∀ i y, (c i).tot y ≤ e.tot (n i y))
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2) (ρ : ∀ q, e.X (g q) → Option ((c q.1).X q.2))
    (hρ : ∀ i y l, ρ ⟨i, l⟩ (n i y (g ⟨i, l⟩)) = some (y l)) {l₀ : e.L} (h₀ : e.d l₀ = 0) :
    (blk c).Loc (e.lab id Prod.fst e.d) := by
  classical
  refine blk_loc_of_basis (e := e.lab id Prod.fst e.d) (fun i y => Sum.rec (n i y) fun _ => i) (fun ω x => ?_)
    (fun i y => (hw i y).trans (tot_label_eq e id Prod.fst e.d (Sum.rec (n i y) fun _ => i)).ge)
    (fun x => Option.rec (x (.inr l₀)) fun q => if x (.inr (g q)) = q.1 then ρ q (x (.inl (g q))) else none)
    ?_ fun i y => (eq_emb_iff _).2 ⟨rfl, fun j l hj => ite_eq_right hj.symm,
      fun l => (ite_eq_left rfl).trans (hρ i y l)⟩
  · refine (congrArg _ (hT ..)).trans ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((chi_and _ _).symm.trans (congrArg chi (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · rintro (_ | q) x x' h
    · exact h (.inr l₀) h₀
    · exact congrArg₂ (fun (i : ι) (v : e.X (g q)) => if i = q.1 then ρ q v else none) (h (.inr (g q)) (hd q))
        (h (.inl (g q)) (hd q))

theorem label_zero_loc_self (idx : (∀ l, e.X l) → ι) (hi : ∀ x x', (∀ l, e.d l = 0 → x l = x' l) → idx x = idx x')
    (h : ∀ ω x, e.T ω x ≠ 0 → idx x = ω.1) : (e.lab id Prod.fst fun _ : Unit => 0).Loc e := by
  refine Loc.of_pull (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => chi (x (.inr ()) = idx fun l => x (.inl l)))
    (LocAt.mem (z := 0) fun _ _ _ _ h _ => by rw [h (.inr ()) rfl, hi _ _ fun l hl => h (.inl l) hl])
    (fun ω x => ?_) fun _ x _ => (tot_label_eq e id Prod.fst (fun _ : Unit => 0) x).le
  by_cases h0 : e.T ω (fun l => x (.inl l)) = 0
  · exact (mul_eq_zero_of_right _ h0).trans (mul_eq_zero_of_right _ h0).symm
  · rw [h _ _ h0]
    exact congrArg (chi · * _) (propext Unique.forall_iff)

section mul
variable {ι' : Type} [Fintype ι'] (a : ι → End A) (a' : ι' → End B)

def blkMul : End ((ι × ι') × A × B) :=
  ((blk a).mul (blk a')).comap fun ω => ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))

private def mulPattern (p : ι × ι') (y : ∀ l, ((a p.1).mul (a' p.2)).X l) : ∀ l, (blkMul a a').X l :=
  Sum.rec (emb a p.1 fun l => y (.inl l)) (emb a' p.2 fun l => y (.inr l))

private def mulLeg : (Σ p : ι × ι', ((a p.1).mul (a' p.2)).L) → (blkMul a a').L
  | ⟨p, .inl l⟩ => .inl (some ⟨p.1, l⟩)
  | ⟨p, .inr l⟩ => .inr (some ⟨p.2, l⟩)

private theorem blkMul_T (ω x) : (blkMul a a').T ω x =
    ∑ y, chi (x = mulPattern a a' ω.1 y) * ((a ω.1.1).mul (a' ω.1.2)).T ω.2 y := by
  refine (congrArg₂ (· * ·) (blk_T ..) (blk_T ..)).trans
    ((sum_sum_pi (X := ((a ω.1.1).mul (a' ω.1.2)).X) _ _).symm.trans (sum_congr rfl fun y _ => ?_))
  refine (mul_mul_mul_comm ..).trans (congrArg (· * _) ((chi_and ..).symm.trans (congrArg chi (propext ?_))))
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro (l | l)
    exacts [congrFun h.1 l, congrFun h.2 l]
  · rintro rfl
    exact ⟨rfl, rfl⟩

private theorem tot_mulPattern (p y) : (blkMul a a').tot (mulPattern a a' p y) = ((a p.1).mul (a' p.2)).tot y :=
  (tot_mul (blk a) (blk a') _).trans ((congrArg₂ (· + ·) (tot_emb _) (tot_emb _)).trans (tot_mul ..).symm)

private theorem mulLeg_d (q) : (blkMul a a').d (mulLeg a a' q) = ((a q.1.1).mul (a' q.1.2)).d q.2 := by
  rcases q with ⟨p, l | l⟩ <;> rfl

theorem blkMul_loc : (blkMul a a').Loc (blk fun p : ι × ι' => (a p.1).mul (a' p.2)) := by
  refine shared_loc_blk (mulPattern a a') (blkMul_T a a') (fun p y => (tot_mulPattern a a' p y).le) (mulLeg a a')
    (mulLeg_d a a') (fun | ⟨_, .inl _⟩ => some | ⟨_, .inr _⟩ => some) ?_
    (fun | .inl none => Prod.fst | .inr none => Prod.snd | .inl (some _) => fun _ => none
         | .inr (some _) => fun _ => none) ?_ ?_
  · rintro p y (l | l)
    exacts [emb_self _ l, emb_self _ l]
  · rintro ((_ | q) | (_ | q))
    exacts [Or.inl rfl, Or.inr fun _ _ => rfl, Or.inl rfl, Or.inr fun _ _ => rfl]
  · rintro ⟨i, i'⟩ y ((_ | ⟨j, l⟩) | (_ | ⟨j, l⟩)) h
    · rfl
    · exact emb_ne _ (by rintro rfl; exact h (.inl l) rfl) l
    · rfl
    · exact emb_ne _ (by rintro rfl; exact h (.inr l) rfl) l

theorem blk_loc_blkMul : (blk fun p : ι × ι' => (a p.1).mul (a' p.2)).Loc
    ((blkMul a a').lab id Prod.fst (blkMul a a').d) := by
  refine blk_loc_label_of_shared_legs (mulPattern a a') (blkMul_T a a') (fun p y => (tot_mulPattern a a' p y).ge) (mulLeg a a')
    (mulLeg_d a a') (fun | ⟨_, .inl _⟩ => id | ⟨_, .inr _⟩ => id) ?_ (l₀ := .inl none) rfl
  rintro p y (l | l)
  exacts [emb_self _ l, emb_self _ l]

theorem blkMul_label_zero_loc : ((blkMul a a').lab id Prod.fst fun _ : Unit => 0).Loc (blkMul a a') :=
  label_zero_loc_self (fun x => (x (.inl none), x (.inr none)))
    (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) fun _ _ h => Prod.ext
      (not_not.1 fun hx => left_ne_zero_of_mul h (blk_T_of_ne hx))
      (not_not.1 fun hx => right_ne_zero_of_mul h (blk_T_of_ne hx))
end mul

section pi
variable {P : Type} [Fintype P] [DecidableEq P] (a : ι → End A)

def blkPi (P : Type) [Fintype P] : End ((P → ι) × (P → A)) :=
  (End.pi fun _ : P => blk a).comap fun ω p => (ω.1 p, ω.2 p)

omit [DecidableEq P] in
private def piPattern (f : P → ι) (y : ∀ l, (End.pi fun p => a (f p)).X l) : ∀ l, (blkPi a P).X l :=
  fun l => emb a (f l.1) (fun l' => y ⟨l.1, l'⟩) l.2

omit [DecidableEq P] in
private theorem blkPi_T (ω : (P → ι) × (P → A)) (x) : (blkPi a P).T ω x =
    ∑ y, chi (x = piPattern a ω.1 y) * (End.pi fun p => a (ω.1 p)).T ω.2 y := by
  classical
  refine (prod_congr rfl fun p _ => blk_T a (ω.1 p, ω.2 p) fun l => x ⟨p, l⟩).trans ((Fintype.prod_sum _).trans ?_)
  refine Eq.symm (Fintype.sum_equiv (M := ℚ) (Equiv.piCurry fun p => (a (ω.1 p)).X) _ _ fun y => ?_)
  refine Eq.symm (prod_mul_distrib.trans (congrArg (· * _) ((chi_forall _).symm.trans (congrArg chi ?_))))
  exact propext ⟨fun h => funext fun l => congrFun (h l.1) l.2, fun h p => h ▸ rfl⟩

omit [DecidableEq P] in
private theorem tot_piPattern (f : P → ι) (y) : (blkPi a P).tot (piPattern a f y) = (End.pi fun p => a (f p)).tot y :=
  (tot_pi (fun _ : P => blk a) (piPattern a f y)).trans
    ((sum_congr rfl fun p _ => tot_emb fun l' => y ⟨p, l'⟩).trans (tot_pi (fun p => a (f p)) y).symm)

theorem blkPi_loc : (blkPi a P).Loc (blk fun f : P → ι => End.pi fun p => a (f p)) := by
  refine shared_loc_blk (piPattern a) (blkPi_T a) (fun f y => (tot_piPattern a f y).le)
    (fun q => ⟨q.2.1, some ⟨q.1 q.2.1, q.2.2⟩⟩) (fun _ => rfl) (fun _ => some) (fun f y l => emb_self _ l.2)
    (fun | ⟨p, none⟩ => fun f => f p | ⟨_, some _⟩ => fun _ => none) ?_ ?_
  · rintro ⟨p, _ | q⟩
    exacts [Or.inl rfl, Or.inr fun _ _ => rfl]
  · rintro f y ⟨p, _ | ⟨j, l⟩⟩ h
    · rfl
    · exact emb_ne _ (fun hj => by obtain rfl : j = f p := hj; exact h ⟨p, l⟩ rfl) l
end pi

end AbcFoundations.Tiling.PencilProducts
