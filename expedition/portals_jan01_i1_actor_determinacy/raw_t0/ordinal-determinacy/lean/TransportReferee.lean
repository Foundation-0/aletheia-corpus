import SieveInventory
import TransportPlay

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Companion

theorem flip_rule {K R T : Z} (m : ModelsZF W) (hx : X ∈ W) (hb : B ∈ W)
    (hy : Y ∈ W) (ht : T ∈ W) (hk : K ∈ W) (hr : R ∈ W) :
    ∃ H ∈ W, ∀ (l : List (Letter X)) b, b ∈ B → ∀ y ∈ Y, ∀ t ∈ T,
      (pair (pair (posZ l) b) (pair y t) ∈ H ↔
        (posZ l ∈ K → pair (pair (posZ l) b) (pair t y) ∈ R)) := by
  let P := prod (prod (Positions W X) B) (prod Y T)
  have hp : P ∈ W := m.product (m.product (positions_in m hx) hb) (m.product hy ht)
  let E := fun a c : Z => ∃ p ∈ W, ∃ b ∈ W, ∃ y ∈ W, ∃ t ∈ W, ∃ u ∈ W,
      a = pair p b ∧ c = pair y t ∧ u = pair t y ∧ (p ∈ K → pair a u ∈ R)
  have e : filterPairs P E ∈ W := by
    let k := fun j : Fin 2 => some (some (some j))
    have d : Expressible (fun M (v : Option (Option (Option (Fin 2))) → Z) =>
      ∃ p ∈ M, ∃ b ∈ M, ∃ y ∈ M, ∃ t ∈ M, ∃ u ∈ M,
        v (some none) = pair p b ∧ v none = pair y t ∧ u = pair t y ∧
        (p ∈ v (k 0) → pair (v (some none)) u ∈ v (k 1))) := by firstOrder
    obtain ⟨φ,hφ⟩ := d
    have hv : InModel W ![K,R] := by intro i; fin_cases i; exact hk; exact hr
    apply m.filter hp E _ hv φ
    intro a ha c hc z hz
    exact hφ _ m.trans _ _ (((hv.cons (m.trans _ hp hz)).cons ha).cons hc)
  refine ⟨_,e,?_⟩
  intro l b h y h' t h''
  rw [pair_filterPairs,and_iff_right (pair_mem_prod.mpr
    ⟨pair_mem_prod.mpr ⟨position m hx l,h⟩,pair_mem_prod.mpr ⟨h',h''⟩⟩)]
  constructor
  · rintro ⟨p,_,c,_,a,_,u,_,v,_,e₁,e₂,rfl,g⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e₁
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e₂
    exact g
  · exact fun g => ⟨_,posZ_internal m hx l,_,m.trans _ hb h,_,m.trans _ hy h',
      _,m.trans _ ht h'',_,m.ordered (m.trans _ ht h'') (m.trans _ hy h'),rfl,rfl,rfl,g⟩

theorem transition_iff {R p b a c : Z} :
    Sieve.transition R p b a c ↔ pair (pair p b) (pair a c) ∈ R := by
  simp [Sieve.transition,pair_iff,at_iff]

theorem action (t : Seat) (m : ModelsZF W) (hx : X ∈ W)
    (z : Play (Letter X)) (r : Play (Letter B)) (R : Z) :
    (∀ i j b c a, Sieve.suc i j → Sieve.atGraph (playZ r) i b →
      Sieve.atGraph (playZ r) j c → Sieve.atGraph (playZ z) i a →
      ((Sieve.movesAt (side t) i → ∀ h, Sieve.restricts (Sieve.inside W) (playZ z) i h →
        Sieve.transition R h b a c) ∧ (¬Sieve.movesAt (side t) i → b = c))) ↔
    ∀ n, (turn n = t → pair (pair (posZ (prefixAt z n)) (r n).val)
       (pair (z n).val (r (n+1)).val) ∈ R) ∧ (turn n ≠ t → r (n+1) = r n) := by
  simp only [at_iff,transition_iff,succ_iff]
  constructor
  · intro h n
    have q := h _ _ (r n).val (r (n+1)).val (z n).val (natZ_step n)
      ((seqZ_apply _ _ _).mpr rfl) ((seqZ_apply _ _ _).mpr rfl) ((seqZ_apply _ _ _).mpr rfl)
    rw [turn_iff] at q
    exact ⟨fun e => q.1 e _ ((restrict_play m hx z n).mpr rfl),fun e => Subtype.ext (q.2 e).symm⟩
  · rintro h i j b c a rfl p q u
    obtain ⟨n,rfl⟩ := omegaZ_cases (pair_mem_prod.mp ((play_isFunc r).1 p)).1
    rw [←natZ_step] at q
    rw [←(seqZ_apply (fun i => (r i).val) n b).mp p,
      ←(seqZ_apply (fun i => (r i).val) (n+1) c).mp q,
      ←(seqZ_apply (fun i => (z i).val) n a).mp u,turn_iff]
    exact ⟨fun e p hp => (restrict_play m hx z n).mp hp ▸ (h n).1 e,
      fun e => congrArg Subtype.val ((h n).2 e).symm⟩

theorem start_iff (r : Play (Letter B)) (b : Letter B) :
    (∃ i, Sieve.empty i ∧ Sieve.atGraph (playZ r) i b.val) ↔ r 0 = b := by
  simp only [empty_iff,at_iff,exists_eq_left]
  have e : (∅ : Z) = natZ 0 := by simp [natZ]
  rw [e,playZ,seqZ_apply,Subtype.val_inj]

theorem referee_iff (m : ModelsZF W) (hx : X ∈ W) (ne : X.Nonempty) (t : Seat) :
    Sieve.referee (Sieve.inside W) X A (side t) ↔ Weak.Can W X A t := by
  constructor
  · rintro ⟨B,b,R,hb,h,hR,total,win⟩
    obtain ⟨H,hH,swap⟩ := flip_rule m hx hb hb hx (onTurn_mem m hx t) hR
    have tot (l : List (Letter X)) (r : Letter B) :
        (Weak.request B X H (posZ l) r.val).Nonempty := by
      by_cases u : posZ l ∈ onTurn W X t
      · obtain ⟨a,c,ha,hc,k⟩ := total _ _ ((onTurn_iff m hx t).mp u) r.property
        exact ⟨_,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hc,ha⟩,
          (swap l _ r.property _ hc _ ha).mpr (fun _ => transition_iff.mp k)⟩⟩
      · obtain ⟨a,ha⟩ := ne
        exact ⟨_,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨h,ha⟩,
          (swap l _ r.property _ h _ ha).mpr (fun e => (u e).elim)⟩⟩
    let w : Weak.Program W X := ⟨B,⟨b,h⟩,H,hb,hH,tot⟩
    refine ⟨w,?_⟩
    intro z hz r hr tr
    apply (outcome_iff t).mp
    refine win _ _ ((play_iff m).mpr ⟨hz,z,rfl⟩) ((play_iff m).mpr ⟨hr,r,rfl⟩)
      ((start_iff r w.start).mpr tr.1) ((action t m hx z r R).mpr ?_)
    intro n
    refine ⟨fun e => ?_,(tr.2 n).2⟩
    have hh := (tr.2 n).1 e
    unfold Weak.Program.ask Weak.request at hh
    rw [mem_sep] at hh
    apply (swap _ _ (r n).property _ (r (n+1)).property _ (z n).property).mp
      hh.2
    exact (pos_turn_iff m hx _ _).mpr (by simpa [prefixAt] using e)
  · rintro ⟨w,hw⟩
    obtain ⟨H,hH,swap⟩ := flip_rule m hx w.states hx w.states (positions_in m hx) w.instructions
    refine ⟨w.state,w.start.val,H,w.states,w.start.property,hH,?_,?_⟩
    · intro p r hp hr
      obtain ⟨l,rfl,_⟩ := (hist_iff m hx t).mp hp
      obtain ⟨q,hq⟩ := w.total l ⟨r,hr⟩
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp (mem_sep.mp hq).1
      exact ⟨b,a,hb,ha,transition_iff.mpr ((swap l _ hr _ hb _ ha).mpr
        (fun _ => (mem_sep.mp hq).2))⟩
    · intro x y px py hs tr
      obtain ⟨hx',z,rfl⟩ := (play_iff m).mp px
      obtain ⟨hy',r,rfl⟩ := (play_iff m).mp py
      have u := (action t m hx z r H).mp tr
      refine (outcome_iff t).mpr (hw z hx' r hy' ⟨(start_iff _ _).mp hs,fun n =>
        ⟨fun e => ?_,(u n).2⟩⟩)
      unfold Weak.Program.ask Weak.request
      rw [mem_sep]
      exact ⟨pair_mem_prod.mpr ⟨(r (n+1)).property,(z n).property⟩,
        (swap _ _ (r n).property _ (z n).property _ (r (n+1)).property).mp
          ((u n).1 e) (position m hx _)⟩

theorem ta_iff (m : ModelsZF W) :
    Sieve.TA (Sieve.inside W) ↔ Weak.Universal W := by
  constructor
  · intro h X hx ne A p
    obtain ⟨s,hs⟩ := h X A ((game_iff m).mpr ⟨hx,ne,p⟩)
    obtain ⟨t,rfl⟩ := side_cases s
    have k := (referee_iff m hx ne t).mp hs
    cases t
    · exact Or.inl k
    · exact Or.inr k
  · intro h X A p
    obtain ⟨hx,ne,k⟩ := (game_iff m).mp p
    rcases h X hx ne A k with u|u
    · exact ⟨_,(referee_iff m hx ne .first).mpr u⟩
    · exact ⟨_,(referee_iff m hx ne .second).mpr u⟩

end
end SieveTransport
