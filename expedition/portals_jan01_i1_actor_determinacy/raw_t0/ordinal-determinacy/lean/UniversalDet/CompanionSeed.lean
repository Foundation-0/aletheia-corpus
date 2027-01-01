import UniversalDet.CompanionSupport

/-! Any fixed comparison strategy admits suitable supports on a club
of countable traces of X ∪ Y. The auxiliary move support is obtained from
the same tower as the trace on X ∪ Y. -/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor
variable {D W X Y H σ : Z}

theorem seed_marks (m : ModelsZF W) (j : Image W) (hx : X ∈ W) (hy : Y ∈ W) (hh : H ∈ W) :
    Marks (j.map omegaZ) (j.map X) (j.map Y) (j.map H) (imageSupport j.map (X ∪ Y))
      (imageSupport j.map (prod X H)) := by
  intro x _ b _ h
  obtain ⟨⟨u,hu,rfl⟩,⟨v,hv,rfl⟩⟩ := seed_pair m j hx hh h
  refine ⟨mem_range.mpr ⟨⟨u,mem_union.mpr (.inl hu)⟩,rfl⟩,?_⟩
  intro i hi y hy' a k
  rw [j.omega] at hi
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  have code : Expressible (fun _ (z : Fin 3 → Z) =>
      ∃ q ∈ z 0, pair (z 1) q ∈ z 2) := by firstOrder
  have hv' := m.trans _ hh hv
  have hm : InModel W ![Y,natZ n,v] :=
    by intro i; fin_cases i; exact hy; exact natZ_mem m _; exact hv'
  have target : ∃ q ∈ j.map Y, pair (j.map (natZ n)) q ∈ j.map v :=
    ⟨y,hy',by rw [j.nat];exact a⟩
  obtain ⟨q,hq,r⟩ := (code.transfer j.elem m.trans j.trans _ hm).mpr target
  have hq' : q ∈ Y := hq
  have e := j.elem.entry m.trans j.trans hv' (show pair (natZ n) q ∈ v from r)
  rw [j.nat] at e
  exact mem_range.mpr ⟨⟨q,mem_union.mpr (.inr hq')⟩,
    k _ ((j.elem.mem (m.trans _ hy hq') hy).mp hq') e⟩

theorem seed_builds (m : ModelsZF W) (j : Image W) (d : ModelsZF D) (sub : D ⊆ W)
    (hx : X ∈ W) (hy : Y ∈ D) :
    Builds (j.map omegaZ) (j.map ∅) (j.map X) (j.map Y) (j.map (packets D Y))
      (imageSupport j.map (X ∪ Y)) (imageSupport j.map (prod X (packets D Y))) := by
  have hh := sub (packets_in d hy)
  have hu := m.un hx (sub hy)
  intro x h a
  obtain ⟨u,ha,rfl⟩ := seed_to_old m j hx hu h a
  refine ⟨seed_pair_mem m j hx hh ha (pass d Y).property,?_⟩
  intro b _ e i hi y h' c
  obtain ⟨v,hv,rfl⟩ := (seed_pair m j hx hh e).2
  obtain ⟨q,hq,rfl⟩ := seed_to_old m j (sub hy) hu h' c
  rw [j.omega] at hi
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  have p := adjoin_packet d hy hv (natZ_in_omega n) hq
  have add := added_image m j (natZ_mem m n) (m.trans _ (sub hy) hq) (m.trans _ hh hv)
  rw [j.nat] at add
  exact ⟨_,(j.elem.mem (m.trans _ hh p) hh).mp p,add,seed_pair_mem m j hx hh ha p⟩

def supports (W X Y H σ : Z) :=
  (CountableIn W (X ∪ Y)).sep (Supported W omegaZ ∅ X Y H (prod X H) σ)

theorem supports_in (m : ModelsZF W) (hx : X ∈ W) (hy : Y ∈ W) (hh : H ∈ W) (hs : σ ∈ W) :
    supports W X Y H σ ∈ W := by
  let v := ![omegaZ,(∅ : Z),X,Y,H,prod X H,σ]
  have hv : InModel W v := by
    intro i; fin_cases i
    · exact m.omega_mem
    · exact m.empty
    · exact hx
    · exact hy
    · exact hh
    · exact m.product hx hh
    · exact hs
  exact (supported_code (α := Option (Fin 7)) (some 0) (some 1) (some 2) (some 3)
    (some 4) (some 5) (some 6) none).sep m (countable_in m (m.un hx hy)) v hv

theorem support_club (m : ModelsZF W) (d : ModelsZF D) (sub : D ⊆ W) (high : Towers W)
    (hx : X ∈ W) (nx : X.Nonempty) (hy : Y ∈ D) (ny : Y.Nonempty)
    {s : Strategy (Letter (prod X (packets D Y)))} (hs : strategyZ s ∈ W) :
    OnClub W (X ∪ Y) (supports W X Y (packets D Y) (strategyZ s)) := by
  let H := packets D Y
  let T := prod X H
  let U := X ∪ Y
  let E := supports W X Y H (strategyZ s)
  have hh := sub (packets_in d hy)
  have hu := m.un hx (sub hy)
  have ht := m.product hx hh
  have hd := supports_in m hx (sub hy) hh hs
  obtain ⟨δ,lt,⟨r⟩⟩ := high _ (m.rankOrdinal (m.un hu ht))
  have lu : U.rank < δ := (rank_mono (show U ⊆ U ∪ T from
    fun _ h => mem_union.mpr (.inl h))).trans_lt lt
  have lT : T.rank < δ := (rank_mono (show T ⊆ U ∪ T from
    fun _ h => mem_union.mpr (.inr h))).trans_lt lt
  apply r.criterion U hu lu E hd sep_subset
  intro k
  let j := r.images k
  let v := ![CountableIn W U,omegaZ,(∅ : Z),X,Y,H,T,strategyZ s,E]
  have hv : InModel W v := by
    intro i;fin_cases i
    · exact countable_in m hu
    · exact m.omega_mem
    · exact m.empty
    · exact hx
    · exact sub hy
    · exact hh
    · exact ht
    · exact hs
    · exact hd
  have code : Expressible (fun M (a : Fin 9 → Z) =>
      ∀ b ∈ a 0, Supported M (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) b → b ∈ a 8) := by
    apply Expressible.boundedAll
    apply Expressible.impl
    · apply supported_code
    · apply Expressible.member
  have old : ∀ b ∈ CountableIn W U, Supported W omegaZ ∅ X Y H T (strategyZ s) b → b ∈ E :=
    fun _ h f => mem_sep.mpr ⟨h,f⟩
  have seed := closes_seed m ht s hs j
  rw [← j.omega] at seed
  exact (code.transfer j.elem m.trans j.trans _ hv).mp old _ (r.domain U hu lu k)
    ⟨seed_meet m j hx nx (fun _ h => mem_union.mpr (.inl h)),
      seed_meet m j (sub hy) ny (fun _ h => mem_union.mpr (.inr h)),_,
      j.trans _ (j.elem.maps (countable_in m ht)) (r.domain T ht lT k),
      seed,seed_marks m j hx (sub hy) hh,seed_builds m j d sub hx hy⟩

end
end UniversalDet.Companion
