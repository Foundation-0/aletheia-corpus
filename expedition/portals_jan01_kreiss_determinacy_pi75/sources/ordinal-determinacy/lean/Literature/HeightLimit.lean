import Literature.HeightPlays
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Heights
variable {h l n p q r u v c d e T : Z}


def Match (x y t a b u n : Z) :=
  ∀ i ∈ n, (i ∈ x ↔ i ∈ a) ∧ (i ∈ y ↔ i ∈ b) ∧ ev t i = ev u i

def Local (x y t : Z) (p : Z → Z → Z → Prop) :=
  ∃ n ∈ omegaZ, ∀ a b u, Match x y t a b u n → p a b u

variable {φ ψ : Z → Z → Z → Prop}

theorem Local.both (v : Local x y t φ) (w : Local x y t ψ) :
    Local x y t (fun a b u => φ a b u ∧ ψ a b u) := by
  obtain ⟨c,d,f⟩ := v
  obtain ⟨a,b,g⟩ := w
  have o : omegaZ.IsOrdinal := isOrdinal_toZFSet _
  by_cases s : c ∈ a
  · exact ⟨_,b,fun _ _ _ z => ⟨f _ _ _ (fun _ e => z _ ((o.mem b).mem_trans e s)),g _ _ _ z⟩⟩
  · have p := ((o.mem d).notMem_iff_subset (o.mem b)).mp s
    exact ⟨_,d,fun _ _ _ z => ⟨f _ _ _ z,g _ _ _ (fun _ e => z _ (p e))⟩⟩

theorem Local.map (v : Local x y t φ) (q : ∀ a b u, φ a b u → ψ a b u) :
    Local x y t ψ := by
  obtain ⟨c,d,f⟩ := v
  exact ⟨_,d,fun _ _ _ e => q _ _ _ (f _ _ _ e)⟩

theorem cell (d : i ∈ omegaZ) : Local x y t fun a b u =>
    (i ∈ x ↔ i ∈ a) ∧ (i ∈ y ↔ i ∈ b) ∧ ev t i = ev u i := by
  obtain ⟨i,rfl⟩ := omegaZ_cases d
  exact ⟨_,natZ_in_omega (i+1),fun _ _ _ h => h _ (natZ_lt.mpr (Nat.lt_succ_self i))⟩

theorem Local.sample (v : Local x y t φ)
    (lim : ∀ n ∈ omegaZ, ∃ a b u, Valid D K a b u ∧ Match x y t a b u n) :
    ∃ a b u, Valid D K a b u ∧ φ a b u := by
  obtain ⟨n,d,f⟩ := v
  obtain ⟨a,b,u,w,h⟩ := lim _ d
  exact ⟨_,_,_,w,f a b u h⟩

theorem start_read (m : ModelsZF D) (x y t) :
    Local x y t fun _ _ u => boundAt D t = boundAt D u ∧ rootAt D t = rootAt D u :=
  ((cell (num_mem m (natZ_in_omega 0) (natZ_in_omega 0))).both
    (cell (num_mem m (natZ_in_omega 0) (natZ_in_omega 1)))).map
      fun _ _ _ e => ⟨e.1.2.2,e.2.2.2⟩

theorem level_read (m : ModelsZF D) (x y t) (s : i ∈ omegaZ) :
    Local x y t fun a b u =>
      (Node D x i ↔ Node D a i) ∧ (Node D y i ↔ Node D b i) ∧ levelAt D t i = levelAt D u i :=
  ((cell (num_mem m s s)).both (cell (num_mem m (natZ_in_omega 1) s))).map
    fun _ _ _ e => ⟨e.1.1,e.1.2.1,e.2.2.2⟩

theorem edge_read (m : ModelsZF D) (x y t) (s : i ∈ omegaZ) (q : v ∈ omegaZ) :
    Local x y t fun a b u =>
      (Child D x i v ↔ Child D a i v) ∧ (Child D y i v ↔ Child D b i v) ∧
        levelAt D t v = levelAt D u v :=
  ((level_read m x y t q).both (cell (num_mem m q s))).map
    fun _ _ _ e => ⟨and_congr e.1.1 (and_congr Iff.rfl e.2.1),
      and_congr e.1.2.1 (and_congr Iff.rfl e.2.2.1),e.1.2.2⟩

theorem play_read (m : ModelsZF D) (x y t) (s : i ∈ omegaZ) (q : j ∈ omegaZ) :
    Local x y t fun _ _ u => replyAt D t i j = replyAt D u i j ∧
      (pair i j ∈ relation D t ↔ pair i j ∈ relation D u) := by
  apply (cell (num_mem m (natZ_in_omega 2) (num_mem m s q))).map
  intro a b u e
  refine ⟨e.2.2,?_⟩
  rw [active s q,active s q,replyAt,replyAt,e.2.2]

end Heights
end
end UniversalDet.Literature
