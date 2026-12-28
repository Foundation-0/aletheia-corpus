from pathlib import Path
src=Path("Pairs.lean").read_text()
src=src[:src.index("theorem Template.logical_cap")] + """theorem logical_cap (a b : List Symbolic) (v : Symbolic) (blocks : List Nat) (columns : Nat)
    (hv : v.all (fun q => q.1 < columns) = true)
    (hpair : symbolicPartition a [v] = true)
    (hz : b.all (fun x => !(parity (sProject blocks) x)) = true)
    (hodd : parity (sProject blocks) v = true)
    (p : Int) (hp : 0 < p) (t : Form) :
    let z := support p t v
    z.length ≤ v.length ∧
      logical p columns z.length (b.map (specialize t)) (a.map (specialize t)) z := by
  intro z
""" + src[src.index("  obtain ⟨hn, hl, hs⟩ := unmatched_properties"):]
src=src.replace("by simpa [c, instantiate, specialize] using\n        of_decide_eq_true", "of_decide_eq_true")
src=src.replace("∀ x ∈ c.zRows,", "∀ x ∈ b.map (specialize t),")
src=src[:src.index("      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx",src.index("theorem logical_cap"))]+"""      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      rw [specialization_projection]
"""+src[src.index("      simpa only [Bool.not_eq_true"):]
Path('Pairs.lean').write_text(src)
