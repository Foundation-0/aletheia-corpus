s=open('cover').read()
a=s.index("theorem geometry")
b=s.index("theorem omitted")
s=s[:a]+'''theorem rootCons {x : Root} {xs : List Root} {p : Root → Bool}
    (h : p x = true ∧ xs.all p = true) : (x::xs).all p = true :=
  Bool.and_eq_true_iff.mpr h

'''+''.join(f'theorem line{i} : roots.all (holeCheck (roots.getD {i} v0.root)) = true := by decide +kernel\n' for i in range(120))+'''
theorem geometry : roots.length = 120 ∧ roots.Nodup ∧
    roots.all (fun x => decide (prod x x = ⟨4,0⟩)) = true ∧
    roots.all (fun x => roots.all (holeCheck x)) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact ('''+'\n    '.join(f'rootCons ⟨line{i},' for i in range(120))+'\n    rfl'+'⟩'*120+')\n\n'+s[b:]
open('cover2','w').write(s)
