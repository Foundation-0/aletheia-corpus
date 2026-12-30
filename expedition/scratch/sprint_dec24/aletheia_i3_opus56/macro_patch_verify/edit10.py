def patch(p, subs):
    s=open(p,encoding='utf-8').read()
    for a,b in subs:
        assert s.count(a)==1,(p,s.count(a),a[:90]); s=s.replace(a,b)
    open(p,'w',encoding='utf-8').write(s)
W='''    "HonestWhere": ("theorem a : 1 = 1 := rfl where\\n  t (n : Nat) (h : n > 10) : %s := by omega\\ntheorem a.t_satisfiable_witness : ∃ (n : Nat) (h : n > 10), True := ⟨11, by decide, trivial⟩\\n", {"a.t": %s}),
'''
patch('tests/test_hypothesis_witness_i3.py',[
(W%("n ≠ 0","[]"), W%("n > 5","[]")+"    # Lean compiles this helper as `n = 0 → False`: `n = 0` is a premise then, and nothing meets all of them.\n"+W.replace("HonestWhere","WhereRefutes")%("n ≠ 0","[MISMATCH]")),
('''                       {"a._proof_2": [MISSING]}),
    "EquationByMacro"''','''                       {"a._proof_1": [MISSING], "a._proof_2": [MISSING]}),
    "EquationByMacro"'''),
])
patch('aletheia/hypothesis_witness.py',[
("""premises, `... (h1 : A) (h2 : B) : False`, cannot have a witness. Stated as `(h1 : A) : ¬ B` it can. The
""","""premises, `... (h1 : A) (h2 : B) : False`, cannot have a witness. Stated as `(h1 : A) : ¬ B` it can, but not as a
helper behind `where` or `let rec`, for which Lean itself writes the one form for the other: give it a `theorem`. The
"""),
])
