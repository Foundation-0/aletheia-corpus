def patch(p, subs):
    s=open(p,encoding='utf-8').read()
    for a,b in subs:
        assert s.count(a)==1,(p,s.count(a),a[:90]); s=s.replace(a,b)
    open(p,'w',encoding='utf-8').write(s)
patch('tests/test_claims_lock_r5.py',[('"14/14"','"21/21"'),('*["FAILS_AS_EXPECTED"] * 8, "SKIP"]','*["FAILS_AS_EXPECTED"] * 15, "SKIP"]')])
patch('tests/test_hypothesis_witness_i3.py',[
("""    return f'macro "make" : command => `(command|\\n  {command})\\nmake\\n'
""","""    return f'macro "make" : command => `({"" if "\\n" in command else "command|"}\\n  {command})\\nmake\\n'
"""),
('''"EquationByMacro": (THREE + by_macro("theorem $(Lean.mkIdent `f.eq_1) (n : Nat) (h1 : n > 10) (h2 : n < 5) : f n = 17 := by omega"), {"f.eq_1": [MISSING]}),''',
 '''"EquationByMacro": (by_macro("theorem $(Lean.mkIdent `f.eq_1) (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = 17 := by omega"), {"f.eq_1": [MISSING]}),'''),
('''"FlatConstructor": ("structure Hyp (n : Nat) : Prop where\\n  h1 : n > 10\\n  h2 : n < 5\\n" +''','''"FlatConstructor": ("inductive Hyp (n : Nat) : Prop | mk (h1 : n > 10) (h2 : n < 5)\\n" +'''),
('''theorem v : ∃ n m : Nat, overlap n m > 0 := ⟨1, 0, by generalize hn : 1 = n; generalize hm : 0 = m; fun_cases overlap n m <;> simp_all⟩
''','''theorem v : ¬ ∃ n m : Nat, overlap n m = 100 ∧ n + m = 3 := by rintro ⟨n, m, h, e⟩; revert h e; fun_cases overlap n m <;> intros <;> omega
'''),
("A.lean:5 M.macro_t","A.lean:4 M.macro_t"),
])
patch('aletheia/hypothesis_witness.py',[
('''_VACUOUS_MACRO = """macro "aletheia_make" : command => `(command|
''','''_VACUOUS_MACRO = """macro "aletheia_make" : command => `(
'''),
('''          "def aletheia_f (n : Nat) : Nat := n\\n" + _VACUOUS_MACRO % "theorem $(Lean.mkIdent `aletheia_f.eq_1) (n : Nat) (h1 : n > 10) (h2 : n < 5) : aletheia_f n = n + 1 := by unfold aletheia_f; omega",
''','''          _VACUOUS_MACRO % _CONTRADICTORY.strip().replace("aletheia_contradictory_hyps", "$(Lean.mkIdent `aletheia_f.eq_1)"),
'''),
])
