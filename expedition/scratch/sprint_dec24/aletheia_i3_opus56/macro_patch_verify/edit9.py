def patch(p, subs):
    s=open(p,encoding='utf-8').read()
    for a,b in subs:
        assert s.count(a)==1,(p,s.count(a),a[:90]); s=s.replace(a,b)
    open(p,'w',encoding='utf-8').write(s)
patch('aletheia/hypothesis_witness.py',[
("""    let row ← run (α := Option Json) do
      let (base, loose)""","""    let row ← run (α := Option Json) do
      -- What rests on another axiom is reported, also a step that nothing uses.
      let axioms ← collectAxioms c.name
      let sound := axioms.all [``propext, ``Classical.choice, ``Quot.sound].contains
      let (base, loose)"""),
("""      if loose then
        let levels ← c""","""      if loose && sound then
        let levels ← c"""),
("""      if internal c.name && !byHand && row""","""      if internal c.name && !byHand && sound && row"""),
("""toJson ((← collectAxioms c.name).map toString))]))""","""toJson (axioms.map toString))]))"""),
])
patch('tests/test_hypothesis_witness_i3.py',[
("""    "CodeSorry": (by_code("t", "1 = 2", "sorryAx _ false"), {"t": ["SORRY"]}),
""","""    "CodeSorry": (by_code("t", "1 = 2", "sorryAx _ false"), {"t": ["SORRY"]}),
    "StepSorry": (by_code("t._proof_1", "1 = 2", "sorryAx _ false"), {"t._proof_1": ["SORRY"]}),
    "InductionSorry": (THREE + by_code("f.induct", "∀ (motive : Nat → Prop), motive 0 → ∀ n, motive n", "sorryAx _ false"), {"f.induct": ["SORRY", MISSING]}),
"""),
])
