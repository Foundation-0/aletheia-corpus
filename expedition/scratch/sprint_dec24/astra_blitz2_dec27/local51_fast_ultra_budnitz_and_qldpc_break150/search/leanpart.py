def certificate(entry):
    name = 'signed' + str(entry["spec"][0])
    p = entry["spec"][1]
    table = [(j,0) for j in entry["pi"]]
    mat = [[tuple(q) for q in row] for row in entry["rows"]]
    yield ""
    yield f"def {name} : Code := ⟨{p}, {table}, {mat}⟩"
    d = len(entry["X"])
    for key in ("X", "Z", "dualX", "dualZ"):
        row = [divmod(q, p) for q in entry[key]]
        yield f"def {name}_{key} : Row := {row}"
    yield f"theorem {name}_certificate : {name}.certified {d} {name}_X {name}_Z := by"
    yield f"  apply Code.sound (dx := {name}_dualX) (dz := {name}_dualZ)"
    yield "  decide +kernel"
    yield f"#print axioms {name}_certificate"
