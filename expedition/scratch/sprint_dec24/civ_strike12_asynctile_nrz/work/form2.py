from pathlib import Path
f=Path('formal.py')
s=f.read_text().replace('b[{K+3}:4]','b[7:4]').replace('text = "module tok','text = f"module tok')
s=s.replace('    return sat(text, [(top + " step"', '''    if base_top != SYNC[0]:
        text = text.replace("assign hold = ok", "assign hold = !en & !tnz & nz == 0 & ok")
    return sat(text, [(top + " step"''')
s=s.replace('def control(top):','def control(top, compress=False):').replace('three ordering','four ordering').replace('have opened.','have opened.\n      G4  the last hold buffer fires only after the enable pulse has closed.')
s=s.replace('    inst = {c[1]', '''    if compress:
        # Finite searches only. Keep the endpoints, collapse interior series buffers.
        # Inserting stutters lifts each trace to the full chain. Induction uses every cell.
        for path in ("u_dly", "u_hold"):
            line_cells = sorted([c for c in cells if "." + path + "." in c[1]],
                                key=lambda c: int(c[1].split("[")[-1].split("]")[0]))
            for a, b in zip(line_cells, line_cells[1:]):
                need(b[0] == "BUF" and b[2] == [a[3]], "delay chain")
            drop = {c[3] for c in line_cells[3:]}
            cells = [[ty, name, pins, line_cells[-1][3] if y == line_cells[2][3] else y]
                     for ty, name, pins, y in cells if y not in drop]
    inst = {c[1]''')
s=s.replace(' & ({T1D} == {t1} ?', ' & ({ref(h[-1],s,e)} != {t1} | !{x} & {E} == 0) & ({T1D} == {t1} ?')
s=s.replace('  wire [{n-1}:0] mask =', '''  wire h4 = !{g['u_x']} & {ens} == 0;
  wire [{n-1}:0] mask = ~(({n}'d0 | !h4) << {idx[h[-1]]}) &''').replace('!done | (tok & ra', '!done | (h4 & tok & ra')
s=s.replace('    jobs = [(base, goals)]','''    if not compress:
        return [(base, goals)] + control(top, True)
    jobs = []''')
s=s.replace(' & e{i}[2])" for i in range(cut, steps)', ' & e{i}[2] & (|e{i}[{K+3}:4]))" for i in range(cut, steps)')
s=s.replace('    out["names"] = [r[0] for r in rows if not r[0].startswith("product")]', '''    out["names"] = [r[0] for r in rows]
    out["total_sat_queries"] = sum(out["obligations"].values()) + sum(w["sat"] + w["unsat"] for w in out["critical"].values())''')
s=s.replace('    return [\n        ("select setup', '''    return [
        ("ack after pulse closes (G4)", "H", H, 3),
        ("select setup''')
s=s.replace('("accumulator loop setup", None, H + 4 + NZ + N + 2,','("accumulator loop setup", None, H + 4 + NZ + N + 2,')
f.write_text(s)
