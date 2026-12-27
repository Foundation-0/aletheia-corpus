from pathlib import Path
p=Path('yosys_verify_asynccore.py')
s=Path('../work/r1/'+p.name).read_text()
s=s.replace('shutil.which("yowasp-yosys")]', '''shutil.which("yowasp-yosys"),
             os.path.abspath(os.path.join(HERE, "../work/venv/bin/yowasp-yosys"))]''')
s=s.replace('or (mname == top and code_group(n))','''or (mname == top and (code_group(n) or
                         re.fullmatch(r".*\\.add(\\.u)?\\.r|fin\\[\\d\\]\\.u\\.r|uz[ab]\\.u[01]\\.[pq]|um\\.(hi|lo)[01]", n)))''')
s=s.replace('def save_netlist',Path('../work/add.py').read_text()+'\ndef save_netlist')
s=s.replace('self.inputs = inputs','''self.inputs = inputs
        self.extra = list(receipt_groups(m)) if nl.get("pin_receipts") else []
        self.protected = nl.get("pin_receipts",False)''')
s=s.replace('    owner = {}','''    for bits, cond in core.extra:
        add(bits,cond)
    owner = {}''')
s=s.replace('            g2, u2 = scope', '''            if core.protected:
                direct = [term for term,r in zip(terms, sorted(readers.get(q, ())))
                          if not (q[0]=="s" and core.gates[q[1]][0]=="$_BUF_" and core.gates[r][0]=="c2"
                                  and r < core.first_pin)]
                if not direct:
                    raise ValueError("missing receipt")
                goal.append("(~%s | (%s))" % (name(q), " & ".join(direct)))
            g2, u2 = scope''')
s=s.replace('        self.ports =','''        self.first_pin = next((i for i,g in enumerate(self.gates) if g[0]=="$_BUF_"),len(self.gates))
        self.ports =''')
p.write_text(s)
