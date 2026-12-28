from pathlib import Path
p=Path('src/tamper.py')
s=p.read_text().replace("    for t in 'XZ':\n        b=deepcopy(a)",'''    b=deepcopy(a)
    b['n']=1001
    yield 'qubit-cap',b
    # A single transposition on all supports preserves the abstract code
    # but breaks the proposed cyclic action on its labelled matrices.
    b=deepcopy(a)
    for t in 'XZ':
        for r in b['checks'][t]+[b['distance'][t]['witness']]:
            r[:]=sorted(1-q if q<2 else q for q in r)
    yield 'orbit',b
    for t in 'XZ':
        b=deepcopy(a)
        b['checks'][t].pop()
        yield 'lost-row-'+t,b
        b=deepcopy(a)
        row=b['checks'][t][0]
        row.append(next(j for j in range(a['n']) if j not in row))
        row.sort()
        yield 'row-cap-'+t,b
        b=deepcopy(a)
        word=b['distance'][t]['witness']
        word[0]=word[1]
        yield 'repeated-witness-'+t,b
        b=deepcopy(a)
        word=b['distance'][t]['witness']
        word[0]=next(j for j in range(a['n']) if j not in word)
        word.sort()
        yield 'wrong-syndrome-'+t,b
        b=deepcopy(a)''',1)
p.write_text(s)
p=Path('src/audit.py')
s=p.read_text().replace('12+(data','22+(data')
s=s[:s.index("print('ceiling assignments")] + s[s.index("print('theorems'"):]
s=s.replace("'-I -B -O'","'-I -O -B'")
p.write_text(s)
