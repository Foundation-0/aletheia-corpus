from pathlib import Path
p=Path('deliverable/src/tamper.py')
s=p.read_text().replace("    for t in 'XZ':\n        b=deepcopy(a)", """    b=deepcopy(a)
    b['distance']['d']+=1
    yield 'overclaim',b
    for t in 'XZ':
        b=deepcopy(a)
        b['distance'][t]['witness']=list(a['checks'][t][0])
        b['distance'][t]['value']=len(a['checks'][t][0])
        b['distance']['d']=len(a['checks'][t][0])
        yield 'stabiliser-'+t,b
        b=deepcopy(a)""",1)
s=s.replace("        # Repeating the expensive distance failure on the smallest code suffices.\n        if case=='nonminimum' and obj['n']!=352:", "        if case=='nonminimum' and w!=5:")
p.write_text(s)
