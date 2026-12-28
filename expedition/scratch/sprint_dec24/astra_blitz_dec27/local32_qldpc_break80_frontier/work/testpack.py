from pathlib import Path
p=Path('deliverable/verify.sh')
s=p.read_text().replace('|roots','').replace(' || $phase == roots','',1)
s=s.replace("  compile neighbours\n  compare_result neighbours.csv python3 -I -B src/neighbours.py \"$tmp/neighbours\"", '  compare_result windows.csv python3 -I -B -W error src/windows.py')
s=s[:s.index('if [[ $phase == all || $phase == roots')] + s[s.index('if [[ $phase == all || $phase == python'):]
s=s.replace('  compile ceiling\n','  compile ceiling\n  compare_result hardware.csv python3 -I -B -W error src/hardware.py "$tmp/ceiling"\n')
s=s.replace('  compare_result python.csv python3 -I -O -B','  compare_result python.csv python3 -I -O -B')
p.write_text(s)
p=Path('deliverable/src/audit.py')
s=p.read_text().replace(",'roots'","").replace("1 if tab=='roots' else ","")
s=s.replace("s:9+(s=='352-32-11')","s:12+(data[s]['w']==5)")
s=s[:s.index("if len(table('neighbours'))")]+'''if len(table('hardware'))!=38 or any(int(r['upper_bound'])>12 for r in table('ceiling')):
    raise ValueError('census summary')
print('hardware assignments',sum(int(r['assignments']) for r in table('hardware')))
print('hardware representatives',sum(int(r['orbits']) for r in table('hardware')))
''' +s[s.index("print('theorems'"):]
s=s.replace('!=38','!=38')
s=s.replace("print('codes'", """if len({(r['code'],r['case']) for r in cases})!=len(cases):
    raise ValueError('duplicate mutation')
for r in cases:
    if not r['cpp'] or not r['python'] or (r['case']=='nonminimum' and
            not r['cpp']==r['python']=='shorter logical'):
        raise ValueError('rejection')
if {r['code'] for r in table('construction')}!=set(data):
    raise ValueError('construction list')
print('codes'""")
p.write_text(s)
