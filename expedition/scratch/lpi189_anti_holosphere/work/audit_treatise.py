from pathlib import Path
import subprocess,re
p=Path('SOP27_RECURSIVE_BEDROCK_PEEL_ANTI_HOLOSPHERE.md')
s=p.read_text()
walls=re.findall(r'^### W(\d+)\..*?\n(.*?)(?=^##|\Z)',s,re.M|re.S)
if [int(w[0]) for w in walls]!=list(range(1,22)):raise ValueError(walls)
for w,body in walls:
    hits=re.findall(r'^- \*\*T([1-4])\.\*\* (.{30,})',body,re.M)
    if ''.join(h[0] for h in hits)!='1234':raise ValueError(w)
print('PASS',len(walls),'walls, 84 separately populated tests')
cites=sorted(set(re.findall(r'`([A-Za-z0-9_./-]+\.(?:lean|py|md)):(\d+)`',s)))
for f,line in cites:
    if f.startswith('pkg/'):path=Path('../pr_stage/pr_math0_anti_holospheric_cancellation')/f
    elif f.startswith(('work/','STAGE_')):path=Path(f)
    else:path=Path('../..')/f
    if f.endswith('POINT_CHARGES_N3_REPORT.md'):
        t=subprocess.check_output(['git','-C','../../repos/point-charges','show','origin/pr26:'+f],text=True)
    else:t=path.read_text()
    ref=t.splitlines()[int(line)-1].strip()
    if not ref: raise ValueError(f,line)
    print(f,line,ref[:95])
if len(cites)<10:raise ValueError('too few citations')
print('PASS',len(cites),'unique citations in join')
