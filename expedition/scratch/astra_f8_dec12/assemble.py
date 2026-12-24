"""Assemble pinned review notes and link exact evidence."""
from pathlib import Path
import re
base=Path(__file__).resolve().parent
def note(name):
    return (base/(name+'.md')).read_text().strip()
def check(ok,description):
    if not ok:
        raise ValueError(description)
top=[]
for row in (base/'close/top25.tsv').read_text().splitlines():
    number,branch,sha,target,state,title=row.split('\t',5)
    check(target=='main',row)
    top.append('| [#'+number+'](https://github.com/1337isnot1337/solved-conjectures/pull/'+number+') | `'+branch.removeprefix('review/')+'` | `'+sha[:9]+'` | '+state+' |')
check(len(top)==25,'wrong PR count')
front=note('front')+'\n'+'\n'.join(top)
bec=note('bec')+'\n'+note('bec2')
bec=bec.replace('ae09780ef48547343ec6a289a994e8e9b9fd3c89','459e7e1de357099dc7e7a5e6db19cfecf0d27d22')
bec=bec.replace('astra_f8_dec12/patch/','astra_f8_dec12/patch2/')
comb=note('comb').replace('`3.1 and (3.13)', 'Section 3.1 and (3.13)')
comb=comb.replace('The two proposed extensions','The proposed extensions')
comb=comb.replace('Neither has had a separate referee or priority review.', 'The extensions have no separate referee or priority review.')
comb=comb.replace('The two resources at $j$','The two resources at $j$')
comb=comb.replace('N1 STRENGTHENED, draft for #1748.', 'N1 STRENGTHENED conditional on the imported adjustment bounds, PARTIAL review draft for #1748.')
comb=comb.replace('48,900,8136,35712,62208',r'48,\ 900,\ 8136,\ 35712,\ 62208')
good=note('good').replace('N1 exact transfer','N1 VERIFIED arithmetic transfer').replace('N1 concrete transfer and obstruction','N1 VERIFIED for the slice, OBSTRUCTION for the full target')
good=good.replace('The PR gives every quadratic index', 'At this earlier head the PR gives every quadratic index').replace('The PR gives every','The initial PR gives every')
good=good.replace('in linear \u00a72','in linear Section 2').replace('quadratic \u00a74','quadratic Section 4')
good=good.replace('but','but')
late=note('late').replace("The 257-simplex count across eleven systems is the authors’ receipt. I did not replay that LP subdivision during this follow-up.", "I then [replayed the upstream LP subdivision](astra_f8_dec12/square.sh) in all three modes with HiGHS 1.16.1. The eleven systems certified 257 simplices. Stdout SHA-256 was `49a72c8c6cc83ed83dd83fadac1ab52058bd6ba1ee0324432b4e337da22ff110`. This is an upstream replay alongside the independent scalar checks.")
siblings=note('siblings').replace('The construction works already for','This interim observation was superseded by `34df914f7` below. In the earlier version the construction works already for')
jl=note('jl').replace('No claim of priority or kernel verification.', 'This is an audit of the written proof. Priority and kernel verification are unestablished.')
report='\n\n'.join([front,bec,note('updates'),note('last'),jl,comb,good,note('receiver'),siblings,note('fresh'),note('folkman'),late,note('delivery')])+'\n'
receipt=note('receipt')+'\n'
for key,body in [('REPORT',report),('FINDINGS',receipt)]:
    target=base.parent/(key+'_ASTRA_F8_SOLVED_CONJECTURES_DEC12.md')
    target.write_text(body)
    print(target, len(body.splitlines()),len(body.split()),len(body.encode()))
    for x in re.findall(r'\]\((astra_f8_dec12/[^)]+)\)',body):
        if not (base.parent/x).exists() and not x.endswith('SHA256SUMS'):
            raise FileNotFoundError(x)
    check(body.count('```')%2==0,'fences')
    for i,line in enumerate(body.splitlines(),1):
        if line.count("`")%2 and not line.startswith("```"):
            print('check backticks',i,line[:130])
        if line.count('$')%2 and '`' not in line and not any(k in line for k in ['"$','$(']):
            print('check dollars',i,line[:130])
check(len(receipt.splitlines())<=35,'summary')

