"""Read the new Door 22 PR at its head and compare the actual files to the local Door."""
from snapshot import api, gql, tab, utc, BASE
import hashlib, json, re
root = BASE.parent / 'door22_ext_visibility_lean'
pr=api('repos/Foundation-0/math0/pulls/453')
head=pr['head']['sha']
files=api('repos/Foundation-0/math0/pulls/453/files?per_page=100')
if head!='4204cbc33035dc6e635a7b943ab303f87f4ac4c2' or len(files)!=pr['changed_files']:raise ValueError(head)
data=gql('repository(owner:"Foundation-0",name:"math0"){'+ ' '.join('x%d:object(expression:%s){oid ... on Blob{text}}'%(i,json.dumps(head+':'+r['filename'])) for i,r in enumerate(files))+'}')['repository']
changes=[]
decl=[]
for i,f in enumerate(files):
    p=f['filename']
    raw=data['x'+str(i)]['text'].encode()
    local=root/p.removeprefix('studies/shtuka-ext-visibility/')
    same=local.read_bytes()==raw if local.is_file() else None
    if f['sha']!=data['x'+str(i)]['oid'] or hashlib.sha1(b'blob %d\0'%len(raw)+raw).hexdigest()!=f['sha']:raise ValueError(p)
    changes.append([pr['number'],head,pr['base']['sha'],pr['created_at'],pr['state'],utc(),p,f['sha'],len(raw),hashlib.sha256(raw).hexdigest(),same])
    if p.endswith('.lean'):
        for j,line in enumerate(raw.decode().splitlines(),1):
            m=re.match(r'^\s*(?:@\[.*?\]\s*)?(?:(?:noncomputable|private|protected|partial|unsafe|public)\s+)*(theorem|lemma|structure|class|def|abbrev|inductive|axiom)\s+([^ (\[:{]+)',line)
            if m:decl.append([head,p,f['sha'],j,*m.groups()])
tab('pack453_files.tsv','PR head base createdUTC state checkedUTC file blob bytes sha256 equalsDoor22',changes)
tab('pack453.tsv','head file blob line kind name',decl)
print([(x[6],x[-1]) for x in changes],len(decl),sum(x[4] in ('theorem','lemma') for x in decl))
