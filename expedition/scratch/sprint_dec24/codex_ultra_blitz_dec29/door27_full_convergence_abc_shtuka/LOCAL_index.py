"""Re-index cached and local Git objects. No network, working-tree checkout or build."""
import csv
import gzip
import hashlib
import io
import json
import os
import re
import subprocess
from collections import Counter, defaultdict
from pathlib import Path

os.environ.update(CUDA_VISIBLE_DEVICES="", GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0")
D = Path(__file__).resolve().parent
E = D.parents[3]
B = D.parents[1]/'portals_dec29_gln_pnp/shtuka_legs_door/door7_cross_repo_convergence'
roots = {
    'definition': E.parent/'definition',
    'continuum': E.parent/'continuum',
    'cave-expedition': E/'publish/rescue/cave-expedition',
    'bayt-al-hikma': E.parent/'bayt-al-hikma',
    'quotient-lp-bounds': E/'repos/quotient-lp-bounds',
    'math0': E.parent/'math0',
}
names = {'Foundation-0/'+r:r for r in roots}
def rows(name):
    with (D/name).open() as f:
        yield from csv.DictReader(f, delimiter='\t')
def tree(repo, sha):
    cached = B/'api/trees'/(sha+'.gz')
    if cached.exists():
        return json.loads(gzip.decompress(cached.read_bytes()))
    data = subprocess.run(['git','-C',roots[repo],'ls-tree','-rz',sha],capture_output=True)
    if data.returncode:
        return {}
    return {p.decode():k.split()[-1].decode() for obj in data.stdout.split(b'\0') if obj
            for k,p in (obj.split(b'\t',1),)}
changes = defaultdict(dict)
for r in rows('paths.tsv'):
    if r['repo'] in names and names[r['repo']]!='math0':
        changes[(names[r['repo']],r['PR'],r['head'])][r['path']] = r['status']
main = {}
for r in rows('repositories.tsv'):
    if r['repo'] not in names:
        continue
    repo, head = names[r['repo']], r['tip']
    main[repo] = head
    for p in tree(repo,head):
        if repo=='math0' and not p.startswith(('studies/physics-positivity-lumpability/','sym2_spectral_defect_tate_dim3/')):
            continue
        changes[(repo,'main',head)][p]='main'
pattern = re.compile(r'AdelicModel|Shtuka|abc[-_]lean|Jugendtraum|constantterm/gln|lsernau|alp[oö]ge|2612\.0205|RankLattice|residualPlus|lumpability|conditional projection|RefinedDefect|GaussianModel|Kempf.{0,4}Ness|Sym2Frobenius|truncatedIndex|BarePremodule|WittVanishing|heightedplacesystem|coarse.grain|depthStep|one_step_defect|GaugeShadow|grDist', re.I)
decl = re.compile(r'^\s*(?:@\[[^]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|public|local)\s+)*(theorem|lemma|def|abbrev|structure|class|inductive|axiom|opaque)\s+([^\s(:{\[]+)')
# Several objects occur solely in older PR working copies.
extra={}
for line in (B/'indexes/clones.tsv').read_text().splitlines():
    repo,dirname,*_=line.split('\t')
    if repo!='[REDACTED_SECRET:private_org_ref]':
        continue
    result = subprocess.run(['git','-C',dirname,'rev-parse','--path-format=absolute','--git-common-dir'],capture_output=True)
    if result.returncode==0:
        extra.setdefault(result.stdout.strip(),dirname)
counts = Counter()
types = Counter()
seen = set()
with gzip.GzipFile(str(D/'LOCAL.tsv.gz'),'wb',mtime=0) as gz, io.TextIOWrapper(gz,encoding='utf8') as f:
    writer=csv.writer(f,delimiter='\t',lineterminator='\n')
    writer.writerow(('repo','ref','commit','change','path','blob','source','sha256','lineCount','hitLines','lexicalDeclarations'))
    for (repo,ref,head),paths in sorted(changes.items()):
        files = tree(repo,head)
        for p,change in sorted(paths.items()):
            h = files.get(p,'')
            out = [repo,ref,head,change,p,h]
            if not h:
                status = 'removed' if change.upper() in ('REMOVED','DELETED') else 'no-tree-or-path'
                counts[repo,status]+=1
                writer.writerow(out+[status,'','','',''])
                continue
            obj = B/'sources/objects'/(h+'.gz')
            if obj.is_file():
                content = gzip.decompress(obj.read_bytes())
                via = 'door7'
            else:
                result = subprocess.run(['git','-C',roots[repo],'cat-file','blob',h],capture_output=True)
                if result.returncode and repo=='definition':
                    for directory in extra.values():
                        result = subprocess.run(['git','-C',directory,'cat-file','blob',h],capture_output=True)
                        if not result.returncode:
                            break
                if result.returncode:
                    counts[repo,'no-blob']+=1
                    writer.writerow(out+['no-blob','','','',''])
                    continue
                content = result.stdout
                via = 'git'
            if hashlib.sha1(b'blob '+str(len(content)).encode()+b'\0'+content).hexdigest()!=h:
                raise ValueError((repo,p,h))
            digest = hashlib.sha256(content).hexdigest()
            seen.add(h)
            counts[repo,'verified']+=1
            if b'\0' in content[:8192]:
                writer.writerow(out+[via+'-binary',digest,'','',''])
                continue
            lines = content.decode('utf8','replace').split('\n')
            hits=[]
            declarations=[]
            islean = p.endswith('.lean')
            for n,line in enumerate(lines,1):
                if pattern.search(line):
                    hits.append(str(n))
                m = decl.match(line) if islean else None
                if m:
                    declarations.append(f'{n}:{m[1]}:{m[2]}')
            counts[repo,'hits']+=int(bool(hits))
            types[repo,'lean']+=int(islean)
            types[repo,'declarations']+=len(declarations)
            writer.writerow(out+[via,digest,len(lines)-int(not lines[-1]),','.join(hits),' '.join(declarations)])
print('distinct blobs',len(seen))
for r in sorted(roots):
    print(r, {k:v for (repo,k),v in (counts+types).items() if r==repo})
