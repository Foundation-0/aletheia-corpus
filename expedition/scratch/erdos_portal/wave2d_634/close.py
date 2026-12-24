"""Finish the requested receipt only after confirming the live head and replays."""
import csv
import hashlib
import json
from pathlib import Path
import shutil
import subprocess

root = Path(__file__).resolve().parent
clone = Path('/tmp/erdos634_work')
branch = 'feat/erdos-634-oblique-lattice-dissections'
url = 'https://github.com/Foundation-0/incentre-lattices/pull/136'
cert_file = root/'ERDOS_634_CERT.json'
why = root/'SOP27_WHY_PEEL_ERDOS_634.md'


def need(ok, description):
    if not ok:
        raise ValueError(description)


def load(file):
    return json.loads((root/file).read_text())


def git(*args):
    return subprocess.check_output(['git', '-C', str(clone), *args],text=True).strip()


pr = load('final.json')
sha = (root/'sha').read_text().strip()
need(pr['url']==url and pr['state']=='OPEN' and pr['mergeable']=='MERGEABLE','PR')
need(pr['headRefName']==branch and pr['headRefOid']==sha==git('rev-parse','HEAD'),'head')
need(pr['baseRefName']=='main' and pr['baseRefOid']==git('rev-parse','main'),'base')
need(pr['body'].strip()==(root/'body.md').read_text().strip(),'PR description')
need(pr['title']==(root/'title.txt').read_text().strip(),'PR title')
need(not git('status','--porcelain','--ignored'), 'worktree')
need(git('branch','--show-current')==branch and git('rev-parse','--show-toplevel')==str(clone),'clone')
need(git('ls-remote','--heads','origin',branch).split()[0]==sha,'remote head')
need(load('commit.json')['sha']==sha,'commit')
for who in ['author','committer']:
    rec=load('commit.json')[who]
    need((rec['name'],rec['email'])==('Ahraz Arifuddin','shahid@askaconsult.com'),who)
paths=load('commit.json')['files']
need(len(paths)==13,'files')
for path in paths:
    need((clone/path).read_bytes()==(root/'replay'/Path(path).name).read_bytes(),path)

subprocess.run(['python3','-I','-B','audit.py','finalprs.json'],cwd=root,check=True)
ci=load('ci.json')
need(len(ci)==3 and all(check['bucket']=='pass' for check in ci), 'hosted checks')
cert=load(cert_file)
payload=cert['payload']
need(cert['sha256']==hashlib.sha256(json.dumps(payload,sort_keys=True,separators=(',',':')).encode()).hexdigest(),'digest')
for name in ['plain.json','opt.json','warnings.json','replay/ERDOS_634_CERT.json']:
    need((root/name).read_bytes()==cert_file.read_bytes(),name)
need((root/'expanded.tsv').read_bytes()==(root/'replay/census.tsv').read_bytes(),'Cartesian checks')
need(all(x in why.read_text() for x in ['U-1','U-2','U-3','U-4','U-5','Future-back','Why-Peel',sha,cert['sha256']]),'analysis')
need(clone.is_dir() and not clone.is_symlink() and clone.resolve()==clone,'cleanup path')
shutil.rmtree(clone)
need(not clone.exists(),'cleanup')
lines = [
    f'PR_URL={url}', f'BRANCH={branch}',f'SHA={sha}',
    'ERDOS_634_STATUS=OPEN_PARTIAL_UNIFORM_DOUBLE_ANGLE_BOUND_200_CENSUS_WITNESSES',
    f"CHECKS_TOTAL={payload['checks_total']}",
    f"CROSSCHECKS={payload['crosschecks']}",
    f"MUTANTS_KILLED={len(payload['mutations'])}",
    'R4_PARITY=3/3','CORE_FLOATS=0','BARE_ASSERTS=0','PYCACHE=0',
    'HYGIENE=PASS','CI_STATUS=PASS_3/3','MERGEABLE=MERGEABLE','OVERLAPPING_FILES=0','LAKE_BUILDS=0','GPU_RUNS=0','WEIGHTS=0','THIRD_PARTY_PRS=0',
    f'SOP27_PATH={why}',f'CERT_PATH={cert_file}',f"CERT_SHA256={hashlib.sha256(cert_file.read_bytes()).hexdigest()}",
    'CLEANUP_OK=YES'
]
need(len(lines)<=24,'receipt length')
out='\n'.join(lines)+'\n'
for name in ('erdos_wave2d_634_receipt.txt','erdos_wave2d_634_ext_receipt.txt'):
    result=root.parent.parent/name
    result.write_text(out)
    need(result.read_text()==out,name)
print(out,end='')
