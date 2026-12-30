"""Export exactly the five changed paths per local commit and separate apply-ready patches."""
import json, subprocess, sys
from pathlib import Path
root=Path(__file__).resolve().parent
pack=root/'pr_staging'
(root/'patches').mkdir(exist_ok=True)
for slug in sys.argv[1:]:
    sub=root/'.runs'/slug
    def git(*args):
        return subprocess.check_output(['git',*args],cwd=sub)
    r=root/'receipts'/slug
    if git('rev-parse','HEAD^').decode().strip()!=(root/'audit/pin.txt').read_text().strip():
        raise ValueError('wrong base')
    wanted=[f'codes/{slug}.json',f'notes/{slug}.md',f'certs/{slug}.json',
            f'circuits/{slug}/memory_x.stim',f'circuits/{slug}/memory_z.stim']
    if sorted(wanted)!=sorted(git('diff','--name-only','pin/main...HEAD').decode().splitlines()):
        raise ValueError('PR scope')
    (root/'patches'/(slug+'.patch')).write_bytes(git('diff','--full-index','--binary','pin/main...HEAD'))
    subprocess.run(['git','apply','--check',str(root/'patches'/(slug+'.patch'))],cwd=root/'upstream_qldpc_challenge',check=True)
    for path in wanted:
        data=git('show','HEAD:'+path)
        if any(token in data.lower() for token in (b'/home/',b'door31',b'blitz_dec',b'expedition/',b'research/candidates/')):
            raise ValueError(path)
        if data!=(sub/path).read_bytes():
            raise ValueError('uncommitted edits')
        (pack/path).parent.mkdir(parents=True,exist_ok=True)
        (pack/path).write_bytes(data)
    print(slug,'5 committed paths, patch applies cleanly')
