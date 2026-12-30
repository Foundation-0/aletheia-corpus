import sys,base64,hashlib,json,subprocess,pathlib
d=pathlib.Path('source')
paths={p.split('/',2)[-1]:(sha,int(size)) for p,sha,size in (line.split('\t') for line in (d/'index.tsv').read_text().splitlines() if line.startswith('studies/entropic-madelung-equilibrium/'))}
for name in sys.argv[1:]:
    sha,size=paths[name]
    b=json.loads(subprocess.check_output(['gh','api',f'repos/Foundation-0/continuum/git/blobs/{sha}']))
    data=base64.b64decode(b['content'])
    if len(data)!=size or b['sha']!=sha or hashlib.sha1(b'blob %d\0'%size+data).hexdigest()!=sha:
        raise ValueError(name)
    (d/name).write_bytes(data)
    print(name,sha,size)
