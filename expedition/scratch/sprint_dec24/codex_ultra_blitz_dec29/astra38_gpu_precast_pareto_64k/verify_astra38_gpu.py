"""Read-only release audit. No CUDA, NumPy, dynamic source imports or network required."""
import os
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
sys.path.insert(0,str(ROOT))

from auditlib import check,pin,read,sha
from rebuild import build,encode
import memory

# The top-level session transcripts grow while the release is being verified.
# Worker logs under raw/ are immutable evidence and remain in the manifest.
EXCLUDED={'BRIEF_ASTRA38_GPU.md','BRIEF_ASTRA38_FINISH.md',
          'astra38_gpu_precast_pareto_64k.log','astra38_gpu_finish.log','SHA256SUMS'}
FLAGS=(('-I','-B'),('-I','-O','-B'),('-I','-B','-W','error'))
TOOLS=('verify_astra38_gpu','mutate_astra38_gpu')

def manifest():
    paths=[]
    for f in Path('.').rglob('*'):
        if '.cache' in f.parts: continue
        check(not f.is_symlink(),'unexpected symlink')
        if f.is_file() and str(f) not in EXCLUDED and '__pycache__' not in f.parts and '.cache' not in f.parts:
            paths.append(str(f))
    return ''.join(f'{pin(f)}  {f}\n' for f in sorted(paths)).encode()

def table_test():
    table=memory.Table()
    for name,rel,dest in [('Ax',1,'By'),('By',0,'Cz'),('Cz',2,'Du'),('Du',0,'Et')]:
        table.write(name,rel,dest)
    check(table.read('Ax',[1,0,2,0])=='Et','four hops')
    table.write('Du',0,'Fe')
    check(table.read('Ax',[1,0,2,0])=='Fe','overwrite')
    for j in range(28):
        table.write('X'+chr(j//26+65)+chr(j%26+65),0,'Fe')
    table.write('Ax',1,'By')
    table.write('New',2,'Fe')
    check(not table.read('Ax',[1]) and table.read('By',[0])=='Cz' and len(table.entries)==32,'FIFO')

def receipt(files,result,mut):
    check(mut['attempted']==mut['killed']==sum(mut['families'].values())>=2000 and not mut['survivors'],'fault tests')
    return encode(dict(derived=sha(encode({k:sha(v) for k,v in files.items()})),
        decisions=result['verdicts'],mutations=mut['killed'],survivors=0))

def r4(outputs):
    return {k:[dict(flags=list(flags),bytes=len(v),sha256=sha(v),stderr_bytes=0,exit_code=0)
               for flags in FLAGS] for k,v in outputs.items()}

def main():
    check(sys.argv[1:] in ([],['--core']),'options')
    full=not sys.argv[1:]
    if full:
        check(manifest()==Path('SHA256SUMS').read_bytes(),'release manifest')
    table_test()
    files,result=build()
    for k,v in files.items():
        check(Path(k).read_bytes()==v,'derived '+k)
    mut=read('MUTATIONS.json')
    output=receipt(files,result,mut)
    if full:
        from publication import render
        check(read('R4.json')==r4(dict(zip(TOOLS,[output,encode(mut)]))),'R4 checksums')
        for k,v in render().items():
            check(Path(k).read_bytes()==v,'publication '+k)
    sys.stdout.buffer.write(output)

if __name__=='__main__':
    main()
