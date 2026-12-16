from pathlib import Path
import subprocess as sp,sys,re,resource
dir=Path(sys.argv[1])
p=sp.Popen(['git','-C',dir,'cat-file','--batch'],stdin=sp.PIPE,stdout=sp.PIPE)
count=skip=0
for line in (dir/'.tree').open():
    meta,fn=line.rstrip('\n').split('\t',1)
    if not meta.startswith("100") or fn.startswith(('/','"','.')) or '..' in Path(fn).parts: continue
    if not re.search(r'(?i)\.(py|rs|c|cxx|h|cc|cpp|cu|cuh|hpp|mjs|js|tsx?|jsx|vue|jsonl?|html?|css|mdx?|tex|lean|toml|go|sh|ps1|yml|yaml|lua|txt|ipynb|jl|scala|zig|swift|cs|java|rb|sql|r|svelte|m|kt|csv|wgsl|pdf)$|^LICENSE$',fn) or re.search(r'(?i)(node_modules/|\.min\.js|lock\.json|\.bundle\.js)',fn):continue
    p.stdin.write(meta.split()[2].encode()+b'\n');p.stdin.flush()
    b=p.stdout.readline().split()
    if len(b)!=3:skip+=1;continue
    n=int(b[-1]);data=p.stdout.read(n+1)
    path=dir/fn
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_bytes(data[:-1]);count+=1
p.stdin.close(); p.wait()
print(dir.name,count,skip,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
