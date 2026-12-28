# Reproduction appendix for the RTX 3080 replay

The listings below preserve the local launch and verification code as text. The CUDA kernels come from the pinned checkout. No study file was edited. All command paths use Bash.

## Checkout and environment

The original run wrote its receipts to `$S/gpu_strike1_kernels64`. For a repeat, the commands below use a new output directory under the temporary root to protect those receipts. They assume the original two local CPU inputs still exist. From the CPU study, the code uses the PR snapshot, saved inputs, `work/rounding.py` and `work/replay.txt`. It reads only the decimal table from `dory_lut4.py` as text.

```bash
set -euo pipefail
export OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4 PYTHONDONTWRITEBYTECODE=1
export GIT_TERMINAL_PROMPT=0
export P="$HOME/Projects/expedition" T="$HOME/.cache/aletheia-snaps/gpu_kernels64"
export S="$P/scratch/sprint_dec24" B=studies/rne-free-alphabet-classification
export W="$T/repo/$B" D="$S/orda_aska_wave_dec27" R="$T/repeat"
mkdir -m700 "$T"
cd "$T"
mkdir "$R"
timeout 150 git -c pack.threads=4 clone --no-checkout --single-branch --branch main --depth=1 https://github.com/Moissanite-Labs/kernels.git repo
cd repo
timeout 120 git -c pack.threads=4 fetch --depth=2 origin pull/64/head:pr-64
timeout 45 git switch pr-64
git log -1 --format=fuller
git rev-parse HEAD^ origin/main
git diff --stat HEAD^ HEAD
test "$(git rev-parse HEAD)" = 9069d29637770f472ac5eb86444209176ffd596b
test "$(git rev-parse origin/main)" = 869165e3929d94d318874d14a32ada1147cf18b0
cd "$W"
sha256sum -c SHA256SUMS | tee "$R/manifest.txt"
timeout 180 python3 -I -B src/verify_k2_rne_alphabets.py > "$T/verify.json"
cp "$T/verify.json" "$R/pr_verifier.json"
cd "$T"
```

The two revision tests pin the observed head and base. If either ref moves, the original diff remains the pinned commit against its first parent.

## Rebuild and comparison commands

The extraction step writes only the nine named listings into a fresh temporary directory. All CUDA builds, disassemblies and launches below use the guard. The run wrapper records one wall time per process including guard overhead, plus separate launch through synchronization times. Each input suite runs in a separate process per build and repetition. Each process launches add first and FMA second.

```bash
python3 -I -B - "$S/gpu_strike1_kernels64/REPLAY_METHOD.md" <<'EXTRACT'
import hashlib, pathlib, re, sys
doc=pathlib.Path(sys.argv[1]).read_text()
for name in ('inventory.py','launcher.cu','build.sh','sass.py','inputs.py','run.py','check.py','crosscheck.py','archive.py'):
    chunk=doc.split('## '+name+'\n\n',1)[1]
    digest=chunk.split('`')[1]
    body=chunk.split('\n',3)[3].split('\n```',1)[0]+'\n'
    assert hashlib.sha256(body.encode()).hexdigest()==digest
    with open(name,'x') as f: f.write(body)
EXTRACT
guard_kernels64() {
  python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$@"
}
guard_kernels64 bash -ec 'nvidia-smi; nvidia-smi --query-gpu=name,driver_version,compute_cap,memory.total,memory.used,utilization.gpu --format=csv; nvcc --version; command -v nvcc cuobjdump; gcc --version; python3 --version; echo OMP_NUM_THREADS=$OMP_NUM_THREADS; echo CUDA_VISIBLE_DEVICES=${CUDA_VISIBLE_DEVICES-unset}; echo NVCC_PREPEND_FLAGS=${NVCC_PREPEND_FLAGS-unset}; echo NVCC_APPEND_FLAGS=${NVCC_APPEND_FLAGS-unset}'
timeout 40 python3 -I -B inventory.py
timeout 900 bash build.sh 2>&1 | tee "$R/build.txt"
timeout 20 python3 -I -B sass.py > "$R/instructions.json"
timeout 60 python3 -I -B inputs.py
python3 -I -B run.py 2>&1 | tee "$R/runs.txt"
guard_kernels64 nvidia-smi --query-gpu=memory.used,utilization.gpu --format=csv,noheader
timeout 180 python3 -I -B check.py | tee "$R/comparison.txt"
timeout 120 python3 -I -B crosscheck.py | tee "$R/prior_cpu.txt"
timeout 45 python3 -I -B archive.py
(cd "$W" && sha256sum -c --strict SHA256SUMS) | cmp - "$R/manifest.txt"
git -C "$T/repo" status --porcelain
```

The original run saved the JSON, logs and these listings outside the checkout before removal. For a repeat, `$T/repeat` is temporary too. The full hex result digest is reproducible from the concatenated blocks in `output_words.json`. Process timings and executable file hashes may vary.

## inventory.py

SHA-256 `f1a6b7e32293f987d8a639c422c0de4472210272849b8699c84da3176ac3f264`

```python
import json, os, pathlib, subprocess, re, hashlib, ast
root=pathlib.Path('repo')
here=pathlib.Path(os.environ['W'])
raw=json.loads((pathlib.Path(os.environ['D'])/'pr_raw/kernels_64.json').read_bytes())
def git(*args):
    return subprocess.check_output(['git','-C',root,*args],text=True,timeout=20).strip()
assert git('rev-parse','HEAD')==raw['commits'][-1]['oid']
assert git('rev-parse','HEAD^')==git('rev-parse','origin/main')
changed=git('diff','--name-status','origin/main...HEAD').splitlines()
assert sorted(changed)==sorted('A\t'+r['path'] for r in raw['files'])
assert not git('status','--porcelain')
rows=[]
for rec in raw['files']:
    file=root/rec['path']
    path=str(file.resolve().relative_to(here))
    data=file.read_bytes()
    txt=data.decode()
    assert txt.count('\n')==rec['additions'] and rec['deletions']==0
    row=dict(file=path,bytes=len(data),sha256=hashlib.sha256(data).hexdigest(),lines=rec['additions'])
    if path.endswith('.lean'):
        row.update(imports=re.findall(r'^import (.*)',txt,re.M),
                   theorem_count=len(re.findall(r'^(?:private )?theorem ',txt,re.M)),
                   axiom_prints=txt.count('#print axioms '))
    if path.endswith('.py'):
        tree=ast.parse(txt)
        row.update(functions=[node.name for node in tree.body if isinstance(node,(ast.FunctionDef,ast.ClassDef))])
    if path.endswith('.json'):
        row.update(keys=list(json.loads(txt)))
    if path.endswith('.md'):
        row.update(headings=re.findall(r'^##? (.*)',txt,re.M))
    if path.endswith(('.cu','.metal','.mm')):
        row.update(kernels=re.findall(r'(?:__global__|kernel) void (\w+)',txt))
    if re.search(r'gaussian|lut4|sign[-_ ]split',txt,re.I):
        print('LUT or split reference',path)
    rows.append(row)
assert len(rows)==59
assert [r['file'] for r in rows if r['file'].endswith(('.cu','.cuh'))]==['hardware/serial.cu']
print('Added paths, line counts, and head match local PR record:',len(rows))
out=dict(head=git('rev-parse','HEAD'),base=git('rev-parse','HEAD^'),study=os.environ['B'],files=rows)
(pathlib.Path(os.environ['R'])/'files.json').write_text(json.dumps(out,indent=2)+'\n')
```

## launcher.cu

SHA-256 `74658052d186bc94a3c4f386460437200c003051d8f49f7321ae9489c5a59555`

```cpp
#include <cuda_runtime.h>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
extern "C" __global__ void serial32_add(const int*, const unsigned*, unsigned*);
extern "C" __global__ void serial32_fma(const int*, const unsigned*, unsigned*);
#define CHECK(call) do { cudaError_t err = (call); if(err!=cudaSuccess){ \
  std::fprintf(stderr,"%s: %s\n", #call, cudaGetErrorString(err)); std::exit(1); } } while(0)
using Clock = std::chrono::steady_clock;
static_assert(sizeof(int)==4 && sizeof(unsigned)==4);
int main(int argc, char** argv) {
  if(argc!=3 || !std::getenv("ALETHEIA_RESOURCE_GUARD_ACTIVE") ||
     std::strcmp(std::getenv("ALETHEIA_RESOURCE_GUARD_ACTIVE"), "1")!=0) return 2;
  const int tiles=std::atoi(argv[1]);
  if(tiles<1 || tiles>65535) return 3;
  size_t n=32u*tiles, bytes=n*4;
  std::vector<int> terms(n);
  std::vector<unsigned> seeds(n), host(n);
  FILE *file=std::fopen(argv[2],"rb");
  if(!file || std::fread(terms.data(),4,n,file)!=n || std::fread(seeds.data(),4,n,file)!=n ||
     std::fgetc(file)!=EOF || std::ferror(file) || std::fclose(file)) return 4;
  CHECK(cudaSetDevice(0));
  cudaDeviceProp prop{};
  int driver=0, rt=0;
  CHECK(cudaGetDeviceProperties(&prop,0));
  CHECK(cudaDriverGetVersion(&driver));
  CHECK(cudaRuntimeGetVersion(&rt));
  if(prop.major!=8 || prop.minor!=6 || prop.warpSize!=32 ||
     std::strcmp(prop.name,"NVIDIA GeForce RTX 3080 Laptop GPU")) return 5;
  std::fprintf(stderr,"device=%s cc=%d.%d warp=%d driver_api=%d runtime=%d tiles=%d\n",
    prop.name,prop.major,prop.minor,prop.warpSize,driver,rt,tiles);
  int *t=nullptr;
  unsigned *s=nullptr, *out=nullptr;
  CHECK(cudaMalloc(&t,bytes));
  CHECK(cudaMalloc(&s,bytes));
  CHECK(cudaMalloc(&out,bytes));
  CHECK(cudaMemcpy(t,terms.data(),bytes,cudaMemcpyHostToDevice));
  CHECK(cudaMemcpy(s,seeds.data(),bytes,cudaMemcpyHostToDevice));
  for(int arm=0;arm<2;++arm) {
    cudaFuncAttributes a{};
    if(arm==0) CHECK(cudaFuncGetAttributes(&a,serial32_add));
    else CHECK(cudaFuncGetAttributes(&a,serial32_fma));
    if(a.binaryVersion!=86) return 6;
    CHECK(cudaMemset(out,0xff,bytes));
    CHECK(cudaDeviceSynchronize());
    auto start=Clock::now();
    if(arm==0) serial32_add<<<tiles,32>>>(t,s,out);
    else serial32_fma<<<tiles,32>>>(t,s,out);
    CHECK(cudaGetLastError());
    CHECK(cudaDeviceSynchronize());
    auto wall=std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now()-start).count();
    CHECK(cudaMemcpy(host.data(),out,bytes,cudaMemcpyDeviceToHost));
    std::fprintf(stderr,"arm=%s binary=%d launch_sync_ns=%lld\n",arm?"fma":"add",a.binaryVersion,(long long)wall);
    if(std::fwrite(host.data(),4,n,stdout)!=n || std::fflush(stdout)) return 7;
  }
  CHECK(cudaFree(out));
  CHECK(cudaFree(s));
  CHECK(cudaFree(t));
  CHECK(cudaDeviceReset());
  return 0;
}
```

## build.sh

SHA-256 `e229796fff3218c5cfd9324d7f7c747100a3f42f6ec49a44f4d5ae8fdee27151`

```bash
set -euo pipefail
cd "$T"
export TMPDIR="$T" CUDA_CACHE_DISABLE=1
guard_kernels64() {
  python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$@"
}
for build in pr on default; do
  case $build in
    pr) flags=(-O2 -ftz=false -fmad=false -prec-div=true --gpu-architecture sm_86) ;;
    on) flags=(-O2 -ftz=false --fmad=true -prec-div=true -arch=sm_86) ;;
    default) flags=(-O2 -arch=sm_86) ;;
  esac
  printf 'build=%s time=%s\n' "$build" "$(date -u +%FT%TZ)"
  set -x
  guard_kernels64 nvcc "${flags[@]}" "$W/hardware/serial.cu" launcher.cu -o "$build"
  guard_kernels64 cuobjdump --dump-sass "$build" > "$build.sass"
  set +x
  sha256sum "$build" "$build.sass"
  grep -E 'arch =|Function :|FADD|FFMA|FMUL|SHFL' "$build.sass" | sed -E 's/^[[:space:]]+\/\*[^*]+\*\/[[:space:]]+([A-Z.]+).*/\1/' | uniq -c | head -15 || :
done
```

## sass.py

SHA-256 `a0c985f8f08d49ad434495da35d5913ee77325ed528513ef29655788061627e8`

```python
import hashlib, re, json, os, collections
from pathlib import Path
def sha(b): return hashlib.sha256(b).hexdigest()
assert __debug__
out={}
for build in ['pr','on','default']:
    text=Path(build+'.sass').read_bytes()
    assert set(re.findall(rb'^arch = (\w+)',text,re.M))=={b'sm_86'}
    kernels={}
    for block in text.decode().split('Function : ')[1:]:
        name=block.splitlines()[0]
        assert name not in kernels
        ops=re.findall(r'^\s*/\*[0-9a-f]+\*/\s+([^;]+);',block,re.M)
        counts=collections.Counter(s.split()[0] for s in ops)
        op='FADD' if name=='serial32_add' else 'FFMA'
        assert counts[op]==counts['SHFL.IDX']==32 and not counts['FMUL']
        assert not counts['FADD' if op=='FFMA' else 'FFMA']
        if op=='FFMA': assert all(', 1, ' in s for s in ops if s.startswith('FFMA'))
        kernels[name]=dict(counts=counts,op_lines_sha256=sha('\n'.join(ops).encode()),
                           sample=next(s.strip() for s in ops if s.startswith(op)))
    assert set(kernels)=={'serial32_add','serial32_fma'}
    out[build]=dict(binary_sha256=sha(Path(build).read_bytes()),cuobjdump_sha256=sha(text),
                without_ptxasOptions=sha(re.sub(rb'^ptxasOptions = .*$',b'',text,flags=re.M)),kernels=kernels)
assert len({v['without_ptxasOptions'] for v in out.values()})==1
print(json.dumps(out,indent=2))
```

## inputs.py

SHA-256 `70169f7fe6fbdc538157a859e6c20c34c09b1572e6a578fa4ed023d19f7d3053`

```python
from pathlib import Path
from fractions import Fraction
from itertools import product
from hashlib import sha256
import array, json, math, os, re, sys
assert __debug__ and sys.byteorder=='little' and array.array('I').itemsize==array.array('i').itemsize==4
W=Path(os.environ['W'])
D=Path(os.environ['D'])
R=Path(os.environ['R'])
B=1<<24
def sha(data): return sha256(data).hexdigest()
def save(path,payload): Path(path).write_text(json.dumps(payload,indent=2)+'\n')
raw=(W/'data/k2_m1max_fp32_witness.json').read_bytes()
assert sha(raw)=='e5248b864745d560890dc554b9e3a1d76d968e8fec7b22046510d4839298e900'
witness=json.loads(raw)
classification=json.loads((W/'data/k2_classification.json').read_bytes())
def bits(n):
    # This entire test lives in the three binades starting at 2^23, 2^24 and 2^25.
    assert B//2<=n<4*B
    if n<B: return 0x4b800000+(n-B)
    if n<2*B:
        assert n%2==0
        return 0x4b800000+(n-B)//2
    assert n%4==0
    return 0x4c000000+(n-2*B)//4
def window(a,b):
    n=max(sum(abs(t)+1 for t in word) for word in (a,b))
    assert 4*n<=B and 2*n+3<B
    return [B+x for x in range(-n,n+4) if x<=0 or x%2==0]
# Each job has a name, one ordered sequence, and one vector of starts.
case=[]
for p in witness['pairs']:
    s=p['seeds']
    assert ''.join('%08x'%bits(x) for x in s)==p['seed_bits']
    assert sum(p['left'])==sum(p['right'])
    for label,w in [('left',p['left']),('right',p['right']),('sum_first',[sum(p['left'])])]:
        case.append((p['name']+'/'+label,w,s))
assert len(case)==48 and sum(len(s) for _,_,s in case)==1200
for pidx,p in enumerate(witness['word_panels']):
    assert p['length']==10
    for code,word in enumerate(product(p['letters'],repeat=10)):
        case.append(('panel%d/%04d'%(pidx,code),list(word),p['seeds']))
extra=[]
for direction in ('up','down'):
    for index,item in enumerate(classification[direction]['minimal_obstructions']):
        a,b=item['left'],item['right']
        s=window(a,b)
        extra.extend([(f'{direction}/{index}/left',a,s),(f'{direction}/{index}/right',b,s)])
assert len(extra)==2*(549+175)
lut=Path(os.environ['S'])/'dory2_4b_lut4_rtx3080/dory_lut4.py'
levels=[Fraction(t) for t in re.search(r'GAUSSIAN = \(([^)]*)\)',lut.read_text()).group(1).split(',')]
scale=math.lcm(*(v.denominator for v in levels))
nums=[int(v*scale) for v in levels if v>0]
assert scale==4096 and levels==[-v for v in reversed(levels)] and 0 not in levels
assert nums==[526,1589,2690,3860,5144,6628,8472,11192]
prior=(D/'work/replay.txt').read_text()
for sign in [1,-1]:
    a,b=[sign*v for v in nums if v%4==0][:2]
    assert f'commuting pair {a} {b}\n' in prior
    s=window([a,b],[b,a])
    assert len(s)==13511
    extra.extend([(f'gaussian/{sign}/ab',[a,b],s),(f'gaussian/{sign}/ba',[b,a],s)])
assert '[3, -3] [-3, 3] first nonnegative difference (2, 0, 2)' in prior
extra.extend([('mixed/positive_first',[3,-3],[B+2]),('mixed/negative_first',[-3,3],[B+2]),
              ('mixed/sum_first',[0],[B+2])])
suites={'witness':case,'extra':extra}
def pack(jobs):
    terms=array.array('i')
    seeds=array.array('I')
    for name,word,s in jobs:
        assert 0<len(word)<=32 and s and max(map(abs,word))<B
        for j in range(0,len(s),32):
            terms.extend(word+[0]*(32-len(word)))
            v=list(map(bits,s[j:j+32]))
            seeds.extend(v+[v[-1]]*(32-len(v)))
    assert len(terms)==len(seeds) and len(seeds)%32==0
    return terms.tobytes()+seeds.tobytes()
if __name__=='__main__':
    layout={}
    for key,jobs in suites.items():
        data=pack(jobs)
        Path(key+'.in').write_bytes(data)
        layout[key]=dict(jobs=len(jobs),tiles=len(data)//256,words=sum(len(s) for _,_,s in jobs),
                         bytes=len(data),sha256=sha(data))
    assert layout['witness']['tiles']==11333 and layout['witness']['words']==245936
    print(layout)
    save('layout.json',layout)
```

## run.py

SHA-256 `bd715b7edae3f1c82379496cf6ffb44b3cb19cd1ff7e2f8acde0cc1391090bae`

```python
from pathlib import Path
from time import perf_counter_ns
from datetime import datetime, timezone
from hashlib import sha256
import json, os, re, subprocess, shlex
assert __debug__ and os.environ['OMP_NUM_THREADS']=='4'
os.environ.update(TMPDIR=os.getcwd(),CUDA_CACHE_DISABLE='1',CUDA_DISABLE_PTX_JIT='1')
prefix=['python3','-I','-B',str(Path.home()/'Projects/expedition/scripts/host_resource_guard.py'),
        '--exec','--min-mem-gib','12','--require-gpu-idle','--timeout-seconds','900','--']
layout=json.loads(Path('layout.json').read_text())
outdir=Path(os.environ['R'])
log=[]
for key,config in layout.items():
    data=Path(key+'.in').read_bytes()
    assert sha256(data).hexdigest()==config['sha256']
    for build in ('pr','on','default'):
        for repeat in (1,2,3):
            path=Path(f'{key}.{build}.{repeat}.out')
            cmd=prefix+['./'+build,str(config['tiles']),key+'.in']
            utc=datetime.now(timezone.utc).isoformat()
            print(utc,shlex.join(cmd),'>',path,flush=True)
            with path.open('xb') as out:
                start=perf_counter_ns()
                p=subprocess.run(cmd,stdout=out,stderr=subprocess.PIPE,text=True,timeout=960)
                wall=perf_counter_ns()-start
            print(p.stderr,'guarded_wall_ns=',wall,'exit=',p.returncode,flush=True)
            p.check_returncode()
            assert path.stat().st_size==config['bytes']
            assert f'cc=8.6 warp=32' in p.stderr
            times={a:int(t) for a,t in re.findall(r'arm=(\w+) binary=86 launch_sync_ns=(\d+)',p.stderr)}
            assert list(times)==['add','fma']
            log.append(dict(suite=key,build=build,run=repeat,start_utc=utc,argv=cmd,path=str(path),
                   exit_code=p.returncode,guarded_wall_ns=wall,launch_sync_ns=times,log=p.stderr.splitlines(),
                   both_arms_padded_sha256=sha256(path.read_bytes()).hexdigest()))
            (outdir/'runs.json').write_text(json.dumps(log,indent=2)+'\n')
```

## check.py

SHA-256 `7bf3bef60b1619e75bdffd36047e83fafdd02c8a8879cbc1d0166dc66fd37371`

```python
import runpy
from functools import cache
import zlib, struct
from collections import Counter
# Input construction and the independent calculation use no functions from the PR.
globals().update({k:v for k,v in runpy.run_path('inputs.py').items() if not k.startswith('_')})
@cache
def rounded(n):
    assert B//2<=n<4*B
    unit=1 if n<B else (2 if n<2*B else 4)
    return unit*round(Fraction(n,unit))
def oracle(word,seed):
    assert rounded(seed)==seed
    for term in word:
        seed=rounded(seed+term)
    return bits(seed)
def le(words): return array.array('I',words).tobytes()
def wirehex(buf):
    u=array.array('I',buf)
    u.byteswap()
    return u.tobytes().hex()
def hexle(s):
    u=array.array('I',bytes.fromhex(s))
    u.byteswap()
    return u.tobytes()
def dig(buf):
    return dict(words=len(buf)//4,sha256_le=sha(buf),crc32_le='%08x'%zlib.crc32(buf),
                sha256_hex=sha(wirehex(buf).encode('ascii')))
def diff(label,actual,expected,jobs):
    assert len(actual)==len(expected),label
    if actual!=expected:
        idx=next(i for i,(a,b) in enumerate(zip(array.array('I',actual),array.array('I',expected))) if a!=b)
        j=idx
        for name,w,s in jobs:
            if j<len(s):
                a,b=(struct.unpack_from('<I',t,idx*4)[0] for t in (actual,expected))
                raise ValueError(dict(source=label,index=idx,job=name,terms=w,seed_index=j,seed=s[j],
                                      seed_bits='%08x'%bits(s[j]),actual='%08x'%a,expected='%08x'%b,ulps=abs(a-b)))
            j-=len(s)
    return dict(raw_words=len(actual)//4,differing_words=0,differing_bits=0)
def split(buf,jobs,padded=False):
    rows=[]
    at=0
    for name,w,s in jobs:
        n=4*len(s)
        span=((n+127)//128*128) if padded else n
        row=buf[at:at+n]
        assert len(row)==n
        if span>n:
            assert buf[at+n:at+span]==row[-4:]*((span-n)//4),name
        rows.append(row)
        at+=span
    assert at==len(buf)
    return rows
def independent(jobs):
    return le(oracle(w,x) for _,w,seeds in jobs for x in seeds)
exact={k:independent(jobs) for k,jobs in suites.items()}
print('Fraction reference', {k:dig(t) for k,t in exact.items()},flush=True)
pr=runpy.run_path(str(W/'src/verify_k2_rne_alphabets.py'))
ref=pr['oracle_reference']()
peer=pr['validate_hardware'](witness,ref)
roles=('left','right','sum_first')
arms=pr['ARMS']
pr_hex=''.join(p['words'][side] for p in ref['pairs'] for side in roles)
pr_hex+=''.join(row for p in ref['panels'] for row in p['rows'])
pr_raw=hexle(pr_hex)
pr_extra=le(pr['accumulate'](w,pr['encode'](x)) for _,w,s in extra for x in s)
pr_outputs={'witness':pr_raw,'extra':pr_extra}
for k in suites:
    diff(k+' independent vs PR',exact[k],pr_outputs[k],suites[k])
peer_raw={}
for arm in arms:
    h=''.join(p[arm][side] for p in witness['pairs'] for side in roles)
    if arm in arms[:2]:
        h+=''.join(row for p in witness['word_panels'] for row in p[arm])
    peer_raw[arm]=hexle(h)
    assert len(peer_raw[arm])==4*(245936 if arm in arms[:2] else 1200)
def panels(rows):
    out=[]
    for i,p in enumerate(witness['word_panels']):
        block=rows[48+i*1024:48+(i+1)*1024]
        seed=p['seeds']
        assert len(block)==1024 and all(len(row)==4*len(seed) for row in block)
        d=dig(b''.join(block))
        count=len(set(block))
        sub=len({b''.join(row[4*j:4*j+4] for j,x in enumerate(seed) if x%4==0) for row in block})
        assert sub==ref['panels'][i]['distinct_step_4']
        assert count==ref['panels'][i]['distinct']
        assert d['sha256_hex']==ref['panels'][i]['sha256']
        for a in arms:
            assert p['sha256'][a]==d['sha256_hex'] and p['distinct_rows'][a]==count,(i,a)
        out.append(dict(panel=i,letters=p['letters'],seeds=len(seed),distinct=count,divisible_by_four=sub,
                        **d,peer_sha256=p['sha256']))
    return out
def obstructions(rows):
    summary={}
    for prefix in ['up','down','gaussian/1','gaussian/-1']:
        ids=[i for i,(name,w,s) in enumerate(extra) if name.startswith(prefix+'/')]
        assert len(ids)%2==0 and ids==list(range(ids[0],ids[-1]+1))
        for a,b in zip(ids[0::2],ids[1::2]):
            assert extra[a][1]!=extra[b][1] and extra[a][2]==extra[b][2] and rows[a]==rows[b],extra[a][0]
        part=b''.join(rows[i] for i in ids)
        item=dict(equal_word_pairs=len(ids)//2,seed_comparisons=len(part)//8,order_mismatches=0,**dig(part))
        if prefix.startswith('gaussian'):
            a,b=ids
            s=extra[a][2]
            item.update(letters=extra[a][1],offset_range=[s[0]-B,s[-1]-B],each_order=dig(rows[a]),
                        at_offset_2=wirehex(rows[a][4*s.index(B+2):4*s.index(B+2)+4]))
        summary[prefix]=item
    mixed=[wirehex(r) for r in rows[-3:]]
    assert mixed==['4b800000','4b800001','4b800001']
    summary['mixed']={name:val for (name,w,s),val in zip(extra[-3:],mixed)}
    return summary
layout=json.loads(Path('layout.json').read_bytes())
logs=json.loads((R/'runs.json').read_bytes())
assert len(logs)==18 and {(l['suite'],l['build'],l['run']) for l in logs}==set(product(suites,('pr','on','default'),(1,2,3)))
report=dict(head=json.loads((R/'files.json').read_bytes())['head'],peer_file_sha256=sha(raw),
    layout=layout,independent={k:dig(t) for k,t in exact.items()},pr_oracle={k:dig(t) for k,t in pr_outputs.items()},
    peer_raw={a:dig(t) for a,t in peer_raw.items()},peer_verification=peer,
    lut=dict(magnitudes=nums,denominator=scale,literal_source_sha256=sha(lut.read_bytes()),
             previous_cpu_check_sha256=sha((D/'work/rounding.py').read_bytes()),
             previous_cpu_log_sha256=sha((D/'work/replay.txt').read_bytes())),
    measurements=[])
baseline={}
for k,jobs in suites.items():
    packed=Path(k+'.in').read_bytes()
    assert sha(packed)==layout[k]['sha256'] and packed==pack(jobs)
    for log in logs:
        if log['suite']!=k: continue
        stream=Path(log['path']).read_bytes()
        assert log['exit_code']==0 and len(stream)==layout[k]['bytes']
        assert sha(stream)==log['both_arms_padded_sha256']
        half=len(stream)//2
        for i,arm in enumerate(['add','fma']):
            label=f"{log['path']}/{arm}"
            buf=stream[i*half:(i+1)*half]
            rows=split(buf,jobs,True)
            got=b''.join(rows)
            assert len(got)==4*layout[k]['words']
            checks={name:diff(label+' vs '+name,got,target,jobs) for name,target in
                    [('Fraction',exact[k]),('PR',pr_outputs[k]),('first_GPU',baseline.setdefault(k,got))]}
            result=dict(suite=k,build=log['build'],run=log['run'],arm=arm,**dig(got),checks=checks,
                        padded_sha256_le=sha(buf),launch_sync_ns=log['launch_sync_ns'][arm])
            if k=='witness':
                for a,data in peer_raw.items():
                    checks[a]=diff(label+' vs '+a,got[:len(data)],data,jobs)
                panel_rows=panels(rows)
                result.update(panel_digest_matches=28,panel_count_matches=28,
                              panel_sha256_hex=[p['sha256_hex'] for p in panel_rows])
                assert panel_rows==report.setdefault('panels',panel_rows)
                assert dig(got[:4800])==report.setdefault('pairs',dig(got[:4800]))
                if 'paired_controls' not in report:
                    offsets=[0]
                    for row in rows[:48]: offsets.append(offsets[-1]+len(row)//4)
                    report['paired_controls']=[dict(name=p['name'],first_index=offsets[3*j],
                        starts=len(p['seeds']),left_first=wirehex(rows[3*j][:4]),right_first=wirehex(rows[3*j+1][:4]),
                        sum_first_first=wirehex(rows[3*j+2][:4]),**dig(b''.join(rows[3*j:3*j+3])))
                        for j,p in enumerate(witness['pairs'])]
            else:
                ext=obstructions(rows)
                assert ext==report.setdefault('extra',ext)
            report['measurements'].append(result)
assert len(report['measurements'])==36
for k in suites:
    print(k,'GPU output',dig(baseline[k]),'PASS 18/18')
print('extra',report['extra'])
print('panels',[(p['letters'],p['distinct'],p['divisible_by_four']) for p in report['panels']])
save(R/'metrics.json',report)
```

## crosscheck.py

SHA-256 `becb696c2d38fc6ef8e24e4c52aa88eb0570be19cfe296a3979e87ca05983ea7`

```python
import runpy, json, os, hashlib, struct
from pathlib import Path
D=Path(os.environ['D'])/'work'
W=Path(os.environ['W'])
assert __debug__
for file in (D/'src').glob('kernels_*'):
    matches=list(W.rglob(file.name.removeprefix('kernels_')))
    assert len(matches)==1 and file.read_bytes()==matches[0].read_bytes(),file.name
    print('Same as PR:',file.name)
old=runpy.run_path(str(D/'rounding.py'))
def padded(row):
    values=[struct.pack('<I',int(row[i:i+8],16)) for i in range(0,len(row),8)]
    return b''.join(values)+values[-1]*(-len(values)%32)
peer=old['data']('m1max_fp32_witness')
recorded={}
for role in ('arm64_scalar_fadd','apple7_metal_add'):
    recorded[role]=b''.join(padded(p[role][k]) for p in peer['pairs'] for k in ('left','right','sum_first'))
    recorded[role]+=b''.join(padded(r) for p in peer['word_panels'] for r in p[role])
assert recorded['arm64_scalar_fadd']==recorded['apple7_metal_add']
def previous(a,b):
    offsets=old['window'](a,b)
    def row(w):
        return padded(''.join(old['bits'](2**24+old['output'](w,x)) for x in offsets))
    return row(a)+row(b)
extras=b''.join(previous(c['left'],c['right']) for sign in ('up','down')
                for c in old['data']('classification')[sign]['minimal_obstructions'])
for sign in (1,-1):
    a,b=[sign*x for x in old['M'] if x%4==0][:2]
    extras+=previous([a,b],[b,a])
for word in ([3,-3],[-3,3],[0]):
    extras+=padded(old['bits'](2**24+old['output'](word,2)))
for label,buf in [('witness',recorded['arm64_scalar_fadd']),('extra',extras)]:
    files=list(Path().glob(label+'.*.out'))
    assert len(files)==9
    for file in files:
        assert file.read_bytes()==buf+buf,file
    print('Padded byte comparison PASS',label,'9 files x two kernels, bytes per kernel',len(buf),
          'sha256',hashlib.sha256(buf).hexdigest())
```

## archive.py

SHA-256 `325842f984c42c42e200d20d6747f0fa8f224d605be61ff7a9046ea065f79153`

```python
from pathlib import Path
import os, json, hashlib, struct, zlib
assert __debug__
R=Path(os.environ['R'])
metrics=json.loads((R/'metrics.json').read_text())
records=json.loads((R/'runs.json').read_text())
out={'head':metrics['head'],'encoding':'Lowercase eight-digit FP32 hex. Concatenate blocks without separators. No padding.',
     'source':'pr build, run 1, add. Matches both kernels in all nine processes per suite.'}
for key in ('witness','extra'):
    per_arm=128*metrics['layout'][key]['tiles']
    buf=Path(key+'.pr.1.out').read_bytes()[:per_arm]
    for rec in records:
        if rec['suite']==key: assert Path(rec['path']).read_bytes()==buf+buf
    if key=='witness':
        data=json.loads((Path(os.environ['W'])/'data/k2_m1max_fp32_witness.json').read_text())
        lengths=[len(p['seeds']) for p in data['pairs'] for _ in range(3)]
        lengths+=[len(p['seeds']) for p in data['word_panels'] for _ in range(1024)]
        order='Pairs left, right, sum_first then panels in witness order. Starts vary fastest.'
    else:
        data=json.loads((Path(os.environ['W'])/'data/k2_classification.json').read_text())
        lengths=[]
        for sign in ('up','down'):
            for pair in data[sign]['minimal_obstructions']:
                n=max(sum(1+abs(t) for t in pair[k]) for k in ('left','right'))
                lengths.extend([n+1+(n+3)//2]*2)
        lengths.extend([13511]*4+[1]*3)
        order='Up then down, minimal_obstructions left then right. Gaussian positive then negative, ab then ba. Mixed positive first, negative first, sum first.'
    at=0
    chunks=[]
    for n in lengths:
        chunks.append(buf[at:at+4*n])
        at+=128*((n+31)//32)
    assert at==len(buf)
    actual=b''.join(chunks)
    words=[f'{x:08x}' for x, in struct.iter_unpack('<I',actual)]
    hx=''.join(words)
    receipt=metrics['pr_oracle'][key]
    assert len(words)==receipt['words'] and hashlib.sha256(actual).hexdigest()==receipt['sha256_le']
    assert f'{zlib.crc32(actual):08x}'==receipt['crc32_le']
    assert hashlib.sha256(hx.encode()).hexdigest()==receipt['sha256_hex']
    out[key]=dict(order=order,**receipt,blocks_of_32=[hx[i:i+256] for i in range(0,len(hx),256)])
path=R/'output_words.json'
path.write_text(json.dumps(out,indent=2)+'\n')
assert json.loads(path.read_text())==out
print(path.name,path.stat().st_size,hashlib.sha256(path.read_bytes()).hexdigest())
```
