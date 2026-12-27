"""Offline source audit. Run with python3 -B audit.py here. No Lean processes."""
import os
os.environ["CUDA_VISIBLE_DEVICES"] = ""
import hashlib
import json
import re
import subprocess
from pathlib import Path
from collections import Counter, defaultdict
from graphlib import TopologicalSorter
from fractions import Fraction

HERE = Path(__file__).resolve().parent
os.chdir(HERE)
os.environ.update(TMPDIR=str(HERE/".work"), GIT_OPTIONAL_LOCKS="0")
SRC = Path("src/lean")
PIN = "1927e00ddc59c199d6968d699b3ab8f20c5e8296"
RAW = Path("../raw")
def raw(name):
    return RAW / ("p828_" + name + ".json")
def data(name):
    return json.loads(raw(name).read_bytes())
def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()
def check(ok, context):
    if not ok:
        raise ValueError(context)
def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args], text=True).strip()
def tsv(file, header, rows):
    with open(file, "w", encoding="utf-8") as out:
        print(*header.split(), sep="\t", file=out)
        for row in rows:
            print(*row, sep="\t", file=out)

def inputs():
    r, t, m = map(data, ("record","source_tree","mechanical-report"))
    v = r["verification"]
    check(r["id"]=="PALOMAR-2026-12-25-000167" and r["version"]==1, "record")
    check(PIN==r["source"]["commit"]==m["source"]["commit"]==t["sha"]==git("src","rev-parse","HEAD"), "pin")
    check(not t["truncated"] and not git("src","status","--porcelain"), "source status")
    full = {s.split("\t")[1]:s.split("\t")[0].split() for s in git("src","ls-tree","-r","-t","HEAD").splitlines()}
    check(full=={a["path"]:[a["mode"],a["type"],a["sha"]] for a in t["tree"]}, "archive inventory")
    blobs=[a for a in t["tree"] if a["type"]=="blob"]
    for a in blobs:
        b=(Path("src")/a["path"]).read_bytes()
        check(len(b)==a["size"] and hashlib.sha1(b"blob %d\0"%len(b)+b).hexdigest()==a["sha"],a["path"])
    check(sum(a["size"] for a in blobs)==m["source"]["bytes"],"bytes")
    for key in ["challenge","solution","comparator","lakefile","lake_manifest","formalization"]:
        f=Path("src")/m[key]["path"]
        check(sha(f)==m[key]["sha256"],key)
    for key in ["challenge","solution"]:
        check(v[key+"_sha256"]==m[key]["sha256"],key)
    checks={"mechanical-report":v["mechanical_report_sha256"],"review":r["review"]["report"]["sha256"],
            "source-archive":r["preservation"]["receipt_sha256"]}
    for name, digest in checks.items():
        check(sha(raw(name))==digest,name)
    check(sha(Path("src/LICENSE"))==r["source"]["license"]["sha256"],"license")
    check(m["status"]=="pass" and not m["errors"] and not m["warnings"],"mechanical")
    check(m["workflow_url"]==v["workflow_url"] and m["toolchain_commit"]==v["toolchain_commit"],"workflow")
    check((SRC/"lean-toolchain").read_text().strip()==m["lean_toolchain"]=="leanprover/lean4:v4.36.0","version")
    check(v["tool_digests"]==m["tool_digests"],"tools")
    check(hashlib.sha256(m["protected_config"].encode()).hexdigest()==v["protected_config_sha256"],"protected")
    cfg=json.loads((SRC/"comparator.json").read_bytes())
    actual=json.loads(m["protected_config"])
    names=["mandelbrot_locallyConnected","mandelbrot_locallyConnected_metric"]
    for c in [actual,cfg,m["comparator"],r["formalization"]]:
        check(c["theorem_names"]==names and not c.get("definition_names"),"targets")
        check(c["permitted_axioms"]==["propext","Quot.sound","Classical.choice"],"axioms")
    check({a["name"]: (a["status"],a["exit_code"]) for a in m["kernel_attempts"]}==
          {k:("accepted",0) for k in ["nanoda","con-ron"]},"attempts")
    check(m["challenge"]["direct_imports"]==["Mathlib"] and not m["challenge"]["untrusted_sources"],"baseline")
    for name in names:
        pattern=r"^theorem "+name+r"\s.*?(?= :=)"
        headers=[re.findall(pattern, (SRC/f).read_text(),re.M|re.S) for f in ("Challenge.lean","Solution.lean")]
        check(len(headers[0])==1 and headers[0]==headers[1],name)
    p={d["name"]:d["rev"] for d in json.loads((SRC/"lake-manifest.json").read_bytes())["packages"]}
    check(p=={a["name"]:a["revision"] for a in r["formalization"]["project_dependencies"]},"pins")
    for name in ["mathlib","TauCeti"]:
        repo="deps/"+name
        check(git(repo,"rev-parse","HEAD")==p[name] and not git(repo,"status","--porcelain"),repo)
    papers=[]
    for number in [25506929,25506930,25506943,25506946]:
        z=data("zenodo_"+str(number))
        for a in z["files"]:
            f=RAW/("p828_"+a["key"])
            check("md5:"+hashlib.md5(f.read_bytes(),usedforsecurity=False).hexdigest()==a["checksum"],f)
            papers.append(a["key"])
    return dict(commit=PIN,tree=git("src","rev-parse","HEAD^{tree}"),blobs=len(blobs),registry=sha(raw("record")),
                reported_kernels=m["kernel_attempts"],report=checks["mechanical-report"],matched_pdfs=papers)

# Preserve newlines and code offsets, including nested /- ... -/ comments.
OPEN=re.compile(r'/-|--[^\n]*|"(?:[^"\\]|\\.)*"',re.S)
PAIR=re.compile(r'/-|-/')
def clean(s):
    pos=0
    out=[]
    while m:=OPEN.search(s,pos):
        out.append(s[pos:m.start()])
        pos=m.end()
        if m[0]=="/-":
            depth=1
            while depth:
                k=PAIR.search(s,pos)
                check(k,"comment")
                depth+=1 if k[0]=="/-" else -1
                pos=k.end()
        out.append(re.sub("[^\n]"," ",s[m.start():pos]))
    return "".join(out)+s[pos:]
IMPORT=re.compile(r'^\s*(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([\w.\'«»!?]+)\s*$')
DANGER=re.compile(r"(?<![\w'])((?:sorry|admit|sorryAx|axiom|axioms|opaque|implemented_by|extern|native_decide|nativeDecide|bv_decide|ofReduceBool|reduceBool|ofReduceNat|reduceNat|unsafe|partial|run_cmd|run_tac|elab|elab_rules|macro|macro_rules|syntax|initialize|builtin_initialize|addDecl|skipKernelTC|csimp|trustCompiler|exact\?|by\?|mkSorry|ofScientificUnsafe|irreducible_def|debug\.skipKernelTC|autoImplicit|Lean\.Elab|Lean\.Environment|propext|Quot\.sound|Classical\.choice))(?![\w'])")
CONTROL=re.compile(r"[\u202a-\u202e\u2066-\u2069\u200b-\u200f\ufeff\x00]")
COMMAND=re.compile(r"^(?:@\[.*?\]\s*)*(?:(?:private|protected|noncomputable|public|local|scoped|unsafe|partial|meta|nonrec)\s+)*(theorem|lemma|def|abbrev|instance|inductive|structure|class|opaque|axiom|irreducible_def|example)\b\s*([^\s:({\[]*)")
def module_path(m):
    base=m.split(".")[0]
    root={"MLC":SRC,"Solution":SRC,"Challenge":SRC,"Carleson":SRC/"ported",
          "NoWanderingDomains":SRC/"ported","TauCeti":Path("deps/TauCeti"),"Mathlib":Path("deps/mathlib")}.get(base)
    if root:
        return root/(m.replace(".","/").replace("«","").replace("»","")+".lean")
def inventory():
    graph={}
    paths={}
    sources={}
    flags=[]
    options=Counter()
    lines=Counter()
    todo=["Solution","Challenge"]
    while todo:
        m=todo.pop()
        if m in graph:
            continue
        path=module_path(m)
        paths[m]=path
        graph[m]=[]
        base=m.split(".")[0]
        if base=="Mathlib" or path is None:
            check(base in {"Mathlib","Aesop","Batteries","Lean","Std","Init","Qq"},m)
            if path:
                check(path.is_file(),path)
            continue
        s=path.read_text()
        rows=clean(s).splitlines()
        sources[m]=rows
        lines[base]+=len(rows)
        for i,rawline in enumerate(s.splitlines(),1):
            if CONTROL.search(rawline):
                flags.append((m,i,"unicode-control",repr(rawline)[:180]))
        for i,line in enumerate(rows,1):
            if imp:=IMPORT.fullmatch(line):
                graph[m].append((imp[1],i))
                todo.append(imp[1])
            elif re.search(r"^\s*(?:(?:public|meta|private)\s+)*import\b",line):
                raise ValueError((m,i,line))
            for hit in DANGER.findall(line):
                flags.append((m,i,hit,line.strip()[:210]))
            if opt:=re.match(r'\s*set_option\s+(\S+)',line):
                options[opt[1]]+=1
            if re.match(r".*\binstance\b.*\b(?:Bornology|MetricSpace|Norm|Dist|TopologicalSpace|LocallyConnectedSpace|PseudoMetricSpace|Pow|Add|OfNat|Membership)\b",line):
                flags.append((m,i,"instance-review",line.strip()[:210]))
    order=list(TopologicalSorter({k:[a for a,i in v] for k,v in graph.items()}).static_order())
    check(graph["Challenge"][0][0]=="Mathlib" and len(graph["Challenge"])==1,"imports")
    check(all("Challenge" not in dict(v) for v in graph.values()),"no challenge in solution")
    tsv("imports.tsv","module path lines line import",((m,paths[m] or "-",len(sources.get(m,[])),i,d)
        for m in order for d,i in graph[m] or [("-",0)]))
    tsv("review.tsv","module line token code",sorted(flags))
    info=dict(modules=dict(Counter(m.split(".")[0] for m in sources)),lines=dict(lines),
              boundary=dict(Counter(m.split(".")[0] for m in graph if m not in sources)),
              edges=sum(map(len,graph.values())),options=dict(options),hits=dict(Counter(f[2] for f in flags)),
              excluded_lean=sorted(str(p) for p in set(SRC.rglob("*.lean"))-set(paths.values())))
    return graph,order,sources,info
# This is a lexical index. It deliberately does not infer elaborated proof terms.
WORD=re.compile(r"[A-Za-z_\u0370-\u03ff\u1d00-\u1dff\u2100-\u214f][\w'₀-₉ₐ-ₜ!?]*(?:\.[\w'₀-₉ₐ-ₜ!?]+)*")
BLOCK=re.compile(r"^(?:(?:noncomputable|public|private|meta|protected|@\[[^\]]+\])\s+)*(namespace|section|end|open|variable|include|omit|attribute|set_option|notation|universe|scoped|local notation|infix|prefix|postfix|export|mutual)\b\s*(.*)")
def declarations(rows):
    ns,acc,opened=[],[],[]
    for i,line in enumerate(rows,1):
        if line.startswith(" ") or not line:
            continue
        if k:=BLOCK.match(line):
            kind,arg=k.groups()
            arg=arg.split()[0] if arg.strip() else ""
            if kind in ["namespace","section"]:
                ns.append((arg if kind=="namespace" else "",len(opened)))
            elif kind=="end" and ns:
                _,n=ns.pop()
                del opened[n:]
            elif kind=="open" and "scoped " not in line:
                opened.extend(re.findall(r"\b[A-Z][\w.']*",line.split("(")[0]))
            if acc and not acc[-1][1]:
                acc[-1][1]=i-1
        if k:=COMMAND.match(line):
            if acc and not acc[-1][1]:
                acc[-1][1]=i-1
            kind,name=k.groups()
            name=name or f"<{kind}@{i}>"
            prefix=".".join(n for n,_ in ns if n)
            full=(prefix+"."+name if prefix and not name.startswith("_root_.") else name).removeprefix("_root_.")
            acc.append([i,0,kind,full,prefix,tuple(opened),name])
    if acc and not acc[-1][1]:
        acc[-1][1]=len(rows)
    return acc

def lookup():
    # Index Mathlib declarations by literal basename. Generated names need separate inspection.
    base=Path("deps/mathlib")
    ml=defaultdict(list)
    for f in sorted((base/"Mathlib").rglob("*.lean")):
        for i,line in enumerate(clean(f.read_text()).splitlines(),1):
            if not line or line[0].isspace():
                continue
            k=COMMAND.match(line)
            if k and k[2] and k[1]!="example":
                ml[k[2].split(".")[-1]].append((str(f.relative_to(base)),i,k[2]))
    return ml

def spine(out,src,reach):
    # Hand-selected source edges. Confirm earlier declaration, import path and literal mention.
    def label(mod,ln):
        return f"{mod.removeprefix('MLC.')}:{ln}"
    byloc={label(m,a):j for j,(m,a,*_) in enumerate(out)}
    rows=[]
    errors=[]
    for line in Path("spine.txt").read_text().splitlines():
        u,*deps=line.split()
        for v in deps:
            if u not in byloc or v not in byloc:
                errors.append(("location",u,v))
                continue
            i,j=byloc[u],byloc[v]
            m,a,b,_,_,_,_,name=out[i]
            n,c,_,_,_,_,_,target=out[j]
            token=target.split(".")[-1]
            uses=[ln for ln in range(a,b+1) if re.search(r"(?<![\w'])"+re.escape(token)+r"(?![\w'])",src[m][ln-1])]
            if not uses or n not in reach[m] or j>=i:
                errors.append(("edge",u,name,v,target))
            rows.append((u,name,",".join(map(str,uses)),v,target))
    check(not errors,errors)
    tsv("spine.tsv","caller name use_lines target target_name",rows)
    return len(rows)

def index(graph, order, src):
    out=[]
    proof=Counter()
    byname=defaultdict(list)
    reach={}
    controls=[]
    for m in order:
        reach[m]={m}
        for d,_ in graph[m]:
            reach[m].update(reach[d])
        if m not in src or m=="Challenge":
            continue
        for a,b,k,full,prefix,opened,name in declarations(src[m]):
            end=b
            while end>a and not src[m][end-1].strip():
                end-=1
            body="\n".join(src[m][a-1:end])
            if k in {"theorem","lemma","example"} and not re.search(r":=|\bwhere\b|^\s*\|",body,re.M):
                controls.append((m,a,full))
            proof[k]+=1
            ident=len(out)
            out.append((m,a,end,k,full,prefix,opened,name))
            if not name.startswith("<"):
                byname[full.split(".")[-1]].append(ident)
    tsv("declarations.tsv","id module first last kind source_name namespace_guess",
        ((i,m,a,b,k,name,full) for i,(m,a,b,k,full,_,_,name) in enumerate(out)))
    count=spine(out,src,reach)
    ml=lookup()
    refs=Counter()
    adj=defaultdict(set)
    with open("references.tsv","w") as fp,open("mathlib.tsv","w") as lib:
        print("from_id\tuse_line\tspelling\tmatch\tto_ids",file=fp)
        print("from_id\tuse_line\tspelling\tmathlib_source",file=lib)
        for i,(m,a,b,k,full,ns,opens,name) in enumerate(out):
            used=set()
            for num in range(a,b+1):
                row=src[m][num-1]
                if num==a:
                    row=row[COMMAND.match(row).end():]
                for token in WORD.findall(row):
                    if token in used:
                        continue
                    used.add(token)
                    short=token.split(".")[-1]
                    if len(short)<3 and "." not in token:
                        continue
                    if short in {"theorem","lemma","def","by","end","exact","intro","simpa","have","obtain","apply","refine","fun","show","using","simp","with","from","only","case","set","let","where","this","false","true","rfl","calc","at","ring","left","right","use","congr","norm_num","all_goals","classical","induction","constructor","cases","change","first","next","suffices","decide"}:
                        continue
                    cand=[j for j in byname.get(short,()) if j<i and out[j][0] in reach[m]
                        and (m==out[j][0] or "private " not in src[out[j][0]][out[j][1]-1].split(out[j][3])[0])]
                    reason="suffix"
                    if cand:
                        tail=[j for j in cand if out[j][4]==token or out[j][4].endswith("."+token)]
                        if tail:
                            cand=tail
                            reason="qualified" if "." in token else "bare"
                            same=[j for j in cand if out[j][4] in (ns+"."+token,token)]
                            nearby=[j for j in cand if out[j][0]==m]
                            op=[j for j in cand if any(out[j][4].endswith("."+v+"."+token) or out[j][4]==v+"."+token for v in opens)]
                            if same:
                                cand,reason=same,"namespace"
                            elif nearby:
                                cand,reason=nearby,"file"
                            elif op:
                                cand,reason=op,"open"
                        elif "." not in token or len(short)<4 or len(cand)>5:
                            cand=[]
                    if cand and len(cand)<=12:
                        label=reason if len(cand)==1 else "ambiguous"
                        refs[label]+=1
                        print(i,num,token,label,",".join(map(str,cand)),sep="\t",file=fp)
                        if label not in ("ambiguous","suffix"):
                            adj[i].add(cand[0])
                    if len(short)>=5 and len(ml.get(short,()))==1:
                        path,ln,decl=ml[short][0]
                        refs["mathlib_basename"]+=1
                        print(i,num,token,f"{path}:{ln}",sep="\t",file=lib)
    roots={full:i for i,(m,_,_,_,full,_,_,_) in enumerate(out) if m=="Solution" or
        full in {"MLC.waveBd","MLC.Bus.dlfib_of_wave","MLC.mlc_unconditional","MLC.mlc_of_rigid","MLC.Wd.dlfib_of_middle"}}
    def walk(i):
        todo=[i]
        seen=set()
        while todo:
            j=todo.pop()
            if j in seen:
                continue
            seen.add(j)
            todo.extend(adj[j])
        return seen
    walks={name:walk(i) for name,i in roots.items()}
    for u,v in [("mandelbrot_locallyConnected_metric","mandelbrot_locallyConnected"),
                ("mandelbrot_locallyConnected","MLC.mlc_unconditional"),
                ("MLC.mlc_unconditional","MLC.waveBd"),("MLC.mlc_unconditional","MLC.Bus.dlfib_of_wave"),
                ("MLC.mlc_unconditional","MLC.mlc_of_rigid"),("MLC.Bus.dlfib_of_wave","MLC.Wd.dlfib_of_middle")]:
        check(roots[v] in walks[u],(u,v))
    return dict(spine_edges=count,kinds=proof,missing_body_marker=controls,mentions=refs,roots=roots,
                candidate_reach_including_root={key:len(t) for key,t in walks.items()})

def stress():
    # Counterexamples to weakenings only. Exact rational arithmetic.
    x=Fraction(0)
    values=[x]
    while x<=2:
        x=x*x+Fraction(5,16)
        values.append(x)
    check(values[:3]==[0,Fraction(5,16),Fraction(105,256)],"rational witness")
    for N in range(1,13):
        t=Fraction(1,4)+Fraction(1,2**(N+2)*N)
        x=Fraction(0)
        for _ in range(N):
            x=x*x+t
            check(x<Fraction(1,2),N)
    for q in range(2,1001):
        s=q*((4*q+4)//q)
        check(s%q==0 and s-q<3*q+5<=s<=4*q+4,q)
    for A in (Fraction(1,10**9),Fraction(1,100),Fraction(7),Fraction(10**9)):
        for delta in map(Fraction,("1/100","1","7/3","1000000")):
            lam=max(1,delta)+1
            d=min(Fraction(1,16),A/(6*lam+2))
            check(0<d<Fraction(1,8) and (A/d-1)/6>max(2,lam),"strict gain")
    check(DANGER.findall(clean('/- /- sorry -/ axiom -/ "admit"\n-- opaque\ntheorem t : True := by sorry\naxiom a : False\nopaque p : Prop\n@[implemented_by f] def h := by native_decide'))==["sorry","axiom","opaque","implemented_by","native_decide"],"scanner")
    return dict(first_gt_two_at_5_over_16=len(values)-1,prefix_tests=12,s0_tests=999,gain_tests=16)

if __name__=="__main__":
    info=inputs()
    info["controls"]=stress()
    graph,order,sources,scan=inventory()
    info["scan"]=scan
    info["lexical_index"]=index(graph,order,sources)
    Path("evidence.json").write_text(json.dumps(info,indent=2,sort_keys=True,ensure_ascii=False)+"\n")
    print(json.dumps(info["lexical_index"],indent=2,ensure_ascii=False))
