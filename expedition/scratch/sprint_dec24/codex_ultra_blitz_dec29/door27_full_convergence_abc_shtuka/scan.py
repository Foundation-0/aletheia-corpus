"""Local checkout and source index. Run from the Door 27 directory."""
from pathlib import Path
import csv,os,re,subprocess,collections,hashlib
root='[REDACTED_SECRET:unix_home_path]/Projects'
skip={'.lake','.git','node_modules','__pycache__','.venv','.mypy_cache','.tox','target','venv','.cache','.pytest_cache','.ruff_cache','.next','dist','build','site-packages'}
exts={'.lean','.md','.txt','.rst','.py','.tex','.bib','.toml','.jl','.rs','.ipynb','.csv','.tsv','.org','.json','.jsonl','.yaml','.yml','.sh','.typ','.html','.hs','.sage','.wl','.cpp','.ts','.js'}
pattern=re.compile(rb'abc[-_ ]?lean|alp[o\xc3].?ge[-_ ]?lean|lsernau|1337isnot1337.{0,12}(?:deob|alp)|Abc(?:Conjecture|Improved|Inequality|QTower|Hall)|\bHall.{0,6}(?:gap|Pillai)|Shtuka|chtouca|Jugendtraum|2612\.0205|constantterm/gln|Kempf.{0,4}Ness|ShtukaG2|Fano.{0,15}(?:rank|tensor)|octonion.{0,25}(?:rank|tensor)|BusemannPairing',re.I)
query=pattern.pattern.decode()
args=['rg','--threads','5','--no-unicode','-il0','-F','--glob-case-insensitive','--hidden','--no-ignore','-g','*{'+','.join(sorted(exts))+'}']
for x in sorted(skip|{Path.cwd().name}):args.extend(['-g','!**/'+x+'/**'])
needles=('abc-lean','abclean','abc lean','abc_lean','alpoge','alpöge','lsernau','1337isnot1337','abcconjecture','abcimproved','abcinequality','abcqtower','abchall','hallgap','hall gap','hall_gap','hall-gap','hallpillai','hall_pillai','hall-pillai','hall pillai','hall–pillai','shtuka','chtouca','jugendtraum','2612.0205','constantterm/gln','kempf','fano','octonion','busemannpairing')
for term in needles:args.extend(['-e',term])
result=subprocess.run(args+[root],capture_output=True)
Path('rg_status.txt').write_text(str(result.returncode)+'\n'+result.stderr.decode('utf8','replace')[:2000])
hits=set(os.fsdecode(x) for x in result.stdout.split(b'\0') if x)
print('rg',len(hits),flush=True)
def git(d,*args):
    r=subprocess.run(['git','-c','maintenance.auto=false','-C',d,*args],capture_output=True)
    return r.stdout.decode('utf8','replace').strip() if not r.returncode else ''
def err(e):errors.append([e.filename,e.errno])
errors=[];stats=collections.Counter()
with open('worktrees.tsv','w') as a,open('local_hits.tsv','w') as b,open('skipped.tsv','w') as c:
    wr,wh,ws=[csv.writer(f,delimiter='\t',lineterminator='\n') for f in [a,b,c]]
    wr.writerow(['directory','githubOrigin','HEAD','branch']);wh.writerow(['source','firstLine','match','matchingLines','sha256']);ws.writerow(['file','bytesOrError'])
    for d,dirs,files in os.walk(root,onerror=err):
        if '.git' in dirs or '.git' in files:
            u=git(d,'remote','get-url','origin')
            m=re.search(r'github.com[:/]([\w.\-]+/[\w.\-]+)',u)
            wr.writerow([d,(m[1].removesuffix('.git') if m else ''),git(d,'rev-parse','HEAD'),git(d,'symbolic-ref','-q','--short','HEAD')])
            stats['checkouts']+=1
        dirs[:]=sorted(x for x in dirs if x not in skip and os.path.join(d,x)!=os.getcwd())
        for x in sorted(files):
            if os.path.splitext(x)[1].lower() not in exts:continue
            f=os.path.join(d,x)
            try:
                if os.path.islink(f) or not os.path.isfile(f):continue
                sz=os.path.getsize(f)
                if sz>16777216:stats['large']+=1
                stats['files']+=1;stats['bytes']+=sz
                if f not in hits: continue
                with open(f,'rb') as fi:
                    if sz>2000000:
                        opts=['rg','--no-unicode','-i','-m1','-n','-o',query,f]
                        m=subprocess.run(opts,capture_output=True)
                        if m.returncode==1: continue
                        if m.returncode!=0: ws.writerow([f,'rg failed']);continue
                        n,term=m.stdout.split(b'\n')[0].split(b':',1)
                        wh.writerow([f,int(n),term.decode('utf8','replace'),'>=1',hashlib.file_digest(fi,'sha256').hexdigest()])
                        stats['hits']+=1
                        continue
                    raw=fi.read()
                if b'\0' in raw[:8192]:stats['binary']+=1;continue
                match=pattern.search(raw)
                if not match:continue
                wh.writerow([f,raw[:match.start()].count(b'\n')+1,match[0].decode('utf8','replace'),'>=1',hashlib.sha256(raw).hexdigest()])
                stats['hits']+=1
            except OSError as e:err(e)
    ws.writerows(errors)
stats['errors']=len(errors)
Path('scan_counts.txt').write_text(str(sorted(stats.items()))+'\n')
