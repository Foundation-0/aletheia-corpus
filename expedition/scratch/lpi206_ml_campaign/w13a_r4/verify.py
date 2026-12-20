"""Record only completed, byte-identical runs. Keep the scientific text intact."""
from pathlib import Path
import hashlib, subprocess, re
folder=Path(__file__).resolve().parent
out=Path("w13a_results.json")
files=[]
times=[]
for i,flags in enumerate(["-I -B","-I -O -B","-I -B -W error"],1):
    current=folder/f"{i}.json"
    if not current.exists():
        break
    log=folder/f"run-{i}.log"
    if not log.exists():
        log=folder/("r4.log" if i==1 else "next.log")
    section=log.read_text().rsplit("\n"+flags+"\n",1)
    if len(section)==1 and section[0].startswith(flags+"\n"):
        section.insert(0,"")
    if len(section)!=2:
        raise ValueError(flags)
    wall=re.search(r'W13-A complete\nwall (\d+\.\d+)\n',section[1])
    if not wall:
        raise ValueError(f"Missing completed log for {flags}")
    times.append(f"`{flags}` {wall[1]} s")
    for other in files+[out]:
        subprocess.run(["cmp",str(other),str(current)],check=True)
    files.append(current)
if not files:
    raise ValueError("Missing first output")
hashes=subprocess.check_output(["sha256sum",*map(str,files),str(out)],text=True)
if len({line.split()[0] for line in hashes.splitlines()})!=1:
    raise ValueError("Hashes differ")
print(hashes)
msg="R4 guard-inclusive wall times — "+", ".join(times)+".  \n"
if len(files)==3:
    msg+="All three runs match byte for byte. All three pairwise `cmp` checks passed and `sha256sum` agreed."
else:
    msg+=f"**R4 incomplete.** {len(files)}/3 completed."
    if len(files)==2:
        msg+=" Runs 1 and 2 passed `cmp` and `sha256sum`. I stopped `-I -B -W error` at 122.165 s after B layer 8 to respect the session limit. No third output."
print(msg)
for name in ["RECEIPT_W13A.md","SOP27_WHY_PEEL_W13A_CHANGED_CODE_AND_PREFIX_Q.md"]:
    path=Path(name)
    text=path.read_text()
    if hashlib.sha256(out.read_bytes()).hexdigest() not in text:
        raise ValueError("Report hash differs")
    new,n=re.subn(r"(?m)^R4 guard-inclusive wall times .*\n.*?(?= [0-9,]+ bytes\. AST Assert count 0\.)",lambda _:msg,text)
    if n!=1 or (name.startswith("RECEIPT") and len(new.splitlines())>25):
        raise ValueError(name)
    tmp=path.with_suffix(".md.tmp")
    tmp.write_text(new)
    tmp.replace(path)
