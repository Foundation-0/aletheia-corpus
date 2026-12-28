import json,subprocess,sys
mark,out=sys.argv[1:3]
fs=subprocess.run(['grep','-rlF',mark,'[REDACTED_SECRET:unix_home_path]/.claude/projects','--include=*.jsonl'],capture_output=True,text=True).stdout.split()
best=None
def walk(o):
    global best
    if isinstance(o,dict):
        for v in o.values(): walk(v)
    elif isinstance(o,list):
        for v in o: walk(v)
    elif isinstance(o,str) and mark in o and "<<'E'\n" in o and 'recover' not in o:
        i=o.index(mark); a=o.rindex("<<'E'\n",0,i)+6; best=o[a:o.index("\nE\n",a)+1]
for f in fs:
    for l in open(f,errors='ignore'):
        if mark in l: walk(json.loads(l))
if best: open(out,'w').write(best); print(len(best),fs)
else: print('none',fs)
