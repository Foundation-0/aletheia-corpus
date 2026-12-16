from pathlib import Path
import subprocess
import os,resource,hashlib,sys
mode_flags = ['-I -B', '-I -O -B', '-I -B -W error','-I -O -B -W error']
def check_cmd(cmd):
    pid=os.fork()
    if pid==0:
        os.execvp(cmd[0],cmd)
    _, status, r=os.wait4(pid,0)
    if status or r.ru_maxrss>=102400:raise RuntimeError([status, r.ru_maxrss])
    return r.ru_maxrss
for script in ['verify.py','oracle.py','mutations.py']:
    base=None
    for i,flags in enumerate(mode_flags):
        logfile=Path(os.environ['S'])/(sys.argv[1]+'-'+script+str(i)+'.log')
        cmd=['python3',*flags.split(),script]
        with logfile.open('wb') as f:
            saved=os.dup(1)
            os.dup2(f.fileno(),1)
            rss=check_cmd(cmd)
            os.dup2(saved,1)
            os.close(saved)
        out=logfile.read_bytes()
        if base is not None and out!=base:raise ValueError('divergent bytes')
        base=out
        print(' '.join(cmd),hashlib.sha256(out).hexdigest(),rss,'KiB',flush=True)
