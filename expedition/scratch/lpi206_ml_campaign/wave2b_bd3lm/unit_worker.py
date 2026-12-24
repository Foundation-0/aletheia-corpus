import sys,resource,json,contextlib
resource.setrlimit(resource.RLIMIT_CPU,(1,2))
resource.setrlimit(resource.RLIMIT_AS,(96<<20,96<<20))
resource.setrlimit(resource.RLIMIT_FSIZE,(0,0))
resource.setrlimit(resource.RLIMIT_NPROC,(0,0))
code,name,args=json.load(sys.stdin)
ns={'__name__':'submission'}
try:
    with open('/dev/null','w') as sink,contextlib.redirect_stdout(sink),contextlib.redirect_stderr(sink):
        exec(compile(code,'<model>','exec'),ns)
        out=[ns[name](*a) for a in args]
        if not all(type(v) in (int,float,bool,list,str,type(None)) for v in out):raise TypeError()
        answer=json.dumps(dict(out=out),allow_nan=False)
        if len(answer)>4096:raise ValueError()
except BaseException as exc:answer=json.dumps(dict(error=type(exc).__name__))
print(answer)
