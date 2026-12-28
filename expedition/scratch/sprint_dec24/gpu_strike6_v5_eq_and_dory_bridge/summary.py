import runpy,glob
v=runpy.run_path("deliverable/verify_cpu.py")
for name,n in (("qwen",4096),("gemma",16384)):
 if glob.glob(f"deliverable/results/{name}.json"):
    d=v["read"](name)
    print(d['choices'])
    for a,r in v["quant"](d,n).items():print(a,*[round(x,5) if x is not None else "-" for x in r])
