import runpy,glob
v=runpy.run_path("deliverable/verify_cpu.py")
for p in sorted(glob.glob("deliverable/results/loops-???.mib")):
 name=p[-7:-4]; d=v['read']("loops-"+name); rows=v["loop"](name,d)
 print(name, "p4,8",*(round(n,4) for n in rows['strict'][:2]),"strict/budget flips, test + live passes, match, speed,eff",*[[round(x,4) for x in r[3:7]+r[11:]] for r in rows.values()])
