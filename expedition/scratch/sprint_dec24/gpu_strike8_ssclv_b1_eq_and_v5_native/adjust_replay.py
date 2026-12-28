p="deliverable/src/replay.py"
s=open(p).read().replace('def ssclv():\n    key = "ssclv-live"','def ssclv(mode="live"):\n    key = "ssclv-"+mode').replace('    print("## Chunk verification\\n")','''    print("## Chunk verification with "+("scalar reductions" if mode=="scalar" else "batched reductions")+"\\n")
    if mode=="scalar":
        audit=d["audit"]
        print("The first prompt at width three also has a check after every committed block.")
        rows=[]
        for arm in ("vector","scalar"):
            a=audit[arm]
            rows.append([arm,len(a["parity"]),sum(a["parity"]),len(a["diff"]),
                         sum(x[0] for x in a["diff"].values()),f"{max([x[1] for x in a['diff'].values()] or [0]):.8g}"])
        table("Reduction Checks Same ChangedTensors ChangedValues MaxAbs",rows)
    print(f"The validation continuation contains {len(set(screen['ids']))} distinct token IDs.")
''').replace('                    f"{sum(phase):.5f}",','                    f"{sum(phase):.5f}",\n                    f"{1000*(1+gamma)/sum(phase):.5f}",').replace('Verify Commit Cycle Flush/run','Verify Commit Cycle FullAccept/s Flush/run')
s=s.replace('    ssclv()\n    equilibrium()', '    ssclv("scalar")\n    ssclv()\n    equilibrium()')
s=s.replace('                    and states == 9','                    and states == 9\n                    and d["first_commit"][name]')
s=s.replace('    print("## Static graph dispatch")','    print("## Static graph dispatch")')
s=s.replace('    boards.append(board(key, [screen, *d["runs"]]))','''    check(load(key+".nvml")["tokens"]==2048+128+128*len(d["runs"])+(512 if mode=="scalar" else 0),"stage count")
    boards.append(board(key, [screen, *d["runs"]]))''')
open(p,'w').write(s)
