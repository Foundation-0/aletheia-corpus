from pathlib import Path
import json
from statistics import mean
r=json.load(open("STAGE1_VERDICT.json"))
g=r["groups"]
a=list(g["wiki_1510"]["scores"])
def val(key,i):return g[key]["scores"][a[i]]["mean"]
def delta(key,i):
 d=g[key]["savings"][a[i]]
 return f'{d["mean"]:.5f} (p = {d["p"]:.4g})'
def scale(n,i,j):return r['scaling'][n][a[i]][j]['bpb']
def timing(t):
 return f'{t["wall_seconds"]:.2f} | {t["samples"]:,} | {t["nvml_avg_power_w"]:.2f} | {t["energy_j"]:,.2f}'
out=[]
p=out.append
p("""| Method | English 171k | English 1.51M | CPython 1.51M |
|:--|--:|--:|--:|""")
for i,label in enumerate(["Static BPE, 512 entries","Static BPE, 2,048 entries","Entropy grouping","Recency alone","Recency with merges","Shuffled merges"]):
 p("| "+label+" | "+" | ".join(f"{val(k,i):.6f}" for k in ["wiki_171","wiki_1510","cpython_1510"])+" |")
p("""
Each cell averages the final test scores for seeds 17, 29, 43, 71 and 101. The tests below use the difference for each paired seed. Positive savings favour recency with merges. The two-sided Student tests measure variation across training seeds on these fixed documents. They do not measure variation across new corpora.

| Check | Result | Savings in bits per byte |
|:--|:--|:--|""")
for (k,v),label,detail in zip(r["gates"].items(),["Byte recovery","English at 1.51M","CPython at 1.51M","Merging at 1.51M","Large dictionary at 4.49M"],["All 894 documents recovered.",f'Small dictionary {delta("wiki_1510",0)}, large {delta("wiki_1510",1)}, shuffled {delta("wiki_1510",5)}.',f'Large dictionary {delta("cpython_1510",1)}, entropy grouping {delta("cpython_1510",2)}.',f'Against recency alone, English {delta("wiki_1510",3)} and CPython {delta("cpython_1510",3)}.',f'English {delta("wiki_4500",1)} and CPython {delta("cpython_4500",1)}.'],strict=True):
 p(f'| {label} | {v} | {detail} |')
p("""
## Scaling at equal training budgets

![Mean test cost and spread across seeds on English and Python](scaling.svg)

The scaling comparison uses seeds 17, 29 and 43 throughout. It reuses their fits from the five-seed comparison. Each size has the same parameter count and dense training cost across methods. One trillion operations is 10¹² multiply or add operations.

| Parameters | Trillion operations | English static 2,048 | English merged | CPython static 2,048 | CPython merged |
|--:|--:|--:|--:|--:|--:|""")
for j,item in enumerate(r["scaling"]["wiki"][a[1]]):
 p(f'| {item["params"]:,} | {item["flops"]/1e12:.6f} | '+" | ".join(f"{scale(n,i,j):.6f}" for n in ["wiki","cpython"] for i in [1,4])+" |")
p('')
p('At a given score, the comparison interpolates between adjacent measurements on a log scale for parameters and for operations. Neither input has a shared score range. The smallest merged model beats every measured large-dictionary model. The largest static model used 26.1946 times the parameters and 23.2273 times the dense training work of the smallest merged model. Those ratios compare endpoints at different scores.')
p('')
p('An exact multiplier at equal bits per byte is unavailable for either input. Extending the curves would be especially uncertain because some larger models cost more bits at this fixed update count.')
p('')
p(Path('../.methods').read_text().strip())
p("""
## Run checks

The first run also split 29 training rows and two test rows that looked like titles inside articles. Both neighbouring rows must now be empty. All 72 English fits were replaced under the same protocol. The 48 CPython fits were kept after the rebuilt file hashes, stream hashes and counts matched. A fresh run uses the corrected loader for both corpora.

| GPU session | Seconds | Samples | Mean watts | Joules |
|:--|--:|--:|--:|--:|""")
t1,t2=r['initial']['telemetry'],r['telemetry']
p('| Initial run including discarded fits | '+timing(t1)+' |')
p('| Replacement English fits | '+timing(t2)+' |')
p('')
p(f'Both sessions together took {t1["wall_seconds"]+t2["wall_seconds"]:.2f} seconds and used {(t1["energy_j"]+t2["energy_j"])/3600:.4f} Wh. Each session wrote the verdict before releasing memory. The allocator reported zero live bytes and the device reported 2 MiB after each process exited.')
p('')
p('The three interpreter modes agreed on the complete byte replay and rejected 18 malformed streams and 16 altered reports each. The model checks measured the matrix operations for every distinct shape. Changing future inputs produced zero difference in earlier predictions.')
Path('../.tables').write_text('\n'.join(out)+'\n')
