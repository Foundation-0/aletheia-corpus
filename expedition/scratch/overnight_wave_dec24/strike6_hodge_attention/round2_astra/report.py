from pathlib import Path
import statistics as st, json, math
doc=json.load(open('../STAGE1_VERDICT.json'))['hodge_attn_all_gpu']
reg=doc['regimes']
arms=reg['A']['per_arm_runs']
def series(name,arm,t,key):
 return [(r['eval_by_depth']['T'+str(t)] if t else r['ood_T48'])[key] for r in reg[name]['per_arm_runs'][arm]]
def avg(name,arm,t,key):
 return st.mean(series(name,arm,t,key))
def table(header,rows):
 return '\n'.join('| '+' | '.join(row)+' |' for row in [header,[':--']+['--:']*(len(header)-1),*rows])
def bydepth(name,key):
 def fmt(x):
  return f'{x*100:.6f}'.rstrip('0').rstrip('.') if key=='dir_acc' else f'{x:.8g}'
 return table(['Arm','T6','T12','T24','T48','Shift T48'],[[f'`{arm}`']+[fmt(avg(name,arm,t,key)) for t in (6,12,24,48,None)] for arm in arms])
def byseed(name,key):
 return table(['Arm']+[str(i) for i in range(5)],[[f'`{arm}`']+[str(round(x*256)) if key=='dir_acc' else f'{x:.7g}' for x in series(name,arm,48,key)] for arm in arms])
def cost():
 def row(arm):
  vals=[]
  for name in ('A','B'):
   runs=reg[name]['per_arm_runs'][arm]
   vals.extend([f"{runs[0]['attn_macs_per_step']:,.1f}",f"{st.mean(r['train_seconds'] for r in runs):.3f}"])
  return [f'`{arm}`']+vals
 return table(['Arm','A MACs','A seconds','B MACs','B seconds'],[row(a) for a in arms])

def win_table(name,key):
 rows=[]
 for arm in list(arms)[:5]:
  wins=[]
  for t in [6,12,24,48,None]:
   pairs=zip(series(name,"hsa_gated",t,key), series(name,arm,t,key))
   wins.append(str(sum((x<y if key=="mse" else x>y) for x,y in pairs)))
  rows.append([f"`{arm}`"]+wins)
 return table(['Compared with','T6','T12','T24','T48','Shift T48'],rows)

if __name__=='__main__':
 Path('README.md').write_text(f"""# Hodge-Split Attention and Kernel-Fused Reversible Attention

Can a model follow a directed signal and still work when we repeat its attention layer eight times longer than it saw in training? At 48 steps, sharp HSA had lower error than both multi-head attention (MHA) controls on all five seeds in both tasks. On the directed cycles it identified the correct neighbour in 1,274 of 1,280 cases. **Both strict tests failed.**

| Test | Original checks on means | Strict checks by seed | Reason |
| :-- | :-- | :-- | :-- |
| A, undirected equilibrium | PASS | FAIL (4/5) | Seed 4 error rose by 2.025726 times, above the limit of 2. |
| B, directed tracking | FAIL | FAIL (0/5) | The reversible control scored 35% at 24 steps. Each seed fell below 38%. |

The stronger MHA control greatly reduced the growth in error. In A its average error at 48 steps was 0.2000, compared with 480,204 for the original MHA. KF-RevAttn had the lowest mean error at that depth. In B sharp HSA had the lowest mean error, while ungated HSA got three more direction calls right. There was no single winner on every measure.

## Five-seed results

T counts applications of the same layer. The tables give arithmetic means, with errors rounded to eight significant digits. The last column uses a separate test distribution without further training. [The run record](STAGE1_VERDICT.json) includes unrounded results, standard deviations, intervals, residuals and gate values for all 60 fits.

### A, mean squared error

{bydepth('A','mse')}

The mean of the five sharp HSA error ratios was 1.6821. Individual ratios were 1.5875, 1.8284, 1.4450, 1.5238 and 2.0257. The reversible model also had the lowest average error after the shift.

### B, mean squared error

{bydepth('B','mse')}

### B, direction accuracy in percent

{bydepth('B','dir_acc')}

A correct direction call only compares two numbers. Their sizes can both be wrong. Sharp HSA error rose from 0.000199 to 0.002350 while direction stayed above 99% at T48. Its mean final relative step was 0.000751, compared with 0.151556 for ungated HSA. The mean sharp gate multiplier at T48 was 0.8291 in A and 0.9732 in B.

The sharp budget improved B error over the conservative budget in four seeds at T48. On the longer cycles the conservative budget won all five error comparisons and tied on accuracy. Five seeds on synthetic data give limited evidence about other tasks.

<details>
<summary>Results at 48 steps by seed</summary>

A error

{byseed('A','mse')}

B error

{byseed('B','mse')}

B correct direction calls out of 256

{byseed('B','dir_acc')}

</details>

<details>
<summary>How many of the five paired seeds did sharp HSA win? Ties count as zero.</summary>

Lower error in A

{win_table('A','mse')}

Lower error in B

{win_table('B','mse')}

Higher direction accuracy in B

{win_table('B','dir_acc')}

</details>

{Path('methods.md').read_text().strip()}

## Parameter counts and compute

Every arm has four heads of width 16 and 16,388 attention parameters. The encoder, LayerNorm and readout bring the total to 17,862 in A and 17,990 in B. Equal counts still allow different constraints on the learned maps. The models share an optimizer schedule without a separate tuning search for each arm.

A multiply-accumulate (MAC) multiplies two numbers and adds the result to a running total. Estimates cover forward matrix products per example per loop at training size, including projections and norm powers. Channel maps are built once per batch and shared over six steps. Counts exclude elementwise work, reductions, softmax, encoder, readout and backward operations.

{cost()}

Seconds are mean elapsed training times per seed, including CUDA graph capture and optimizer updates. The fixed run order can affect timing. Gated HSA used about 45% more matrix MACs than MHA in A and 42% more in B. These runs match training examples and updates, with different compute costs.

## GPU measurement

One NVIDIA GeForce RTX 3080 Laptop GPU completed 72,000 updates in 234.947 measured seconds. The [NVML trace](receipts/hodge_attn_all_gpu_nvml.csv) contains 4,673 samples. Trapezoidal integration gives 57.7816 W average, 13,575.605 J total, 0.188550 J per optimizer update and 3.771001 Wh for the run.

NVML samples the whole device about every 50 ms. The window includes dataset generation, training and evaluation. We did not subtract idle power or measure host electricity. Polling can miss brief peaks. The per-update number spreads the total over all arms and includes evaluation.

The sampled device peak was 651.1875 MiB. PyTorch peaked at 31.99 MiB allocated and 98 MiB reserved, below the 6.5 GiB limit. CUDA reported zero allocated bytes after cleanup. [The post-run check](receipts/post_run.txt) recorded 2 MiB.

{Path('repro.md').read_text().strip()}
""")
