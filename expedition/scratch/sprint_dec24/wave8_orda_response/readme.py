from table import *
p=Path('README.md')
s=p.read_text()
def sub(a,b,new):
    global s
    i=s.index(a)
    s=s[:i]+new+s[s.index(b,i):]
s=s.replace('The task asks','The x86-64 reference run uses initialisation seed 20261226. The task asks')
s=s.replace('The five evaluation lengths','\n\nThe five evaluation lengths').replace('32 keys. \n','32 keys.\n')
for i,n in enumerate(('256','512')):
    r=c[0]['routing'][n]
    if r['sparse_correct']!=48: raise ValueError(r)
sub('| Trained model, final query','## W4-H64 quantisation',"""### How many entries can the final query skip?

The original partition used key IDs and an overwrite flag. It could reject many small clusters while retaining most entries. The default now uses principal component analysis (PCA). It splits projected keys at the median along the direction of greatest variance until each leaf has at most five entries. The partition sees neither IDs nor overwrite labels.

We held the training stream fixed at seed 777 and varied the initialisation over seeds 20261227 through 20261234. Each run uses the same 48 queries per length for dense and sparse recall. Every partition uses the same FP64 score check, pivot rule and margin of 6.5. Each shuffled control randomly reassigns entries to the corresponding groups while keeping their sizes.

| Partition | Clusters skipped at 256 | Entries skipped at 256 | Clusters skipped at 512 | Entries skipped at 512 |
| --- | ---: | ---: | ---: | ---: |
"""+routing_table()+f"""
The table pools counts across eight seeds and four heads. Each query has one fewer archived entry than its length. PCA skipped more entries than the legacy partition on all eight seeds at both lengths. The verifier requires those paired wins and a mean entry skip above 55% at each length.

Sparse and dense recall must each reach 92% and differ by at most 2.5 percentage points across seeds. {recall_text()} Including the separate reference seed, all five partitions gave zero bound violations in {study['clusters_checked']:,} cluster checks. The CPU verifier reads every key to test each bound. Entry skip measures what the value mixture omits.

## Plain W4 and W4-H64

Both methods round weights in groups of 64 to integers from -7 to 7 with a shared scale. W4-H64 also rotates the group before quantisation and reverses the rotation afterwards. Each count uses the same 48 queries per checkpoint across nine checkpoints, including the reference run.

| Tokens | W4 correct out of 432 | W4-H64 correct out of 432 |
| ---: | ---: | ---: |
"""+''.join(f"| {int(n):,} | {v['W4']} | {v['W4-H64']} |\n" for n,v in sorted(study['quantized_correct'].items(),key=lambda kv:int(kv[0])))+f"""
Plain W4 matches W4-H64 on these 45,958-parameter checkpoints from 32 to 1,024 tokens. Both must exceed 90% recall and stay within three percentage points of each other at each length. This is a practical tolerance for the test. It does not prove statistical equivalence.

At width 64 the audit reported input norms around 11.8. Here the largest final-query norm across the routing tests was {max(m['peak_u'] for m in c):.3f}. Recall did not require rotation. Spreading outliers may help when spikes exceed FP16 range or consume the available INT4 resolution. The paired test leaves that case open.

""")
s=s.replace('## W4-H64 quantisation','### Reference run and activation stress')
sub('## Q15.16 projection headroom','## Reproduce',stress_text())
s=s.replace('Use Python with PyTorch already installed.', 'Use Python with the `torch` package installed.')
sub('The three modes produced','See [SPEC.md]',f"""On x86-64 with Python 3.12.16 and `torch` 2.15.0, all three modes exited zero with identical stdout. The SHA-256 of stdout was `{hashlib.sha256((root/'standard.out').read_bytes()).hexdigest()}`.

The original ARM64 audit reported 49.38% of clusters skipped at 512, below the old 50% threshold. Dense recall of 69/72 (95.83%) cleared its 92% threshold. Starting-weight changes of order `1e-7` moved the cluster fraction across the cutoff. Different FP32 reduction orders in BLAS can change training and which scores cross a threshold. That sensitivity does not identify a particular kernel.

The new routing check uses paired entry counts and checks every bound. Hash parity applies within one software and CPU environment. The revised verifier still needs a native ARM64 run.

""")
p.write_text(s)
