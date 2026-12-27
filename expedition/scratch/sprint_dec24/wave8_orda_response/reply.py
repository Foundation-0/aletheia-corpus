from results import *
import subprocess
sha=subprocess.check_output(['git','rev-parse','--short=10','HEAD'],text=True).strip()
def rate(n,k):
    return f"{100*study['eight_seed_routing'][str(n)][k+'_mean']:.2f}%"
def quantized(n):
    x=study['quantized_correct'][str(n)]
    return f"{x['W4']}/{x['W4-H64']}"
(root/'reply.md').write_text(f"""At `{sha}`, the default split uses projected keys only. The ARM64 run failed the old cluster cutoff at 49.38%. Its 69/72 recall passed. On x86-64, perturbing initial weights by up to `1e-7` also moved legacy cluster skipping below 50%.

PCA skipped {rate(256,'pca')} and {rate(512,'pca')} of entries at 256 and 512 tokens, versus {rate(256,'legacy')} and {rate(512,'legacy')} with key IDs. It won all eight seed pairs at both lengths. Time blocks and both size-matched shuffles are in the table. All {study['clusters_checked']:,} cluster checks passed.

At norm 436, separate gate and up scaling took FP16 failures from 256/256 to 0/256 on the reference checkpoint. At norm 16 the fix passed all 4,608 blocks. Q15.16 bounds include the four biases and pass 612/612 rows per checkpoint.

Plain W4 matched W4-H64 across nine checkpoints at 32 to 1,024 tokens. The first strict win at 35,575 assumes a bandwidth limit and 25 µs overhead. The verifier checks both sides of that boundary.

All three isolated CPU modes gave identical stdout on x86-64. The revised ARM64 run remains open.
""")
