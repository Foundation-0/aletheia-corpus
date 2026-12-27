from results import *

def routing_table():
    rows = ''
    for key,title in [('time16','Time order, blocks of 16'),('legacy_id','Key ID and overwrite flag, up to 16'),('shuffled_id','Shuffled ID groups'),('shuffled_pca','Shuffled PCA groups'),('pca','PCA')]:
        cells=[]
        for n in ('256','512'):
            runs=[m['routing'][n]['screens'][key] for m in c[1:]]
            for k in ('clusters','entries'):
                value=sum(r['skipped_'+k] for r in runs)/sum(r[k] for r in runs)
                cells.append(f'{100*value:.2f}%')
        rows+='| '+title+' | '+' | '.join(cells)+' |\n'
    return rows

def recall_text():
    checks = study['eight_seed_routing']
    return 'Correct counts were '+ ' and '.join(f"{r['sparse']}/{r['examples']} sparse and {r['dense']}/{r['examples']} dense at {n}" for n,r in checks.items())+'.'

def stress_text():
    worst=max(Fraction(m['q15_16']['max_integer_bound']) for m in c)
    rows=''
    for n in [436,16]:
        vals=[m[f'fp16_at_{n}'] for m in c]
        rows+=f"| {n} | {sum(r['blocks'] for r in vals):,} | {sum(r['naive_failures'] for r in vals)} | {sum(r['fixed_failures'] for r in vals)} | {max(r['max_abs'] for r in vals)} | {max(r['max_relative_l2'] for r in vals)} |\n"
    return f"""## FP16 normalisation

At input norm 436, we aligned the input with each of the 128 up rows. Each product contains two blocks of 64. On the reference checkpoint naive FP16 failed on all 256 blocks, with {c[0]['fp16_at_436']['naive_zeros']} silent zeros and {c[0]['fp16_at_436']['naive_nan']} NaNs. Scaling the gate and up vectors separately before multiplying them gave zero failures. The scales and reduction stay in FP32 until the output rounds to FP16.

At the specified ceiling of 16 we also tested the signed bisector of each gate and up row pair to stress their product. A failure means a nonfinite or entirely zero block where the reference is nonzero. The table reports the worst component error and worst relative block L2 error across nine checkpoints. The FP64 reference uses the FP32 projections before rounding either operand to half precision.

| Input norm | Blocks | Naive failures | Fixed failures | Max absolute error | Max relative L2 error |
| ---: | ---: | ---: | ---: | ---: | ---: |
{rows}
## Q15.16 projection headroom

Q15.16 stores signed values with 16 fractional bits. The verifier checks all 612 rows of each checkpoint, including the four write gate biases. It checks the original weights with rational arithmetic and separately bounds exact integer products after rounding the inputs, weights and biases. The worst integer bound was {float(worst):.6f}, giving {float(32767/worst):.2f}x headroom against the conservative limit of 32,767.

The aligned input at norm 436 gave down projection peaks of 48,004.38 with rotary positions, 46,007.21 with linear bias, 48,124.33 with the recurrent baseline and 6.57 with CDQI. These are CPU measurements. Device accumulator behaviour, throughput and the cost of maintaining the partition remain open.

The separate width 128 bandwidth estimate gives a first strict win at 35,575 entries. The verifier checks the two adjacent integer lengths using exact fractions.

"""
