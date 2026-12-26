import ast, hashlib, json
from pathlib import Path
root=Path('scratch/lpi206_ml_campaign')
x=json.loads((root/'w17a_results.json').read_text())
probe=root/'scripts/probe_w17a_value27_brake_peel9.py'
hashes=[hashlib.sha256((root/'w17a_work'/('r4_'+s+'.json')).read_bytes()).hexdigest() for s in ('norm','opt','warn')]
if len(set(hashes))!=1: raise RuntimeError('R4 mismatch')
if hashlib.sha256((root/'w17a_results.json').read_bytes()).hexdigest()!=hashes[0]: raise RuntimeError('result hash mismatch')
if any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(probe.read_text()))): raise RuntimeError('bare assert')
models=x['models']
lines=[]
def add(*s): lines.extend(s)
def cells(plan,name):
 m=models[name]; d=m['controls'][plan]; last=27 if name!='Q' else 23
 return [d[k]['hits'] for k in ('clean','full','attn_all','gate_all','value_all',f'mlp_{last-1}',f'value_{last}')]
add('# W17-A · Value 27 causal autopsy', '',
 'The final Value freeze increases forward word-target wins B 30→63 and I 48→75, and reverse digit-target wins 111→122 and 104→116. On Q, the corresponding counts are 3→9 and 119→127. This supports a direction-symmetric brake in these two particular edit tasks. Counterbalanced format steering does not show a uniform benefit across every template and panel.', '',
 'The raw unembedding shifts raise the original word and lower the target word in both models. Mean word and digit scores both fall, so the observed effect is not a simple digit-versus-word preference. Final entropy and residual norm *decrease* when the live Value contribution is present. A static top-64 or top-256 freeze recovers little of the full Value-freeze count; the per-case readout-ranked top-16 has a much larger effect but is selected using each case’s target and activations. These are complementary observations, not proof that the mechanism is either purely sparse or purely distributed.', '',
 '## T1 · Scope and definitions', '',
 'The decoder, tokenizer, pinned model hashes, swaps and templates inherit W14/W16. B and I are 28-layer Qwen2.5-1.5B base and instruct; Q is 24-layer Qwen2.5-0.5B base, the same family. Layers are zero-based. Q uses h20 and layers 21–23; B/I use h23 and layers 24–27. The W16 forward and reverse tasks contain 150 ordered swaps drawn from 25 subtraction prompts: they are not 150 independent prompts. Full means the unit-gain ADD-centroid contrast, applied to the final-token residual with native prefix keys and values. Target counts use unrestricted-vocabulary argmax.', '',
 'Each freeze substitutes the matching clean recipient trajectory at the final token; attention, gate and value all refer to the post-birth layer band. MLP26/22 and Value27/23 affect one layer. Gate denotes the SiLU gate and value the up projection. Counterbalanced template A/B, D/W, and the operand-balanced fixed swaps reproduce W14 at gain 1.0. The clean mean value is computed over the original 71 D and 71 W prompts, then substituted at the final layer; its use on the same panel is descriptive, not a held-out estimate. Zero-MLP and zero-static64 remove contributions at the final token only.', '',
 '## T2 · Raw contribution and actual logits', '',
 'The raw rows are means of W_U times the difference between full and value-frozen final MLP outputs, with the live gate shared. They do not include final RMS normalization. The actual output-logit differences compare the two normalized residuals, while entropy covers the entire vocabulary. Original word is the recipient’s clean-answer token. Values are B / I.', '',
 '| Statistic | B | I |','|---|---:|---:|')
names=[('Raw target word','raw',0),('Raw original word','raw',1),('Raw target digit','raw',2),('Raw mean words','raw',3),('Raw mean digits','raw',4),('Entropy full','extra',0),('Entropy frozen','extra',1),('Residual norm full','extra',2),('Residual norm frozen','extra',3),('Actual target word logit, full − frozen','extra',4),('Actual original word logit, full − frozen','extra',5)]
for title,kind,i in names: add(f"| {title} | {models['B']['E1'][kind][i]:.9f} | {models['I']['E1'][kind][i]:.9f} |")
add('', 'The raw target and original shifts are averages; individual cases may differ. Normalization makes raw contributions and actual output-logit shifts distinct quantities. Entropy decreases rather than increasing under the live Value contribution, and the residual norm also falls on average; these measurements do not support the proposed uniform norm-increase/entropy-flattening account.', '',
 '## T3 · Neuron freezes', '',
 'Static rank sorts by the absolute down-projection onto the mean spaced-word minus mean bare-digit unembedding vector. Dynamic rank sorts each swap by its signed live-minus-clean value contribution along target-word minus original-word, most negative first. Dynamic rank is an oracle diagnostic that uses the same cases and target direction: it cannot establish a prompt-independent circuit. Random columns are three fixed permutations, shared across cases; all interventions leave every gate live. Rows are wins out of 150.', '',
 '| k | B static | B dynamic | B random 0/1/2 | I static | I dynamic | I random 0/1/2 |','|---:|---:|---:|---:|---:|---:|---:|')
for k in ('1','4','16','64','256','1024','all'):
 d=[]
 for m in 'BI':
  z=models[m]['controls']['D_ADD_to_W_SUB'];d.extend([z['static_'+k]['hits'],z['dynamic_'+k]['hits'],'/'.join(str(z['random'+str(j)+'_'+k]['hits']) for j in range(3))])
 add('| '+str(k)+' | '+' | '.join(map(str,d))+' |')
add('', 'All-coordinate freezes reproduce the Value27 schedule. Increasing a selected subset need not produce monotonic counts: other coordinates can compensate. Only one static direction and three random seeds were tested; the poor static-256 result does not exclude other fixed sparse subsets or generalize beyond this panel.', '',
 '## T3 · Forward, reverse and counterbalanced steering', '',
 'Columns within each entry are clean / full / attention-band freeze / gate-band freeze / value-band freeze / penultimate MLP freeze / final Value freeze. The counterbalanced panels use W14’s fixed-swap design; its eligible sample size depends on the panel, rather than the 150 cases in the two cross-operation rows.', '',
 '| Task | n | B | I | Q |','|---|---:|---|---|---|')
plans=list(models['B']['controls'])
for plan in plans: add('| '+plan+' | '+str(len(models['B']['controls'][plan]['full']['top']))+' | '+' | '.join('/'.join(map(str,cells(plan,m))) for m in 'BIQ')+' |')
add('', 'Q supports the direction of the motif in the two cross-operation tasks, including 3→1 under MLP22 freeze and 119→104 in reverse, but the forward baseline is only three wins. Gate-band freezes conflate all three post-birth layers; they do not by themselves isolate a pre-final Gate switch. Q and B are related Qwen2.5 base models, not independent families.', '',
 '## T3 · Clean accuracy', '',
 'Counts are unrestricted-vocabulary exact answers. D/W are original digit and spoken formats; ADD uses 36 prompts and SUB uses the 32 disjoint subtraction prompts. The mean is computed using the entire D/W panel, including the evaluation prompts.', '',
 '| Model | Intervention | D ADD /36 | D SUB /32 | W ADD /36 | W SUB /32 |','|---|---|---:|---:|---:|---:|')
for m in 'BIQ':
 for intervention,v in models[m]['clean_accuracy'].items(): add('| '+m+' | '+intervention+' | '+' | '.join(str(v[k]['correct']) for k in ('D_ADD','D_SUB','W_ADD','W_SUB'))+' |')
add('', '## T4 · False-bedrock certificate ledger', '',
 '| Claim | T1: scope | T2: measurement/check | T3: intervention/control | T4 verdict |','|---|---|---|---|---|',
 '| E1 origin retention accounts for every case | B/I 150 ordered word-recipient swaps | raw and normalized mean target/original shifts; entropy and norm | full vs matched clean-value replacement at final token | **SUPPORTED, SCOPED** for mean directional shifts; unique mechanism and all-case claim **OPEN_BOUNDARY** |',
 '| E1 uniform digit preference or norm-increase brake | same B/I panel | raw means, full-vocabulary entropy and residual norm | same paired freeze | **FALSE_BEDROCK_SUSPECT** for the specified predictions, not all possible format or confidence effects |',
 '| E2 fixed static top-64 explains most of the win jump | B/I same panel, prescribed static direction | exact unrestricted argmax, per-k curves | live gate, clean value at selected coordinates; 3 fixed random controls | **FALSE_BEDROCK_SUSPECT** for this static ranking; all other fixed sparse circuits **OPEN_BOUNDARY** |',
 '| E2 distributed bulk is the unique mechanism | static and prompt-specific rankings on B/I | oracle top-k can outperform all-coordinate freeze | random controls and all-coordinate closure | **OPEN_BOUNDARY**: static ranking needs many coordinates, but prompt-adaptive sparse subsets have effects |',
 '| E3 direction-symmetric brake | B/I two cross-operation tasks | W14/W16 complete-token replay | final Value freeze in both directions | **CERTIFIED_BEDROCK**, scoped to observed counts; universal symmetry **OPEN_BOUNDARY** |',
 '| E3 same effect for all fixed-format cases and clean performance | two templates and clean D/W panels | paired wins and accuracy | band, final Value, mean-value and zeroing controls | **OPEN_BOUNDARY**; template effects vary and mean replacement is in-sample |',
 '| E4 motif transfers across families and depths | Q 24L vs B/I 28L | same h20 suffix method on Q | attention/gate/value bands and two final MLP tests | **SUPPORTED, SCOPED** for the two Q tasks; across-family and isolated-gate causality **OPEN_BOUNDARY** |', '',
 '## Verification', '',
 f"The normal baseline and two guarded offline CPU runs `-I -O -B` and `-I -B -W error` produced the same SHA-256 `{hashes[0]}`. AST bare asserts: 0. The script checks exact B/I W14 full-output replay on all ten tasks and W16 full and Value27 replay on the forward panel. Results and model-file hashes are in [JSON](w17a_results.json); executable source is [here](scripts/probe_w17a_value27_brake_peel9.py). The two finish-up runs each used a 360-second guard; the normal-run log does not record its interpreter flags. Counts and outcomes are limited to these pinned checkpoints, inputs and final-token interventions.")
(root/'SOP27_WHY_PEEL_W17A_VALUE27_BRAKE_PEEL9.md').write_text('\n'.join(lines)+'\n')

def stat(m,k): return models[m]['controls']['D_ADD_to_W_SUB']['static_'+k]['hits']
def curve(m,prefix):
 d=models[m]['controls']['D_ADD_to_W_SUB'];return '/'.join(str(d[prefix+'_'+k]['hits']) for k in ('1','4','16','64','256','1024','all'))
r=['# W17-A receipt',
'Scope: B/I/Q Qwen2.5, h23/h20; n=150 ordered swaps from 25 prompts; prefix KV native; unrestricted argmax.',
'E1 full→Value27-frozen B/I 30→63 / 48→75; target/original actual logit Δ full−frozen B -0.8655244573/+1.3932893626, I -1.3399678675/+1.1217728551.',
'E1 raw mean word/digit Δ B -1.1321729725/-1.7162926552, I -1.3963069444/-1.6054833378; entropy full/frozen B 0.5961664581/0.7928945541, I 0.4739369329/0.5105127462.',
f"E2 static k=1/4/16/64/256/1024/all B {curve('B','static')}; I {curve('I','static')}.",
f"E2 per-case oracle k=1/4/16/64/256/1024/all B {curve('B','dynamic')}; I {curve('I','dynamic')}.",
'E2 random k64 seeds 0/1/2 B 30/30/30, I 47/48/48; static-64 localization unsupported; unique distributed mechanism open.',
'E3 reverse full→Value27 B 111→122, I 104→116; direction-symmetric increase supported for these tasks.',
'E3 clean D ADD native/mean-value/zero-MLP/zero-static64 B 34/36/36/34, I 35/36/36/35; D SUB and W ADD/SUB remain 32/36/32 respectively.',
'E3 counterbalanced final-value effects vary by template and panel; exact schedule counts are in the report.',
'E4 Q (24L, same family), forward/reverse: full 3/119; attn all 3/117; gate all 0/89; value all 12/111; MLP22 1/104; Value23 9/127.',
f'R4 3/3 byte-identical SHA-256 {hashes[0]}; 0 bare asserts.',
'T4 E1 retention mean SUPPORTED; uniform digit bias and norm-increase FALSE_BEDROCK_SUSPECT.',
'T4 E2 static top64 FALSE_BEDROCK_SUSPECT; unique distributed circuit OPEN_BOUNDARY.',
'T4 E3 tested symmetry CERTIFIED_BEDROCK; universal symmetry OPEN_BOUNDARY.',
'T4 E4 Q scoped motif SUPPORTED; family generalization and isolated gate OPEN_BOUNDARY.']
if len(r)>20: raise RuntimeError('receipt too long')
(root/'RECEIPT_W17A_PEEL9.md').write_text('\n'.join(r)+'\n')
