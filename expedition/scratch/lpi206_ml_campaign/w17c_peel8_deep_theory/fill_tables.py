"""Fill the measurement tables from the canonical JSON in a W17-C report draft."""
from fractions import Fraction
import json
from pathlib import Path

work = Path(__file__).resolve().parent
audit = json.loads((work/'analysis.json').read_text())
models = audit['exact_source']['models']
derived = audit['derived']
report = work.parent/'REPORT_W17C_DEEP_PEEL_E1_E3_PUZZLE_ARTWORK.md'


def fmt(n, p=5):
    return f'{float(Fraction(n)):.{p}f}'


def pair(values, p=5):
    return ' / '.join(fmt(v, p) for v in values)


def table(head, rows):
    lines = [head.split('|'), ['---']+['---:']*head.count('|'), *rows]
    return '\n'.join('| '+' | '.join(line)+' |' for line in lines)


tr, fd, sv, fr, fa = [], [], [], [], []
for k, m in models.items():
    for t in audit['stage_order'][:-1]:
        r = m['traces'][t]
        w = r['lens_word']
        tr.append([k+' '+t]+[fmt(w[p]) for p in ('clean','par_delta','perp_delta','full_delta','interaction')]
                  +[fmt(r['lens_digit']['interaction']),fmt(r['raw_word_projection']['interaction']),
                    fmt(derived[k]['trajectory'][t]['lens_over_raw_contrast']['interaction'])])
    for eps, r in m['jvp'].items():
        row = [k+' '+eps]
        for p in ('raw_residual_word_readout','word_readout'):
            row.extend([fmt(r[j][p],7) for j in ('par','perp')])
            row.append(fmt(derived[k]['suffix_FD'][eps]['perp_over_par'][p],7))
        fd.append(row+[fmt(100*Fraction(r['perp'][p]),4) for p in
                      ('raw_residual_in_span_energy_fraction','in_span_energy_fraction')])
for t in audit['stage_order']+['product_'+str(i) for i in range(24,28)]:
    a = [derived[k]['svd'][t] for k in 'BI']
    sv.append([t,pair([z['frobenius'] for z in a],3),pair([z['effective_rank'] for z in a],3),
               *[pair([100*Fraction(z['shares'][str(p)]) for z in a],2) for p in (1,3)],
               '/'.join(str(z['modes_for_percent']['90']) for z in a),
               fmt(audit['B_vs_I']['spectrum'][t]['cosine'],6)])
for site in ('24','25','26','27','all'):
    row = [site]
    for role in ('attn','mlp','gate','value'):
        v = [models[k]['controls'][f'freeze_{role}_{site}_full'] for k in 'BI']
        row.append('/'.join(str(z['word_sub']) for z in v)+' · '+pair([z['interaction_word'] for z in v],4))
    fr.append(row)
    if site!='all':
        j = [derived[k]['controls']['branch_factorials'][site]['full']['margin_word'] for k in 'BI']
        fa.append([site]+[pair([z[a] for z in j],4) for a in ('gate_given_clean_value','gate_given_live_value',
                                                              'value_given_clean_gate','value_given_live_gate','mixed')])
tables = dict(TRAJECTORY=table('Stage|C|P|N|F|Jw|Jd|Jr|Jw/Jr',tr),
              FD=table('Model ε|Raw p|Raw n|n/p|Exit p|Exit n|n/p|Raw %|Exit %',fd),
              SVD=table('Matrix|Frobenius|Effective rank|Top 1 %|Top 3 %|k90|Spectrum cosine',sv),
              FREEZE=table('Freeze|Attention|MLP|Gate|Value',fr),
              FACTOR=table('Layer|G₀|G₁|V₀|V₁|X',fa))
text = report.read_text()
for k, value in tables.items():
    token = '{{'+k+'}}'
    if token not in text and value not in text:
        raise ValueError(k)
    text = text.replace(token, value)
if text != report.read_text():
    report.write_text(text)
