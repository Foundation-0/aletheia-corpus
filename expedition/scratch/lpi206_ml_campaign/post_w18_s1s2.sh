#!/bin/bash
# Post-run: 3x R4 verification of the saved JSON + key-number extraction.
set -u
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign
PY=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
GUARD=[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py
SCRIPT=scripts/probe_w18_s1s2_radial_kronecker.py
OUT=w18_s1s2_radial_kronecker_results.json
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
for tag in "r1:-I -B" "r2:-I -O -B" "r3:-I -B -W error"; do
  name="${tag%%:*}"; flags="${tag#*:}"
  $PY -I -B $GUARD --exec --min-mem-gib 2 --timeout-seconds 300 -- $PY $flags $SCRIPT --verify --out $OUT > "verify_${name}.log" 2>&1
  echo "$name rc=$? $(grep -o 'VERIFY_SHA256 [0-9a-f]*' verify_${name}.log)"
done
sha256sum $OUT $SCRIPT
$PY -I -B - <<'EOF'
import json
d = json.load(open('w18_s1s2_radial_kronecker_results.json'))
print('status', d['status'], 'overall', d.get('h3_overall'))
for n, m in d['models'].items():
    h1, h2, h3 = m['h1'], m['h2'], m['h3']
    print('==', n)
    print(' H1 median ratio', h1['median_ratio_overall'], h1['verdict'], 'per-eta', h1['median_ratio_per_eta'])
    print(' H1 mean|x|', h1['mean_x_l2_norm'], 'pred ratio', h1['median_linearized_predicted_ratio'])
    print(' H2 verdict', h2['verdict'], 'radfrac@rtn', h2['radial_energy_fraction_at_rtn'])
    for c in h2['cs']:
        pc = h2['per_c'][c]
        print('  c=%s KL=%.6f tot2=%.4g rad2=%.4g tang2=%.4g risk=%.4g riskT=%.4g riskR=%.4g arith=%d' % (
            c, pc['actual_test_kl_nats'], pc['mean_total_l2_sq'], pc['mean_radial_l2_sq'],
            pc['mean_tangential_l2_sq'], pc['mean_fisher_risk'], pc['mean_fisher_risk_tangential'],
            pc['mean_fisher_risk_radial'], pc['arithmetic_correct']))
    print(' H2 corr', {k: round(v, 4) for k, v in h2['correlations'].items()})
    g = h3['gate']
    print(' H3 verdict', h3['verdict'], 'best_new', g['best_new_objective'], g['best_new_kl_nats'],
          'best_existing', g['best_existing_kl_nats'], 'nulls', g['shuffled_null_kls'])
    for o, ov in h3['objectives'].items():
        print('  %-16s KL=%.6f nll=%.6f arith=%d mean_alpha=%.3f' % (
            o, ov['test_kl_nats'], ov['test_nll'], ov['arithmetic']['correct'], ov['mean_alpha']))
    v = m['verification']
    print(' verif shortcut', v['shortcut_hidden_max_abs_diff'], 'rtn_rel', v['h2_rtn_reproduction']['rel_diff'],
          'raw_rel', v['h3_raw_vs_w18a5c_frob_mse']['rel_diff'], 'fp32_arith', v['fp32_arithmetic_correct'],
          'match', v['fp32_arithmetic_matches_w18a5c'])
    print(' prose_fp32 nll', m['prose_fp32']['test_nll'], 'arith', m['prose_fp32']['arithmetic']['correct'])
    print(' cal mean_rho2', m['cal']['mean_rho2'], 'mean_eps/rho2', m['cal']['mean_eps_over_rho2'])
EOF