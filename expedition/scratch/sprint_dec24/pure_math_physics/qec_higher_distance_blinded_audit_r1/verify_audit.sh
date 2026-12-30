#!/bin/bash
set -eu
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
python3 -I -B independent_audit_qec_hd.py > independent.log 2> independent.err
python3 -I -O -B independent_audit_qec_hd.py > independent_opt.log 2> independent_opt.err
python3 -I -B -W error independent_audit_qec_hd.py > independent_warn.log 2> independent_warn.err
cmp independent.log independent_opt.log
cmp independent.log independent_warn.log
sha256sum independent*.log
python3 -I -B -W error check_prior.py > prior.log 2> prior.err
test ! -s prior.err
for f in independent*.err; do test ! -s "$f"; done
