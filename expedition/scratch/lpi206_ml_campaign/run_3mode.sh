#!/bin/bash
PY=$HOME/.venvs/aletheia-gpu/bin/python3
export OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4
B=bench_t4_siliglimmer_dyadic_pcwsc.py
$PY -I -B        $B > receipt_T4_I-B.json        2> err_I-B.log;        echo "I-B exit: $?"
$PY -I -O -B     $B > receipt_T4_I-O-B.json      2> err_I-O-B.log;      echo "I-O-B exit: $?"
$PY -I -B -W error $B > receipt_T4_I-B-Werror.json 2> err_I-B-Werror.log; echo "I-B-Werror exit: $?"
