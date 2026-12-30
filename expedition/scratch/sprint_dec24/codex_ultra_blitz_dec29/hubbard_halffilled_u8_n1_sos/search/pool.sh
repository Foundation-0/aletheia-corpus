#!/bin/bash
. ./env.sh; export CAP=500 TOL=2e-4 MEM=3500M TH=2
j r1 "$B+two(5,5)+spc(2,(8,))+spc(5,(9,))" "$T+fl(permz(C) for C in pairs2(5,(5,)))" >> log/pool.out &
j r2 "$B+spc(5,(5,))+spc(9,(4,8,9))+two(5,2)" "$T+fl(permz(C) for C in pairs2(5,(5,8)))+fl(permz(C) for C in pairs2(9,(9,)))" >> log/pool.out & wait
echo done >> log/pool.out
