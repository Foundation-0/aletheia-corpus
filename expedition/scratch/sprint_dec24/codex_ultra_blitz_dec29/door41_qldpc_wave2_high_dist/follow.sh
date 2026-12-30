#!/bin/bash
set -eu
source env.sh
mode=$1
for s in 79-16-7 53-7-7 47-5-5 55-7-5 62-9-5;do
 while ! [ -s patches/$s.patch ];do sleep 3;done
 if [ "$mode" = board ];then
   python3 track.py "$s"
 else
   bash checks.sh "$mode" "$s"
 fi
done
