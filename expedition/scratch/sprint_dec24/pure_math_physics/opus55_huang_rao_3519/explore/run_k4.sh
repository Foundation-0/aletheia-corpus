#!/bin/bash
for n in $(seq $2 $3); do ./csearch/junta_bnb $1 $n | head -1; done
