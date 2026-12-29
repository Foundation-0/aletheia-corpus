#!/bin/bash
# runpar.sh N cmdfile : run lines in parallel, N at a time, print outputs in order
i=0; d=$(mktemp -d); while read -r l; do i=$((i+1)); echo "$i	$l"; done < $2 | xargs -P $1 -d '\n' -I{} bash -c 'x="{}"; n=${x%%	*}; c=${x#*	}; timeout 55 $c > '$d'/$n 2>&1; echo "rc=$?" >> '$d'/$n'; for f in $(ls $d | sort -n); do cat $d/$f; done; rm -r $d
