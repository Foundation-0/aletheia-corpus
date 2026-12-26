for gist in 40e4370b0648aba89dd995fc16620e45 46373d635b965ddc0b5240a143ed8139 ba9e73dc824c41588c7fa0c2e5241640 d26c127e34e8e6e933eb2f95b1d16801;do
gh api "gists/$gist" --jq 'select(.public==true)|.files[].content' >"$C/$gist.gist"
echo "$gist"
wc -c "$C/$gist.gist"
grep -inE 'norm|sum_|frac|sin\(|∑|⊗|≔|\+| = ' "$C/$gist.gist"|head -4 |cut -c1-140
done
