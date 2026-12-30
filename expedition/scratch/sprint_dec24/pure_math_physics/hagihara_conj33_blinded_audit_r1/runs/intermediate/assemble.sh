set -eu
s=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hagihara_conj33_blinded_r1
p=$1
(
cd runs/edits
sha256sum CLAIMS_SPEC.md CONJECTURES_WAVE2_REPORT.md PRIOR_ART_WAVE2.md R4.json build_cert.py cert/wave2_certificate.json independent_recheck.py mutate_wave2_exact.py run_R4.sh verify_wave2_exact.py > SHA256SUMS
sha256sum SHA256SUMS
)
(
for file in CONJECTURES_WAVE2_REPORT.md PRIOR_ART_WAVE2.md independent_recheck.py run_R4.sh verify_wave2_exact.py SHA256SUMS;do
 diff -u --label "a/$file" --label "b/$file" "$s/$file" "runs/edits/$file" || [ $? = 1 ]
done
) > candidate_hardening.patch
test ! -e "$p"
cp -R "$s" "$p"
chmod -R u+w "$p"
patch --batch --fuzz=0 -p1 -d "$p" < candidate_hardening.patch
diff -qr runs/edits "$p"
(cd "$p" && sha256sum -c SHA256SUMS)
