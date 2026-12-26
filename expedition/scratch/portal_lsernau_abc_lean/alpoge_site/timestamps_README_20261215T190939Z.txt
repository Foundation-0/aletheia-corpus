RFC 3161 timestamps for the final verification of the Alpöge–Anonymous–Claude Lean proofs (the readable edition,
https://github.com/AndrewVSutherland/alpoge-anon-claude).

MANIFEST.sha256   first lines: the git trees of projects/, statements/ and original/ in the published repository; then
                  the sha256 of every result file, log and
                  export (compressed .zst) of the final run, with paths <project>/... as on the machine that ran it.
request.tsq       the timestamp request: the sha256 of MANIFEST.sha256 and nothing else was sent to the authorities.
digicert.tsr      signed response from http://timestamp.digicert.com
sectigo.tsr       signed response from http://timestamp.sectigo.com

To check a response against the manifest:
  openssl ts -verify -data MANIFEST.sha256 -in digicert.tsr -CApath /etc/ssl/certs
  openssl ts -reply -in digicert.tsr -text        # shows the signed time
To check the repository:  git rev-parse HEAD:projects   (and statements, original) in a clone, and compare with the
                          first lines of the manifest.
