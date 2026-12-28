getpage(){
date -u '+%FT%TZ' > "$1.time"
curl -L -sS --max-time 30 --retry 1 -o "$1" -D "$1.headers" -w "%{response_code} %{size_download} %{url_effective}\n" "$2" | tee "$1.info"
}
for name in Andw ternary-1 quaternary-1 binary-1; do getpage "$name" "https://aeb.win.tue.nl/codes/$name.html"; done
getpage index 'https://aeb.win.tue.nl/codes/'
getpage grassl https://www.codetables.de/
for q in 2 3 4 5 7; do getpage "l$q" "https://www.codetables.de/BKLC/BKLC.php?q=$q&n=60&k=12"; done
getpage quantum "https://www.codetables.de/QECC/QECC.php?q=4&n=60&k=12"
