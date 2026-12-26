const { chromium } = require('[REDACTED_SECRET:unix_home_path]/.local/share/mise/installs/playwright/latest/node_modules/playwright');
(async () => {
  const [url, w] = process.argv.slice(2);
  const b = await chromium.launch({ executablePath: '/usr/bin/chromium' });
  const p = await b.newPage({ viewport: { width: +w, height: 844 } });
  await p.goto(url, { waitUntil: 'networkidle' });
  await p.evaluate(async () => { const H = document.documentElement.scrollHeight; for (let y = 0; y < H; y += 700) { window.scrollTo(0, y); await new Promise(r => setTimeout(r, 40)); } window.scrollTo(0, 0); }); await p.waitForTimeout(600); await p.evaluate(() => { document.documentElement.style.overflowX='visible'; document.body.style.overflowX='visible'; });
  const r = await p.evaluate(() => {
    const de = document.documentElement, res = {base: de.scrollWidth};
    for (const sel of ['.katex-mathml', '.tscroll', '.mathd', '#tip', '.toc', 'header', 'figure.fig', 'figure.tbl', '.totop', '.refs', '.abstract', '.theorem,.proposition', 'article p', '.head', '.katex', 'figure.tbl:nth-of-type(n)', '.toc ol ol', 'main', 'footer', '.layout', 'article']) {
      const els = [...document.querySelectorAll(sel)]; const old = els.map(e => e.style.display);
      els.forEach(e => e.style.display = 'none'); res[sel] = de.scrollWidth; els.forEach((e, i) => e.style.display = old[i]);
    }
    return res;
  });
  console.log(JSON.stringify(r));
  await b.close();
})();
