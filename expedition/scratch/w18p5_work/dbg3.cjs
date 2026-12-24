const { chromium } = require('[REDACTED_SECRET:unix_home_path]/.local/share/mise/installs/playwright/latest/node_modules/playwright');
(async () => {
  const [url, w] = process.argv.slice(2);
  const b = await chromium.launch({ executablePath: '/usr/bin/chromium' });
  const p = await b.newPage({ viewport: { width: +w, height: 844 } });
  await p.goto(url, { waitUntil: 'networkidle' });
  await p.waitForTimeout(800);
  const r = await p.evaluate(() => {
    const de = document.documentElement, res = {base: de.scrollWidth};
    for (const sel of ['.katex-mathml', '.tscroll', '.mathd', '#tip', '.toc', 'header', 'figure.fig', 'figure.tbl', '.totop', '.refs', '.abstract', '.theorem,.proposition', 'article p', '.head']) {
      const els = [...document.querySelectorAll(sel)]; const old = els.map(e => e.style.display);
      els.forEach(e => e.style.display = 'none'); res[sel] = de.scrollWidth; els.forEach((e, i) => e.style.display = old[i]);
    }
    return res;
  });
  console.log(JSON.stringify(r));
  await b.close();
})();
