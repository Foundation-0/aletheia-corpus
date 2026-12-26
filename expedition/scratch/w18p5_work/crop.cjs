const { chromium } = require('[REDACTED_SECRET:unix_home_path]/.local/share/mise/installs/playwright/latest/node_modules/playwright');
(async () => {
  const [base, out] = process.argv.slice(2);
  const b = await chromium.launch({ executablePath: '/usr/bin/chromium' });
  for (const [vn, w, h] of [['desktop', 1440, 900], ['mobile', 390, 844]]) {
    const p = await b.newPage({ viewport: { width: w, height: h }, deviceScaleFactor: vn === 'mobile' ? 2 : 1 });
    await p.goto(base, { waitUntil: 'networkidle' });
    await p.evaluate(() => document.querySelectorAll('img[loading=lazy]').forEach(i => i.loading = 'eager'));
    await p.waitForTimeout(800);
    await p.locator('#paper').screenshot({ path: `${out}/home_${vn}_paper-band.png` });
    await p.close();
  }
  await b.close();
})();
