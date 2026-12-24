const { chromium } = require('[REDACTED_SECRET:unix_home_path]/.local/share/mise/installs/playwright/latest/node_modules/playwright');
(async () => {
  const [url, w] = process.argv.slice(2);
  const b = await chromium.launch({ executablePath: '/usr/bin/chromium' });
  const p = await b.newPage({ viewport: { width: +w, height: 844 } });
  await p.goto(url, { waitUntil: 'networkidle' });
  await p.waitForTimeout(800);
  const r = await p.evaluate(() => {
    const vw = document.documentElement.clientWidth, out = [];
    const clipped = el => { for (let e = el.parentElement; e && e !== document.body; e = e.parentElement) { const cs = getComputedStyle(e); if (cs.overflowX !== 'visible' || cs.clip !== 'auto' && cs.position === 'absolute') return true; } return false; };
    for (const el of document.querySelectorAll('body *')) { const rc = el.getBoundingClientRect(); if (rc.right > vw + 1 && rc.width > 0 && !clipped(el)) out.push(el.tagName + '.' + el.className + ' w=' + Math.round(rc.width) + ' x=' + Math.round(rc.left) + '..' + Math.round(rc.right) + ' | ' + (el.closest('p,div,figcaption,td,li') || {}).textContent?.slice(0, 90)); }
    document.documentElement.style.overflowX = 'visible'; document.body.style.overflowX = 'visible';
    return { sw: document.documentElement.scrollWidth, out: out.slice(0, 20), n: out.length };
  });
  console.log(JSON.stringify(r, null, 1));
  await b.close();
})();
