document.querySelectorAll('.diagram img').forEach(image => {
  const frame = image.parentElement;
  const button = document.createElement('button');
  button.title = image.closest('article').lang === 'zh-CN' ? '点按放大或还原' : 'Zoom in or out';
  button.setAttribute('aria-pressed', 'false');
  image.replaceWith(button);
  button.append(image);
  button.addEventListener('click', event => {
    const position = event.detail ? event.offsetX / image.clientWidth : 0.5;
    button.setAttribute('aria-pressed', String(button.getAttribute('aria-pressed') !== 'true'));
    frame.scrollLeft = position * button.offsetWidth - frame.clientWidth / 2;
  });
});

const charts = JSON.parse(document.getElementById('rounds').textContent);
for (const metric of ['wins', 'elo']) {
  const figures = document.querySelectorAll('.go-figure[data-metric="' + metric + '"]');
  const draw = [...figures].map(figure => setupChart(figure, charts[metric], select));
  function select(name) { draw.forEach(update => update(name)); }
  select(Object.keys(charts[metric])[0]);
}

function setupChart(figure, opponents, selectOpponent) {
  const metric = figure.dataset.metric;
  const elo = metric === 'elo';
  const top = elo ? 2000 : 32;
  const position = v => 100 * v / top;
  const rating = x => x === null ? '—' : x.toLocaleString('en-US');
  const lang = figure.closest('article').lang;
  const zh = lang === 'zh-CN';
  const panel = figure.querySelector('.go-chart');
  const choices = panel.querySelector('.opponents');
  const box = panel.querySelector('.inspect');
  const tag = box.querySelector('output');
  const legend = panel.querySelectorAll('.go-key b');
  const lines = panel.querySelectorAll('path');
  const baseline = panel.querySelector('line');
  let n = 100;
  let series;

  for (const name of Object.keys(opponents)) {
    const label = document.createElement('label');
    const radio = document.createElement('input');
    radio.type = 'radio';
    radio.name = metric + '-opponent-' + lang;
    radio.value = name;
    radio.addEventListener('change', () => selectOpponent(name));
    label.append(radio, name);
    choices.append(label);
  }
  function ticks(axis, step, end, unit) {
    const row = panel.querySelector(axis);
    for (let i = 0; i <= end; i += step) {
      const tick = document.createElement('span');
      tick.textContent = i + unit;
      tick.style[axis === '.go-y' ? 'bottom' : 'left'] = (100 * i / end) + '%';
      row.append(tick);
    }
  }
  if (elo) ticks('.go-y', 400, top, '');
  else ticks('.go-y', 20, 100, '%');
  ticks('.go-x', 50, 300, '');

  function reference(name) {
    const line = document.createElement('div');
    line.className = 'go-ref';
    line.title = name;
    const label = document.createElement('span');
    label.textContent = name.replace('Leela Zero', 'Leela').replace(/ (500|10|S65M)$/, '');
    label.append(document.createElement('b'));
    line.append(label);
    box.prepend(line);
    return line;
  }

  function place(line, score) {
    line.hidden = score === null;
    line.style.bottom = position(score) + '%';
    line.querySelector('b').textContent = rating(score);
  }

  let directLabel;
  if (elo) {
    for (const [name, score] of Object.entries(charts.opponentElo)) place(reference(name), score);
    directLabel = reference('6.3 direct');
    directLabel.classList.add('direct');
  }

  function inspect(index, show = true) {
    n = Math.round(Math.max(0, Math.min(300, index)));
    const values = series.map(s => s.values[n]);
    const labels = values.map(v => elo ? rating(v) : v + '/32');
    const iteration = zh ? '第 ' + n + ' 轮' : 'Iteration ' + n;
    box.setAttribute('aria-valuenow', n);
    box.setAttribute('aria-valuetext', iteration + ', 6.3 Astra ' + labels[0] + ', 6.2 Astra ' + labels[1]);
    tag.hidden = !show;
    tag.style.setProperty('--progress', (100 * n / 300) + '%');
    tag.classList.toggle('flip', n > 150);
    tag.querySelector('b').textContent = iteration;
    tag.querySelectorAll('strong').forEach((el, i) => { el.textContent = labels[i]; });
    tag.querySelectorAll('i').forEach((dot, i) => {
      dot.hidden = values[i] === null;
      dot.style.bottom = position(values[i]) + '%';
    });
  }
  const locate = e => {
    const r = box.getBoundingClientRect();
    inspect((e.clientX - r.left) * 300 / r.width);
  };
  box.lang = lang;
  box.addEventListener('pointermove', locate);
  box.addEventListener('pointerdown', locate);
  box.addEventListener('pointerleave', e => { if (e.pointerType !== 'touch') tag.hidden = true; });
  box.addEventListener('pointercancel', () => { tag.hidden = true; });
  box.addEventListener('focus', () => inspect(n));
  box.addEventListener('blur', () => { tag.hidden = true; });
  box.addEventListener('keydown', e => {
    if (e.key === 'Escape') { tag.hidden = true; return; }
    const targets = {ArrowLeft:n-1, ArrowDown:n-1, ArrowRight:n+1, ArrowUp:n+1, PageUp:n+10, PageDown:n-10, Home:0, End:300};
    if (Object.hasOwn(targets, e.key)) {e.preventDefault(); inspect(targets[e.key]);}
  });

  return name => {
    const data = opponents[name];
    series = data.series;
    choices.querySelectorAll('input').forEach(radio => { radio.checked = radio.value === name; });
    const opponent = zh && name === 'All three' ? '三个对手' : name;
    const unit = elo ? 'Elo' : (zh ? '胜局数' : 'wins');
    box.setAttribute('aria-label', zh ? '逐轮查看对' + opponent + '的' + unit : unit + ' against ' + opponent + ' by iteration');
    // A run of zero wins has no finite Elo. Restart the path at the next estimate.
    const path = values => values.map((v, x) => {
      if (v === null) return '';
      const cmd = x && values[x - 1] !== null ? 'L' : 'M';
      return cmd + x + ',' + (100 - position(v)).toFixed(3);
    }).join('');
    series.forEach(({values}, i) => {
      let curve = values;
      if (!elo) {
        lines[i].setAttribute('d', path(values));
        // Never include the untrained player in the moving average.
        let sum = 0;
        curve = values.map((w, t) => {
          if (!t) return w;
          sum += w - (t > 10 ? values[t - 10] : 0);
          return sum / Math.min(t, 10);
        });
      }
      lines[i + 2].setAttribute('d', path(curve));
    });
    const {wins, games, elo: score} = data.direct;
    if (elo) {
      [...series.map(s => s.test), data.direct].forEach((test, i) => {
        legend[i].textContent = rating(test.elo);
        legend[i].title = test.wins + '/' + test.games;
      });
      panel.querySelectorAll('.go-ref').forEach(el => el.classList.toggle('active', el.title === name));
      place(directLabel, score);
    } else {
      panel.querySelectorAll('.go-test span').forEach((el, i) => {
        const {wins, games} = series[i].test;
        el.querySelector('strong').textContent = (100 * wins / games).toFixed(1) + '%';
        el.querySelector('small').textContent = wins + '/' + games;
      });
      panel.querySelector('.direct b').textContent = (100 * wins / games) + '% (' + wins + '/' + games + ')';
    }
    const level = elo ? score : wins;
    baseline.style.display = level === null ? 'none' : '';
    baseline.setAttribute('y1', 100 - position(level));
    baseline.setAttribute('y2', 100 - position(level));
    inspect(n, false);
    figure.querySelector('img').hidden = true;
    panel.hidden = figure.querySelector('figcaption').hidden = false;
  };
}
