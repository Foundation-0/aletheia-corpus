/* Design-principle diagrams, drawn natively for the site (1 px lines, site colour tokens, true-size text).
   Each diagram is two panels side by side that stack on narrow screens. Colours come from CSS classes in
   styles.css (.dg-*), so the drawings follow the light and dark themes. */
(function () {
  // Panels are drawn 320 units wide (the panel's centre line is at C): narrow enough that text stays readable when two
  // panels sit side by side on a phone or in an image.
  var W = 320, C = W / 2;

  function svg(id, h, label, body) {
    return '<svg viewBox="0 0 ' + W + ' ' + h + '" role="img" aria-label="' + label + '">' +
      '<defs>' +
      '<marker id="' + id + '-a" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">' +
      '<path d="M0 0 L10 5 L0 10 Z" class="dg-head-ink"/></marker>' +
      '<marker id="' + id + '-g" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">' +
      '<path d="M0 0 L10 5 L0 10 Z" class="dg-head-good"/></marker>' +
      '</defs>' + body(id) + '</svg>';
  }
  function arrow(id, x1, y1, x2, y2, cls, both) {
    var m = cls && cls.indexOf('good') >= 0 ? id + '-g' : id + '-a';
    return '<line x1="' + x1 + '" y1="' + y1 + '" x2="' + x2 + '" y2="' + y2 + '" class="' + (cls || 'dg-line') + '"' +
      (both ? ' marker-start="url(#' + m + ')"' : '') + ' marker-end="url(#' + m + ')"/>';
  }
  function box(x, y, w, h, text, cls) {
    return '<rect x="' + x + '" y="' + y + '" width="' + w + '" height="' + h + '" rx="4" class="' + (cls || 'dg-box') + '"/>' +
      '<text x="' + (x + w / 2) + '" y="' + (y + h / 2 + 4.5) + '" class="dg-t" text-anchor="middle">' + text + '</text>';
  }
  function circle(cx, cy, r, lines) {
    var out = '<circle cx="' + cx + '" cy="' + cy + '" r="' + r + '" class="dg-node"/>';
    var y0 = cy + 4.5 - (lines.length - 1) * 8;
    lines.forEach(function (l, i) { out += '<text x="' + cx + '" y="' + (y0 + i * 16) + '" class="dg-t" text-anchor="middle">' + l + '</text>'; });
    return out;
  }
  // Prompt box (both panels the same size), centred, with one or two lines of quoted text under a PROMPT label.
  function prompt(lines) {
    var w = 214, out = '<rect x="' + (C - w / 2) + '" y="16" width="' + w + '" height="72" rx="4" class="dg-box-plain"/>' +
      '<text x="' + C + '" y="35" class="dg-label" text-anchor="middle">PROMPT</text>';
    var y0 = lines.length === 1 ? 64 : 56;
    lines.forEach(function (l, i) {
      out += '<text x="' + C + '" y="' + (y0 + i * 18) + '" class="dg-t" text-anchor="middle">' + (i === 0 ? '“' : '') + l +
        (i === lines.length - 1 ? '”' : '') + '</text>';
    });
    return out;
  }
  function diamond(cx, cy, text) {
    return '<path d="M' + (cx - 64) + ' ' + cy + ' L' + cx + ' ' + (cy - 26) + ' L' + (cx + 64) + ' ' + cy + ' L' + cx + ' ' + (cy + 26) + ' Z" class="dg-box"/>' +
      '<text x="' + cx + '" y="' + (cy + 4.5) + '" class="dg-t" text-anchor="middle">' + text + '</text>';
  }
  function panel(kind, title, svgHtml) {
    return '<div class="dg-panel dg-' + kind + '"><div class="dg-title"><span class="dg-sq"></span>' + title + '</div>' + svgHtml + '</div>';
  }

  // Open-ended tasks: a specific directive fixes the approach; an open-ended task leaves the agent to choose one.
  var directive = '<div class="dg">' +
    panel('bad', 'Specific directive', svg('dgd1', 312, 'The prompt names one approach, Implement Muon; the agent implements it, then loss is measured.', function (id) {
      return prompt(['Implement Muon optimizer']) +
        arrow(id, C, 88, C, 106) + circle(C, 134, 26, ['Agent']) +
        arrow(id, C, 160, C, 182) + box(C - 65, 184, 130, 36, 'Implement Muon') +
        arrow(id, C, 220, C, 242) + diamond(C, 270, 'Measure loss');
    })) +
    panel('good', 'Open-ended task', svg('dgd2', 312, 'The prompt only says minimize loss, changing only the optimizer; the agent chooses among many possible approaches, then loss is measured.', function (id) {
      var xs = [C - 120, C - 60, C, C + 60, C + 120], out = prompt(['Minimize loss, changing', 'only the optimizer']) +
        arrow(id, C, 88, C, 106) + circle(C, 134, 26, ['Agent']);
      xs.forEach(function (x) {
        var chosen = x === C;
        // Start each path on the agent circle's edge (centre C,134, radius 26), pointing at its option.
        var dx = x - C, dy = 184 - 134, len = Math.sqrt(dx * dx + dy * dy);
        var sx = C + 27 * dx / len, sy = 134 + 27 * dy / len;
        // The chosen path is a solid green arrow; the paths not taken are grey dashed arrows.
        out += arrow(id, sx.toFixed(1), sy.toFixed(1), x, 184, chosen ? 'dg-good-solid' : 'dg-line dg-dash');
        out += '<rect x="' + (x - 14) + '" y="186" width="28" height="28" rx="4" class="' + (chosen ? 'dg-pick' : 'dg-opt') + '"/>';
        out += chosen ? '<path d="M' + (x - 7) + ' 200 L' + (x - 2) + ' 205 L' + (x + 7) + ' 195" class="dg-check"/>'
          : '<text x="' + x + '" y="205" class="dg-q" text-anchor="middle">?</text>';
      });
      return out + arrow(id, C, 214, C, 242) + diamond(C, 270, 'Measure loss');
    })) + '</div>';

  // Multi-step agentic post-training: the student works in an environment (read, write, run tests), unlike PostTrainBench.
  function postTrain(id, agentic) {
    var out = circle(C, 44, 34, ['Teacher', 'agent']) + arrow(id, C, 78, C, 98) +
      '<rect x="6" y="100" width="' + (W - 12) + '" height="216" rx="6" class="dg-group"/>' +
      '<text x="18" y="123" class="dg-group-label">POST-TRAINING</text>' +
      box(12, 152, 96, 34, 'Instructions') + arrow(id, 108, 169, 124, 169) +
      circle(C, 169, 34, ['Student', 'agent']) + arrow(id, C + 35, 169, W - 107, 169) + box(W - 106, 152, 94, 34, 'Output');
    if (agentic) {
      out += arrow(id, C, 205, C, 260, 'dg-good-solid', true) +
        '<text x="' + (C + 14) + '" y="222" class="dg-good-label">read files</text>' +
        '<text x="' + (C + 14) + '" y="236" class="dg-good-label">write files</text>' +
        '<text x="' + (C + 14) + '" y="250" class="dg-good-label">run tests</text>' +
        box(C - 52, 262, 104, 34, 'Environment');
    } else {
      out += '<g class="dg-dim">' + arrow(id, C, 205, C, 260, 'dg-line dg-dash', true) + box(C - 52, 262, 104, 34, 'Environment') + '</g>' +
        '<path d="M' + (C - 8) + ' 224 L' + (C + 8) + ' 240 M' + (C + 8) + ' 224 L' + (C - 8) + ' 240" class="dg-x"/>';
    }
    return out;
  }
  var posttrain = '<div class="dg">' +
    panel('bad', 'PostTrainBench', svg('dgp1', 330, 'A teacher agent post-trains a student agent that maps instructions to an output without using an environment.', function (id) { return postTrain(id, false); })) +
    panel('good', 'Agentic post-train', svg('dgp2', 330, 'A teacher agent post-trains a student agent that reads files, writes files and runs tests in an environment while producing its output.', function (id) { return postTrain(id, true); })) +
    '</div>';

  // Express raw values relative to the reference to illustrate the window in either direction.
  function rewardPanel(lower) {
    var zero = lower ? 100 / 0.7 : 70, cap = 100 + (100 - zero) / 2;
    var min = lower ? 70 : 60, max = lower ? 155 : 125;
    function X(p) { return 56 + (p - min) / (max - min) * 332; }
    function Y(r) { return 220 - r * 1.2; }
    function percent(p) { return Math.round(p * 10) / 10 + '%'; }
    var label = 'Without a stronger baseline, ' + percent(zero) + ' of the reference earns zero points, 100% earns 100 points and ' + percent(cap) + ' earns 150 points.';
    var s = '<svg viewBox="0 0 420 286" role="img" aria-label="' + label + '">';
    [0, 50, 100, 150].forEach(function (r) {
      s += '<line x1="56" x2="388" y1="' + Y(r) + '" y2="' + Y(r) + '" class="rc-grid"/>' +
        '<text x="46" y="' + (Y(r) + 4) + '" class="rc-tick" text-anchor="end">' + r + '</text>';
    });
    s += '<path d="M56 26V220H398" class="rc-axis" fill="none"/>' +
      '<text x="56" y="18" class="rc-label">Points</text>' +
      '<text x="222" y="274" class="rc-label" text-anchor="middle">Raw score relative to the reference</text>';
    var pts = [[lower ? max : min, 0], [zero, 0], [100, 100], [cap, 150], [lower ? min : max, 150]];
    s += '<polyline points="' + pts.map(function (q) { return X(q[0]) + ',' + Y(q[1]); }).join(' ') + '" class="rc-line"/>';
    pts.slice(1, 4).forEach(function (q, i) {
      var x = X(q[0]), y = Y(q[1]);
      var left = !lower && i < 2; // Keep the cutoff and reference labels above the rising line.
      s += '<line x1="' + x + '" x2="' + x + '" y1="' + y + '" y2="220" class="rc-guide"/>' +
        '<circle cx="' + x + '" cy="' + y + '" r="5.5" class="rc-dot"/>' +
        '<text x="' + x + '" y="241" class="rc-tick" text-anchor="middle">' + percent(q[0]) + '</text>' +
        '<text x="' + (x + (left ? -8 : 12)) + '" y="' + (y - 10) + '"' + (left ? ' text-anchor="end"' : '') +
        ' class="rc-note">' + ['Cutoff', 'Reference', 'Cap'][i] + '</text>';
    });
    return '<div class="dg-panel"><div class="dg-title">' + (lower ? 'Lower is better · time, loss' : 'Higher is better · accuracy') +
      '</div>' + s + '</svg></div>';
  }
  var reward = '<div class="dg">' + rewardPanel(false) + rewardPanel(true) + '</div>';

  window.FRSI_DIAGRAMS = { directive: directive, posttrain: posttrain, reward: reward };
})();
