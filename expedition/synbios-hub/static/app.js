"use strict";
// Crystal Lattice Research Hub client. Zero dependencies; all DOM built via
// textContent (no innerHTML with data). Exact fractions arrive as "p/q" strings.
(() => {
  const $ = (id) => document.getElementById(id);
  let state = null;
  let current = null; // slice id open in drawer

  function el(tag, attrs, ...kids) {
    const n = document.createElement(tag);
    for (const [k, v] of Object.entries(attrs || {})) {
      if (k === "class") n.className = v;
      else if (k === "data") for (const [dk, dv] of Object.entries(v)) n.dataset[dk] = dv;
      else n.setAttribute(k, v);
    }
    for (const c of kids.flat()) if (c != null) n.append(c instanceof Node ? c : String(c));
    return n;
  }
  const chip = (text, cls) => el("span", { class: "chip " + (cls || "") }, text);

  async function api(path, body) {
    const opt = body === undefined ? {} : {
      method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(body),
    };
    const r = await fetch(path, opt);
    const j = await r.json();
    if (!r.ok) { const e = new Error(j.code + (j.detail ? ": " + j.detail : "")); e.code = j.code; throw e; }
    return j;
  }
  function showError(msg) { const e = $("error"); e.textContent = msg; e.hidden = !msg; }
  function showNotice(msg) { const n = $("notice"); n.textContent = msg; n.hidden = !msg; }

  // exact fraction -> percent width for display only
  function pct(fr) {
    const [p, q] = fr.split("/").map((x) => BigInt(x));
    return q === 0n ? 0 : Number((p * 1000n) / q) / 10;
  }

  function renderVectors() {
    const box = $("vector-strip");
    box.replaceChildren();
    if (!state.vectors.length) { box.append(el("p", { class: "empty" }, "No vectors yet — run seed_wave33.py")); return; }
    for (const v of state.vectors) {
      box.append(el("div", { class: "vector" },
        el("strong", {}, v.vector),
        el("div", { class: "ev", title: "Σ waggle EV V(s), exact" }, v.waggle_ev),
        el("div", { class: "meta" },
          chip(v.slices + " slice" + (v.slices === 1 ? "" : "s")),
          chip(v.open_stops + " STOP", v.open_stops ? "err" : "ok"),
          chip(backupBadge(), state.backup.backup_target === "REMOTE_SYNCED" ? "ok" : "warn"),
          ...v.workers.map((w) => chip(w, "si"))),
        el("code", { class: "fine" }, v.cells.slice(0, 3).join(" · "))));
    }
  }
  function backupBadge() {
    const b = state.backup;
    if (b.backup_target === "REMOTE_SYNCED") return "GDrive synced @ seq #" + b.seq;
    if (b.backup_target === "LOCAL_STAGE_ONLY") return "Local stage only @ #" + b.seq;
    return "No backup yet";
  }

  function hChips(h) {
    const names = { H1: "Build", H2: "Axioms", H3: "3x -I", H4: "R5", H5: "Ring-0" };
    return Object.keys(names).map((k) => chip((h[k] ? "✓ " : "· ") + names[k], h[k] ? "ok" : ""));
  }

  function card(c) {
    const b = [];
    b.push(chip(c.axiom_tier, c.axiom_tier === "Tier-0" ? "ice" : "warn"));
    if (c.lane !== "KILLED") {
      b.push(chip("V=" + c.waggle_ev, "si"));
      if (c.r5_total) b.push(chip("R5 " + c.r5_pct + "% (" + c.r5_killed + "/" + c.r5_total + ")", c.r5_killed === c.r5_total ? "ok" : "warn"));
      b.push(chip("3x -I " + (c.oracle_3x_i ? "PASS" : "—"), c.oracle_3x_i ? "ok" : ""));
      b.push(chip("quorum " + c.quorum.quorum, c.quorum.crystallized ? "ok" : "warn"));
    } else {
      b.push(chip("τ = 0", "err"));
    }
    if (c.open_stops) b.push(chip(c.open_stops + " STOP_SIGNAL", "err"));
    const kids = [el("span", { class: "t" }, c.title), el("div", { class: "badges" }, b)];
    if (c.lane === "PENDING" || c.lane === "PROVEN") kids.push(el("div", { class: "badges" }, hChips(c.h_flags)));
    if (c.lane === "KILLED") {
      for (const s of c.stop_signals) kids.push(el("code", {}, s.defect_code + " " + s.witness_sha256.slice(0, 19)));
    }
    if (c.takeaway) kids.push(el("p", {}, c.takeaway));
    kids.push(el("code", {}, c.slice_id + " · " + c.cell_sha256.slice(0, 12) + " · " + c.quorum.reason));
    const btn = el("button", { class: "card", type: "button", data: { slice: c.slice_id } }, kids);
    btn.addEventListener("click", () => openDrawer(c.slice_id));
    return btn;
  }

  function renderLanes() {
    const box = $("lanes");
    box.replaceChildren();
    for (const lane of state.lanes) {
      const col = el("section", { class: "lane", data: { lane: lane.id }, "aria-label": lane.title },
        el("h3", {}, el("span", {}, lane.title), el("span", {}, String(lane.cards.length))));
      if (!lane.cards.length) col.append(el("p", { class: "empty" },
        lane.id === "PROVEN" ? "Nothing crystallized: needs H1–H5 + ≥2 non-author blinded families + 0 open STOP_SIGNALs." : "Empty"));
      lane.cards.forEach((c) => col.append(card(c)));
      box.append(col);
    }
  }

  function renderBackup() {
    const b = state.backup, dl = $("backup");
    dl.replaceChildren();
    const rows = [["Target", b.backup_target], ["Last run", b.utc || "never"], ["Snapshot seq", b.seq ?? "—"],
      ["Hub seq", b.hub_seq], ["Manifest", b.manifest_sha256 || "—"], ["Items", b.items]];
    if (b.reason) rows.push(["Note", b.reason]);
    if (b.last_error) rows.push(["Error", b.last_error]);
    for (const [k, v] of rows) dl.append(el("dt", {}, k), el("dd", {}, String(v)));
  }

  function renderExportSelect() {
    const sel = $("export-slice"), prev = sel.value;
    sel.replaceChildren();
    for (const lane of state.lanes) for (const c of lane.cards) sel.append(el("option", { value: c.slice_id }, lane.title + " · " + c.slice_id));
    if (prev) sel.value = prev;
    loadExport();
  }
  async function loadExport() {
    const sid = $("export-slice").value, dl = $("export");
    if (!sid) return;
    try {
      const x = await api("/api/export/preview?slice_id=" + encodeURIComponent(sid));
      dl.replaceChildren();
      const rows = [["Gate", x.allowed ? "OPEN — " + x.code : "LOCKED — " + x.code], ["Quorum", x.quorum.quorum + " " + (x.quorum.quorum_families.join(", ") || "")],
        ["Axiom tier", x.axiom_tier], ["R5", x.r5], ["3x -I", x.oracle_3x_i ? "PASS" : "—"], ["Cell", x.cell_sha256.slice(0, 16)]];
      for (const [k, v] of rows) dl.append(el("dt", {}, k), el("dd", {}, String(v)));
    } catch (e) { showError(e.message); }
  }

  function renderEvents() {
    const ol = $("events");
    ol.replaceChildren(...state.events.map((e) => el("li", {},
      el("span", {}, "#" + e.seq), el("span", {}, e.kind), el("span", {}, e.slice_id || ""), el("span", {}, e.hash))));
  }

  async function refresh() {
    try {
      state = await api("/api/state");
      showError("");
      $("connection").textContent = "● Live";
      $("connection").className = "chip ok";
      $("chain").textContent = state.chain_ok ? "chain OK @ #" + state.last_seq : "CHAIN BROKEN";
      $("chain").className = "chip " + (state.chain_ok ? "ok" : "err");
      $("updated").textContent = "Updated " + new Date().toLocaleTimeString();
      renderVectors(); renderLanes(); renderBackup(); renderExportSelect(); renderEvents();
    } catch (e) {
      $("connection").textContent = "○ Offline";
      $("connection").className = "chip err";
      showError("Hub unreachable: " + e.message);
    }
  }

  // ---------------- drawer
  function findCard(sid) { for (const l of state.lanes) for (const c of l.cards) if (c.slice_id === sid) return c; return null; }

  function openDrawer(sid) {
    current = sid;
    const c = findCard(sid);
    $("drawer-title").textContent = c ? c.title : sid;
    $("drawer-sub").textContent = sid + " · " + (c ? c.repo_scope : "");
    const ts = $("as-task");
    if (!ts.options.length) state.policy.task_classes.forEach((t) => ts.append(el("option", { value: t }, t)));
    $("assign-result").hidden = true;
    $("drawer").hidden = false; $("drawer-backdrop").hidden = false;
    syncKind(); loadPriors();
    $("as-kind").focus();
  }
  function closeDrawer() { $("drawer").hidden = true; $("drawer-backdrop").hidden = true; current = null; }

  function syncKind() {
    const k = $("as-kind").value;
    $("f-cli").hidden = k !== "CLI_PEER";
    $("f-k").hidden = k !== "MITOSIS_TOURNAMENT";
    $("f-note").hidden = k === "CLI_PEER" || k === "MITOSIS_TOURNAMENT";
  }

  async function loadPriors() {
    if (!current) return;
    try {
      const p = await api("/api/priors?slice_id=" + encodeURIComponent(current) + "&task_class=" + encodeURIComponent($("as-task").value));
      const tb = $("priors");
      tb.replaceChildren(...Object.entries(p.weights).map(([f, w]) => el("tr", {},
        el("td", {}, f), el("td", {}, w), el("td", { class: "barcell" }, barEl(w)))));
      $("prior-bounds").textContent = "Anti-monoculture bounds w ∈ [" + p.bounds[0] + ", " + p.bounds[1] + "]" + (p.ml_sensitive ? " · ML/restricted scope detected" : "");
      const cli = $("as-cli"), prev = cli.value;
      cli.replaceChildren();
      for (const prof of state.policy.profiles) {
        const blocked = p.blocked_profiles[prof];
        const o = el("option", { value: prof }, prof + (blocked ? " — " + blocked : " (" + p.eligible_profiles[prof] + ")"));
        if (blocked) o.disabled = true;
        cli.append(o);
      }
      if (prev && !p.blocked_profiles[prev]) cli.value = prev;
      const ul = $("blocked");
      ul.replaceChildren(...Object.entries(p.blocked_profiles).map(([k, v]) => el("li", {}, k + ": " + v)),
        el("li", {}, "grok: GROK_DISABLED (not offered)"));
    } catch (e) { showError(e.message); }
  }
  function barEl(w) { const d = el("div", { class: "bar" }); d.style.width = pct(w) + "%"; return d; }

  async function submitAssign(ev) {
    ev.preventDefault();
    const kind = $("as-kind").value;
    const target = {};
    if (kind === "CLI_PEER") target.cli_profile = $("as-cli").value;
    if (kind === "MITOSIS_TOURNAMENT") { target.mitosis_k = parseInt($("as-k").value, 10); target.use_triangular_priors = true; }
    if (kind === "PI_NOTE" || kind === "NEON_INSIGHT_POD") target.pi_note_markdown = $("as-note").value;
    const body = { slice_id: current, assignment_kind: kind, task_class: $("as-task").value, target,
      fuel_cap: { max_turns: parseInt($("as-turns").value, 10), max_wall_sec: parseInt($("as-wall").value, 10) } };
    const out = $("assign-result");
    try {
      const r = await api("/api/slices/assign", body);
      out.className = "notice";
      out.textContent = "Assigned " + r.assignment_kind + " · blob " + r.blob_sha256.slice(0, 12) + " · seq #" + r.seq +
        (r.families ? " · families: " + r.families.join(", ") : "") + (r.family ? " · family: " + r.family : "");
      showNotice("Assignment recorded; debounced backup queued.");
      refresh();
    } catch (e) {
      out.className = "notice error";
      out.textContent = "Refused (fail-closed): " + e.message;
    }
    out.hidden = false;
  }

  async function runBackup() {
    const b = $("backup-run");
    b.disabled = true;
    try { const r = await api("/api/backup/run", {}); showNotice("Backup " + r.backup_target + " · manifest " + r.manifest_sha256.slice(0, 16)); refresh(); }
    catch (e) { showError("Backup failed: " + e.message); }
    finally { b.disabled = false; }
  }

  document.addEventListener("DOMContentLoaded", () => {
    $("refresh").addEventListener("click", refresh);
    $("backup-run").addEventListener("click", runBackup);
    $("export-slice").addEventListener("change", loadExport);
    $("drawer-close").addEventListener("click", closeDrawer);
    $("drawer-backdrop").addEventListener("click", closeDrawer);
    document.addEventListener("keydown", (e) => { if (e.key === "Escape" && current) closeDrawer(); });
    $("as-kind").addEventListener("change", syncKind);
    $("as-task").addEventListener("change", loadPriors);
    $("assign-form").addEventListener("submit", submitAssign);
    refresh();
    setInterval(() => { if (!current) refresh(); }, 5000);
  });
})();
