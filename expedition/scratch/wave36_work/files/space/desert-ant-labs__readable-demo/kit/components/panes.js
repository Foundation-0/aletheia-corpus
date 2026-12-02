import { paintSwarm, setSwarm } from "./swarm.js";

function paneLabel(text) {
  const row = document.createElement("div");
  row.className = "pane-label";
  const caption = document.createElement("span");
  caption.textContent = text;
  row.append(caption);
  return row;
}

export function controlsRow(...children) {
  const row = document.createElement("div");
  row.className = "controls";
  row.append(...children);
  return row;
}

export function inputPane({ label = "Input", id } = {}) {
  const root = document.createElement("div");
  root.className = "pane";
  const labelRow = paneLabel(label);
  const textarea = document.createElement("textarea");
  if (id) textarea.id = id;
  textarea.spellcheck = false;
  textarea.setAttribute("aria-label", label);
  root.append(labelRow, textarea);
  return { root, labelRow, textarea };
}

export function outputPane({ label = "Output", placeholder = "output appears here" } = {}) {
  const root = document.createElement("div");
  root.className = "pane";
  const labelRow = paneLabel(label);
  const actions = document.createElement("span");
  actions.className = "controls";
  labelRow.append(actions);
  const out = document.createElement("div");
  out.className = "out";
  out.dataset.placeholder = placeholder;
  out.setAttribute("aria-live", "polite");
  out.setAttribute("aria-label", label);
  root.append(labelRow, out);
  return { root, labelRow, actions, out };
}

export function runButton(label) {
  const button = document.createElement("button");
  button.type = "button";
  button.className = "run-btn";
  button.textContent = label;
  return button;
}

export function ghostButton(label) {
  const button = document.createElement("button");
  button.type = "button";
  button.className = "ghost-btn";
  button.textContent = label;
  return button;
}

export function statusLine() {
  const root = document.createElement("span");
  root.className = "status";
  root.setAttribute("role", "status");
  const swarm = document.createElement("span");
  swarm.className = "swarm";
  swarm.setAttribute("aria-hidden", "true");
  const svg = document.createElementNS("http://www.w3.org/2000/svg", "svg");
  svg.setAttribute("viewBox", "0 0 24 24");
  swarm.append(svg);
  paintSwarm(svg);
  const text = document.createElement("span");
  root.append(swarm, text);
  return {
    root,
    set(message, busy = false) {
      text.textContent = message;
      setSwarm(swarm, busy);
    },
  };
}
