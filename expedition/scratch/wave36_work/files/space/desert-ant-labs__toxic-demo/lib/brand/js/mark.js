/* The Desert Ant Labs mark as markup: the brand mark, and the SVGs the loaders
 * animate. Figma: Branding / da-logo-mark, seven cells on a 40x38 plate.
 * Framework-free string helpers; paste the output into any HTML.
 *
 * Keep in step: desert-ant-swift renders the same plate, cells, and loaders
 * natively (Sources/DesertAntUI/Mark.swift, Loaders.swift). A change to the
 * geometry or a loader here needs the same change there. */

export const MARK_SVG = "<svg viewBox=\"0 0 40 38\" width=\"23\" height=\"22\" aria-hidden=\"true\" focusable=\"false\"><rect class=\"brandmark-mark-bg\" width=\"40\" height=\"38\" rx=\"9\"/><g class=\"brandmark-mark-fg\"><path d=\"M17.9 7.5H22.1V30.5H17.9Z M22.1 16.72H26.3V21.15H22.1Z M13.7 16.72H17.9V21.15H13.7Z M26.3 12.43H30.5V16.85H26.3Z M9.5 12.43H13.7V16.85H9.5Z M26.3 21.15H30.5V25.57H26.3Z M9.5 21.15H13.7V25.57H9.5Z\"/></g></svg>";

export const LOADER_SVG = "<svg viewBox=\"0 0 40 38\" aria-hidden=\"true\"><rect class=\"loader-plate\" width=\"40\" height=\"38\" rx=\"9\"/><g class=\"loader-mark\"><rect class=\"loader-cell\" data-cell=\"0\" x=\"17.9\" y=\"7.5\" width=\"4.2\" height=\"23\"/><rect class=\"loader-cell\" data-cell=\"1\" x=\"9.5\" y=\"12.43\" width=\"4.2\" height=\"4.42\"/><rect class=\"loader-cell\" data-cell=\"2\" x=\"26.3\" y=\"12.43\" width=\"4.2\" height=\"4.42\"/><rect class=\"loader-cell\" data-cell=\"3\" x=\"13.7\" y=\"16.72\" width=\"4.2\" height=\"4.43\"/><rect class=\"loader-cell\" data-cell=\"4\" x=\"22.1\" y=\"16.72\" width=\"4.2\" height=\"4.43\"/><rect class=\"loader-cell\" data-cell=\"5\" x=\"9.5\" y=\"21.15\" width=\"4.2\" height=\"4.42\"/><rect class=\"loader-cell\" data-cell=\"6\" x=\"26.3\" y=\"21.15\" width=\"4.2\" height=\"4.42\"/></g></svg>";

export const LOADER_GRID_SVG = "<svg viewBox=\"0 0 40 38\" aria-hidden=\"true\"><rect class=\"loader-plate\" width=\"40\" height=\"38\" rx=\"9\"/><g class=\"loader-grid\"><rect class=\"loader-px\" data-px=\"0-0\" x=\"9.5\" y=\"7.5\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px\" data-px=\"1-0\" x=\"13.7\" y=\"7.5\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px is-mark\" data-px=\"2-0\" x=\"17.9\" y=\"7.5\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px\" data-px=\"3-0\" x=\"22.1\" y=\"7.5\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px\" data-px=\"4-0\" x=\"26.3\" y=\"7.5\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px is-mark\" data-px=\"0-1\" x=\"9.5\" y=\"12.1\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px\" data-px=\"1-1\" x=\"13.7\" y=\"12.1\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px is-mark\" data-px=\"2-1\" x=\"17.9\" y=\"12.1\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px\" data-px=\"3-1\" x=\"22.1\" y=\"12.1\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px is-mark\" data-px=\"4-1\" x=\"26.3\" y=\"12.1\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px\" data-px=\"0-2\" x=\"9.5\" y=\"16.7\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px is-mark\" data-px=\"1-2\" x=\"13.7\" y=\"16.7\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px is-mark\" data-px=\"2-2\" x=\"17.9\" y=\"16.7\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px is-mark\" data-px=\"3-2\" x=\"22.1\" y=\"16.7\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px\" data-px=\"4-2\" x=\"26.3\" y=\"16.7\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px is-mark\" data-px=\"0-3\" x=\"9.5\" y=\"21.3\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px\" data-px=\"1-3\" x=\"13.7\" y=\"21.3\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px is-mark\" data-px=\"2-3\" x=\"17.9\" y=\"21.3\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px\" data-px=\"3-3\" x=\"22.1\" y=\"21.3\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px is-mark\" data-px=\"4-3\" x=\"26.3\" y=\"21.3\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px\" data-px=\"0-4\" x=\"9.5\" y=\"25.9\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px\" data-px=\"1-4\" x=\"13.7\" y=\"25.9\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px is-mark\" data-px=\"2-4\" x=\"17.9\" y=\"25.9\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px\" data-px=\"3-4\" x=\"22.1\" y=\"25.9\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/><rect class=\"loader-px\" data-px=\"4-4\" x=\"26.3\" y=\"25.9\" width=\"3.9\" height=\"4.3\" rx=\"0.6\"/></g></svg>";

export const MARK_LOADERS = ["drop", "chase", "spin", "orbit"];
export const GRID_LOADERS = ["fill", "fill-spiral", "fill-rise", "twinkle", "emerge", "emerge-slow", "emerge-drift", "emerge-sparse", "emerge-sparse-fast", "tetris", "tetris-clear"];
export const LOADERS = [...MARK_LOADERS, ...GRID_LOADERS];
export const DEFAULT_LOADER = "fill-spiral";   /* the preferred loader: the square winds in from the outside, the mark reads inside it */

/** `<span class="loader loader--{variant}">` with the right SVG inside. `extra` adds classes such as `loader--sm`. */
export function loader(variant = DEFAULT_LOADER, extra = "") {
  const svg = GRID_LOADERS.includes(variant) ? LOADER_GRID_SVG : LOADER_SVG;
  return `<span class="loader loader--${variant}${extra ? " " + extra : ""}" role="status" aria-label="Loading">${svg}</span>`;
}

/** The mark with the wordmark. `variant`: "brandmark--lg", "is-inverted", "is-isolated", or a combination. */
export function brandmark({ href = "/", variant = "", name = "Desert Ant Labs" } = {}) {
  const tag = href ? "a" : "span";
  const attrs = href ? ` href="${href}" aria-label="${name} home"` : "";
  return `<${tag} class="brandmark${variant ? " " + variant : ""}"${attrs}>${MARK_SVG}<span class="brandmark-name">${name}</span></${tag}>`;
}
