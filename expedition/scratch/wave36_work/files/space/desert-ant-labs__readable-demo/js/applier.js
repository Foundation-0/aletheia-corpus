export const PUNCT_LABELS = ["", ".", ",", "?", "!", ":", ";", "..."];
export const PUNCT_BEFORE_LABELS = ["", "¿", "¡"];
export const CASE_LABELS = ["lower", "initial", "upper"];
export const DELETE_LABELS = ["keep", "delete"];
export const BREAK_LABELS = ["none", "break"];
export const CONTRACT_LABELS = ["keep", "restore"];

export const HEADS = {
  punct: PUNCT_LABELS,
  punct_before: PUNCT_BEFORE_LABELS,
  case: CASE_LABELS,
  delete: DELETE_LABELS,
  break: BREAK_LABELS,
  contract: CONTRACT_LABELS,
};

// Heads that older fixtures may omit; absent means class 0 for every word.
const OPTIONAL_HEADS = new Set(["punct_before", "contract"]);

// Closed apostrophe-restoration dictionary, mirrors CONTRACTION_MAP in
// src/readable_training/labels.py. Values are the base forms the case head
// is applied on top of (mostly lowercase; the I-forms keep their capital).
export const CONTRACTION_MAP = {
  im: "I'm",
  youre: "you're",
  hes: "he's",
  shes: "she's",
  its: "it's",
  were: "we're",
  theyre: "they're",
  ive: "I've",
  youve: "you've",
  weve: "we've",
  theyve: "they've",
  couldve: "could've",
  shouldve: "should've",
  wouldve: "would've",
  mustve: "must've",
  mightve: "might've",
  id: "I'd",
  youd: "you'd",
  hed: "he'd",
  shed: "she'd",
  wed: "we'd",
  theyd: "they'd",
  itd: "it'd",
  thatd: "that'd",
  thered: "there'd",
  ill: "I'll",
  youll: "you'll",
  hell: "he'll",
  shell: "she'll",
  itll: "it'll",
  well: "we'll",
  theyll: "they'll",
  thatll: "that'll",
  therell: "there'll",
  wholl: "who'll",
  whatll: "what'll",
  dont: "don't",
  doesnt: "doesn't",
  didnt: "didn't",
  isnt: "isn't",
  arent: "aren't",
  wasnt: "wasn't",
  werent: "weren't",
  havent: "haven't",
  hasnt: "hasn't",
  hadnt: "hadn't",
  wont: "won't",
  wouldnt: "wouldn't",
  shouldnt: "shouldn't",
  couldnt: "couldn't",
  cant: "can't",
  mustnt: "mustn't",
  neednt: "needn't",
  mightnt: "mightn't",
  shant: "shan't",
  aint: "ain't",
  thats: "that's",
  whats: "what's",
  wheres: "where's",
  theres: "there's",
  heres: "here's",
  hows: "how's",
  whos: "who's",
  whens: "when's",
  whys: "why's",
  lets: "let's",
};

const LETTER_RE = /\p{L}/u;

export function contractBase(token, contractId) {
  if (contractId && Object.prototype.hasOwnProperty.call(CONTRACTION_MAP, token)) {
    return CONTRACTION_MAP[token];
  }
  return token;
}

function codePointLength(text) {
  let n = 0;
  for (const _ of text) n += 1;
  return n;
}

export function renderCase(token, caseId) {
  if (caseId === 2) return token.toUpperCase();
  if (caseId === 1) {
    let offset = 0;
    for (const ch of token) {
      if (LETTER_RE.test(ch)) {
        return token.slice(0, offset) + ch.toUpperCase() + token.slice(offset + ch.length);
      }
      offset += ch.length;
    }
  }
  return token;
}

function validate(tokens, tags) {
  for (const [head, labels] of Object.entries(HEADS)) {
    if (OPTIONAL_HEADS.has(head) && tags[head] == null) continue;
    const values = tags[head];
    if (!Array.isArray(values) || values.length !== tokens.length) {
      throw new Error(`tag head "${head}" expects ${tokens.length} values`);
    }
    for (const value of values) {
      if (!Number.isInteger(value) || value < 0 || value >= labels.length) {
        throw new Error(`tag head "${head}" has out-of-range value ${value}`);
      }
    }
  }
}

export function renderWord(tokens, tags, i, caseOverride = null) {
  const before = tags.punct_before ? tags.punct_before[i] : 0;
  const contractId = tags.contract ? tags.contract[i] : 0;
  const base = contractBase(tokens[i], contractId);
  const caseId = caseOverride === null ? tags.case[i] : caseOverride;
  return (
    PUNCT_BEFORE_LABELS[before] +
    renderCase(base, caseId) +
    PUNCT_LABELS[tags.punct[i]]
  );
}

// PUNCT_LABELS ids that end a sentence: "." "?" "!" "..."
const SENTENCE_END = new Set([1, 3, 4, 7]);

export function applyTags(tokens, tags, coordinateCase = false) {
  validate(tokens, tags);
  const kept = [];
  for (let i = 0; i < tokens.length; i += 1) {
    if (!tags.delete[i]) kept.push(i);
  }
  const parts = [];
  const spans = [];
  let pos = 0;
  let capitalizeNext = true;
  for (let j = 0; j < kept.length; j += 1) {
    const i = kept[j];
    let caseOverride = null;
    if (coordinateCase && capitalizeNext && tags.case[i] === 0) caseOverride = 1;
    const chunk = renderWord(tokens, tags, i, caseOverride);
    capitalizeNext = SENTENCE_END.has(tags.punct[i]) || Boolean(tags.break[i]);
    parts.push(chunk);
    const end = pos + codePointLength(chunk);
    spans.push([pos, end, [i]]);
    pos = end;
    if (j + 1 < kept.length) {
      const separator = tags.break[i] ? "\n\n" : " ";
      parts.push(separator);
      pos += codePointLength(separator);
    }
  }
  return { text: parts.join(""), spans };
}
