// Aletheia Nest — Publication-Grade Academic Preprint Template (Typst 0.15+)
// Reusable template for Foundation-0 (fdn0.org) & Aletheia v2.0.0 alphaXiv AI Track submissions.

#let aletheia_paper(
  title: "",
  subtitle: none,
  authors: (),
  affiliation: "Foundation-0 (fdn0.org)",
  date: "",
  track_id: "",
  novelty_grade: "",
  oracle_class: "",
  repository_url: none,
  source_paper_url: none,
  zenodo_doi: none,
  certificate_sha256: none,
  abstract: [],
  epistemic_summary: none,
  body,
) = {
  set document(
    title: title,
    author: authors,
  )

  set page(
    paper: "us-letter",
    margin: (x: 0.9in, top: 0.82in, bottom: 0.82in),
    header: context {
      if counter(page).get().first() > 1 {
        set text(size: 8.2pt, fill: luma(95))
        set par(justify: false)
        grid(
          columns: (1fr, auto),
          column-gutter: 12pt,
          align: (left, right),
          [#emph[#title]],
          [#track_id],
        )
        v(-5pt)
        line(length: 100%, stroke: 0.4pt + luma(190))
      }
    },
    footer: context {
      set text(size: 8.5pt, fill: luma(95))
      align(center)[#counter(page).display("1")]
    },
  )

  set text(
    font: ("New Computer Modern", "Libertinus Serif", "DejaVu Serif"),
    size: 10pt,
    lang: "en",
  )

  set par(
    justify: true,
    leading: 0.58em,
    first-line-indent: 0pt,
    spacing: 0.78em,
  )

  show math.equation: set text(font: ("New Computer Modern Math", "Libertinus Math"))
  set math.equation(numbering: "(1)")

  set heading(numbering: "1.1")
  show heading.where(level: 1): it => {
    v(1.1em, weak: true)
    set text(size: 12.2pt, weight: "bold")
    block(sticky: true)[#it]
    v(0.45em, weak: true)
  }
  show heading.where(level: 2): it => {
    v(0.85em, weak: true)
    set text(size: 10.6pt, weight: "bold")
    block(sticky: true)[#it]
    v(0.35em, weak: true)
  }
  show heading.where(level: 3): it => {
    v(0.65em, weak: true)
    set text(size: 10pt, weight: "bold", style: "italic")
    block(sticky: true)[#it]
    v(0.25em, weak: true)
  }

  show link: it => {
    set text(fill: rgb("#164878"))
    it
  }

  show raw.where(block: false): it => {
    box(
      fill: luma(246),
      inset: (x: 2pt, y: 0.6pt),
      outset: (y: 0.8pt),
      radius: 2pt,
      text(font: ("DejaVu Sans Mono", "Liberation Mono"), size: 8.1pt, it),
    )
  }

  show raw.where(block: true): it => {
    block(
      width: 100%,
      fill: luma(248),
      stroke: 0.5pt + luma(215),
      inset: 8pt,
      radius: 3pt,
      text(font: ("DejaVu Sans Mono", "Liberation Mono"), size: 8.2pt, it),
    )
  }

  // --- Title Block ---
  align(center)[
    #set par(justify: false)
    #line(length: 100%, stroke: 1.2pt + rgb("#1a2b44"))
    #v(0.5em)
    #text(size: 15.8pt, weight: "bold", hyphenate: false)[#title]
    #if subtitle != none [
      #v(0.25em)
      #text(size: 10.2pt, fill: luma(70))[#subtitle]
    ]
    #v(0.48em)
    #line(length: 100%, stroke: 0.5pt + rgb("#1a2b44"))
    #v(0.48em)
    #text(size: 10.8pt, weight: "medium")[#authors.join(", ")]
    #v(0.15em)
    #text(size: 9.2pt, fill: luma(75))[#affiliation]
    #v(0.1em)
    #text(size: 8.8pt, fill: luma(95))[#date]
  ]

  // --- Provenance Metadata Strip ---
  v(0.45em)
  block(
    width: 100%,
    fill: rgb("#f6f8fb"),
    stroke: (left: 2.5pt + rgb("#1a2b44"), rest: 0.4pt + luma(215)),
    inset: (x: 9pt, y: 6pt),
    radius: (right: 2pt),
  )[
    #set text(size: 8.2pt)
    #set par(justify: false, leading: 0.5em)
    #grid(
      columns: (auto, 1fr),
      column-gutter: 10pt,
      row-gutter: 2.5pt,
      [*Track / Epistemic Class:*],
      [#raw(track_id) $dot.c$ Oracle: *#oracle_class* $dot.c$ Novelty: *#novelty_grade* (alphaXiv AI Track)],
      ..if repository_url != none {
        ([*Code & Artifacts:*], [#link(repository_url)[#repository_url]])
      } else { () },
      ..if source_paper_url != none {
        ([*Target Preprint:*], [#link(source_paper_url)[#source_paper_url]])
      } else { () },
      ..if zenodo_doi != none {
        ([*Upstream Zenodo DOI:*], [#link("https://doi.org/" + zenodo_doi)[`doi:`#zenodo_doi]])
      } else { () },
      ..if certificate_sha256 != none {
        ([*Certificate SHA-256:*], [#raw(certificate_sha256)])
      } else { () },
    )
  ]

  // --- Abstract ---
  v(0.65em)
  pad(x: 0.22in)[
    #align(center)[#text(size: 9.8pt, weight: "bold")[Abstract]]
    #v(0.25em)
    #set text(size: 9.1pt)
    #set par(leading: 0.55em, spacing: 0.65em)
    #abstract
  ]

  if epistemic_summary != none [
    #v(0.55em)
    #block(
      width: 100%,
      breakable: false,
      fill: rgb("#fbfaf5"),
      stroke: 0.5pt + rgb("#c8bfa4"),
      inset: (x: 9pt, y: 6.5pt),
      radius: 2pt,
    )[
      #set text(size: 8.6pt)
      #set par(leading: 0.53em)
      *Summary of Certified Claims & Scope:* #epistemic_summary
    ]
  ]

  v(0.65em)
  body
}

// --- Numbered Theorem / Claim Environments with Epistemic Tags ---
#let claim_counter = counter("aletheia_claim")

#let claim_box(kind, tag: none, title: none, accent: rgb("#1a2b44"), bg: rgb("#f7f9fc"), body) = {
  claim_counter.step()
  v(0.45em, weak: true)
  block(
    width: 100%,
    breakable: true,
    fill: bg,
    stroke: (left: 2.2pt + accent, rest: 0.4pt + luma(220)),
    inset: (x: 10pt, y: 7pt),
    radius: (right: 2pt),
  )[
    #context {
      let n = claim_counter.display("1")
      text(weight: "bold", fill: accent)[#kind #n]
      if title != none [ *(#title)* ]
      if tag != none [
        #h(5pt)
        #box(
          baseline: 12%,
          fill: accent.lighten(88%),
          stroke: 0.4pt + accent.lighten(40%),
          inset: (x: 4pt, y: 1.4pt),
          radius: 2pt,
          text(size: 7.4pt, weight: "bold", fill: accent)[#tag],
        )
      ]
      linebreak()
      v(2pt)
    }
    #body
  ]
  v(0.45em, weak: true)
}

#let theorem(tag: "PROVEN — EXACT Q", title: none, body) = claim_box(
  "Theorem",
  tag: tag,
  title: title,
  accent: rgb("#163d66"),
  bg: rgb("#f5f8fc"),
  body,
)

#let proposition(tag: "PROVEN — EXACT Q", title: none, body) = claim_box(
  "Proposition",
  tag: tag,
  title: title,
  accent: rgb("#1f5345"),
  bg: rgb("#f4faf7"),
  body,
)

#let remark(tag: "SCOPE / ATTRIBUTION", title: none, body) = claim_box(
  "Remark",
  tag: tag,
  title: title,
  accent: rgb("#6a4b1f"),
  bg: rgb("#fcfaf4"),
  body,
)

#let booktabs_table(columns: auto, align: auto, header: (), ..rows) = {
  set text(size: 8.2pt)
  set par(justify: false, leading: 0.5em)
  table(
    columns: columns,
    align: align,
    stroke: (x, y) => (
      top: if y == 0 { 1.1pt + black } else if y == 1 { 0.6pt + black } else { none },
      bottom: 0.35pt + luma(215),
    ),
    inset: (x: 4.5pt, y: 4pt),
    table.header(..header.map(h => strong(h))),
    ..rows
  )
}
