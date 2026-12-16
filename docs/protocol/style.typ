// Warm paper & editorial ink palette
#let paper = rgb("#fbf9f5")
#let card-bg = rgb("#ffffff")
#let band-bg = rgb("#f4efe6")
#let pill-bg = rgb("#f2ede4")
#let ink = rgb("#1b1f23")
#let body-ink = rgb("#2c3137")
#let muted = rgb("#6a665f")
#let terra = rgb("#a34828")
#let forest = rgb("#1f5c53")
#let forest-bg = rgb("#eff6f4")
#let border = rgb("#e3dcd0")
#let rule-col = rgb("#e5dfd5")

// Use the fonts bundled with Typst.
#let display-font = "Libertinus Serif"
#let body-font = "Libertinus Serif"
#let label-font = "Libertinus Serif"
#let math-font = "New Computer Modern Math"

#let caps(body, color: terra, size: 9.2pt) = text(
  body,
  font: label-font,
  fill: color,
  size: size,
  weight: "bold",
  tracking: 1.4pt,
)

#let paper-layout(label, body) = [
  #set page(
    paper: "us-letter",
    fill: paper,
    margin: (top: 46pt, bottom: 44pt, x: 52pt),
    header: context [
      #if counter(page).get().first() > 1 [
        #grid(
          columns: (1fr, auto),
          align: bottom,
          caps(color: muted, size: 8.5pt)[EPOCH JOINSPLIT  ·  DESIGN SPECIFICATION],
          caps(color: muted, size: 8.5pt)[#label],
        )
        #v(6pt)
        #line(length: 100%, stroke: 0.65pt + rule-col)
      ]
    ],
    footer: context [
      #line(length: 100%, stroke: 0.65pt + rule-col)
      #v(7pt)
      #grid(
        columns: (1fr, auto),
        align: top,
        text(font: label-font, size: 9.5pt, fill: muted)[Epoch JoinSplit],
        text(font: label-font, size: 9.5pt, weight: "bold", fill: ink)[
          #counter(page).display("1") #text(fill: muted)[of #counter(page).final().first()]
        ],
      )
    ],
  )

  #set text(font: body-font, size: 13pt, fill: body-ink, lang: "en", number-type: "lining")
  #set par(leading: 0.68em, spacing: 10pt, justify: false)
  #show math.equation: set text(font: math-font, size: 13.4pt, fill: ink, tracking: 0pt)
  #show math.equation.where(block: true): set text(size: 14pt)
  #show math.equation.where(block: true): set block(above: 13pt, below: 13pt)

  #body
]

#let section-head(num, title, subtitle: none, top-space: 16pt) = block(
  above: top-space,
  below: 14pt,
  sticky: true,
)[
  #caps[MODULE #num]
  #v(5pt)
  #text(font: display-font, weight: "bold", size: 24pt, fill: ink, title)
  #if subtitle != none [
    #v(4pt)
    #text(font: body-font, style: "italic", size: 12pt, fill: muted, subtitle)
  ]
  #v(9pt)
  #line(length: 100%, stroke: 0.75pt + rule-col)
]

#let relation-box(title, body, footer: none, accent-col: terra) = block(
  width: 100%,
  breakable: false,
  fill: card-bg,
  stroke: (left: 3.5pt + accent-col, rest: 0.75pt + border),
  radius: (right: 7pt),
  clip: true,
  above: 13pt,
  below: 14pt,
)[
  #block(inset: (x: 20pt, top: 15pt, bottom: if footer != none { 12pt } else { 15pt }), above: 0pt, below: 0pt)[
    #caps(color: accent-col, size: 9pt, title)
    #v(7pt)
    #body
  ]
  #if footer != none [
    #line(length: 100%, stroke: 0.65pt + border)
    #block(width: 100%, fill: band-bg, inset: (x: 20pt, y: 10pt), above: 0pt, below: 0pt)[
      #text(size: 12pt, fill: muted, style: "italic", footer)
    ]
  ]
]
