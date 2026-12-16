#set document(
  title: "Epoch JoinSplit • Inner reduction",
  author: "Epoch JoinSplit",
)

#import "style.typ": *
#show: paper-layout.with([MODULAR INNER REDUCTION])

// Math shorthands (zws prevents Typst from pulling `(args)` into the subscript)
#let eqop = math.op("eq")
#let Tr = math.op("Tr")
#let pack = math.op("pack")
#let Rel = math.cal("R")
#let PP = math.cal("P")
#let VV = math.cal("V")
#let Piskip = $Pi_"skip" zws$
#let Pieq = $Pi_"eq" zws$
#let Pizero = $Pi_"zero" zws$
#let Pifrob = $Pi_"frob" zws$
#let Pir1cs = $Pi_"R1CS" zws$

// Geometrically exact horizontal arrows
#let shaft-right(col) = box(width: 100%, height: 10pt)[
  #place(horizon + left, line(length: 100% - 6pt, stroke: 1.35pt + col))
  #place(horizon + right, polygon(fill: col, (0pt, 0pt), (8pt, 4.2pt), (0pt, 8.4pt)))
]

#let shaft-left(col) = box(width: 100%, height: 10pt)[
  #place(horizon + right, line(length: 100% - 6pt, stroke: 1.35pt + col))
  #place(horizon + left, polygon(fill: col, (8pt, 0pt), (0pt, 4.2pt), (8pt, 8.4pt)))
]

#let shaft-both(col) = box(width: 100%, height: 10pt)[
  #place(horizon + center, line(length: 100% - 12pt, stroke: 1.35pt + col))
  #place(horizon + left, polygon(fill: col, (8pt, 0pt), (0pt, 4.2pt), (8pt, 8.4pt)))
  #place(horizon + right, polygon(fill: col, (0pt, 0pt), (8pt, 4.2pt), (0pt, 8.4pt)))
]

#let arrow-right(top-math, bottom-note: none) = block(width: 100%, above: 2pt, below: 2pt)[
  #align(center)[
    #text(size: 12.6pt, fill: ink, top-math)
    #v(2.5pt)
    #shaft-right(terra)
    #if bottom-note != none [
      #v(2.5pt)
      #text(size: 11.5pt, style: "italic", fill: muted, bottom-note)
    ]
  ]
]

#let arrow-left(top-math, bottom-note: none) = block(width: 100%, above: 2pt, below: 2pt)[
  #align(center)[
    #text(size: 12.6pt, fill: ink, top-math)
    #v(2.5pt)
    #shaft-left(forest)
    #if bottom-note != none [
      #v(2.5pt)
      #text(size: 11.5pt, style: "italic", fill: muted, bottom-note)
    ]
  ]
]

#let arrow-both(top-math, bottom-note: none) = block(width: 100%, above: 2pt, below: 2pt)[
  #align(center)[
    #text(size: 12.6pt, fill: ink, top-math)
    #v(2.5pt)
    #shaft-both(terra)
    #if bottom-note != none [
      #v(2.5pt)
      #text(size: 11.5pt, style: "italic", fill: muted, bottom-note)
    ]
  ]
]

// Interactive protocol card
#let step-card(title, loss: none, setup: none, moves: (), claim: none) = block(
  width: 100%,
  breakable: false,
  fill: card-bg,
  stroke: 0.75pt + border,
  radius: 7pt,
  clip: true,
  above: 12pt,
  below: 14pt,
)[
  // Header bar
  #block(width: 100%, fill: band-bg, inset: (x: 20pt, y: 10pt), above: 0pt, below: 0pt)[
    #grid(
      columns: (1fr, auto),
      column-gutter: 10pt,
      align: horizon,
      text(font: display-font, weight: "bold", size: 15.6pt, fill: ink, title),
      if loss != none {
        box(
          fill: card-bg,
          stroke: 0.65pt + border,
          inset: (x: 12pt, y: 4.5pt),
          radius: 99pt,
          text(font: label-font, size: 9.2pt, fill: muted)[error $<=$ #text(size: 12pt, fill: ink, loss)],
        )
      },
    )
  ]

  // Body: Setup + Prover / Arrows / Verifier
  #block(width: 100%, inset: (x: 20pt, y: 12.5pt), above: 0pt, below: 0pt)[
    #if setup != none [
      #show math.equation.where(block: true): set text(size: 12.6pt)
      #show math.equation.where(block: true): set block(above: 10pt, below: 10pt)
      #text(size: 12.2pt, fill: body-ink, setup)
      #if moves.len() > 0 { v(10pt) }
    ]
    #if moves.len() > 0 [
      #for (idx, m) in moves.enumerate() [
        #if idx > 0 { v(7pt) }
        #grid(
          columns: (80pt, 1fr, 84pt),
          column-gutter: 10pt,
          align: (left + horizon, center + horizon, right + horizon),
          if idx == 0 {
            box(
              fill: pill-bg,
              inset: (x: 8.5pt, y: 5pt),
              radius: 5pt,
              caps(color: terra, size: 8pt)[PROVER $PP$],
            )
          } else { [] },
          m,
          if idx == 0 {
            box(
              fill: forest-bg,
              inset: (x: 8.5pt, y: 5pt),
              radius: 5pt,
              caps(color: forest, size: 8pt)[VERIFIER $VV$],
            )
          } else { [] },
        )
      ]
    ]
  ]

  // Claim band
  #if claim != none [
    #line(length: 100%, stroke: 0.65pt + border)
    #block(width: 100%, fill: forest-bg, inset: (x: 20pt, y: 11pt), above: 0pt, below: 0pt)[
      #grid(
        columns: (62pt, 1fr),
        column-gutter: 10pt,
        align: horizon,
        caps(color: forest, size: 8.8pt)[OUTPUT],
        text(size: 12.6pt, fill: ink, claim),
      )
    ]
  ]
]

// ============================================================================
// HERO TITLE & CONVENTIONS
// ============================================================================

#block(below: 14pt)[
  #caps[EPOCH JOINSPLIT  ·  MATHEMATICAL DESIGN]
  #v(6pt)
  #text(font: display-font, weight: "bold", size: 26pt, fill: ink)[
    R1CS to a Packed Linear Functional
  ]
  #v(6pt)
  #text(size: 13pt, style: "italic", fill: muted)[
    The unmasked interactive reduction combines skipped zerocheck and Frobenius switching. Recovery adds pads and a bridge before the outer proof checks the packed claim. The bounds here concern the interactive modules.
  ]
]

#block(
  width: 100%,
  breakable: false,
  fill: card-bg,
  stroke: 0.75pt + border,
  radius: 7pt,
  inset: (x: 18pt, y: 13pt),
  below: 16pt,
)[
  #caps(color: muted, size: 8.5pt)[CONVENTIONS]
  #v(7pt)
  #set text(size: 12.3pt)
  #grid(
    columns: (0.9fr, 1.2fr),
    column-gutter: 18pt,
    row-gutter: 9pt,
    [$[k] := {0, dots, k - 1}$],
    [$FF_2 subset FF$ ($"char" FF = 2$, so $a - b = a + b$)],
    [Draw $x <- U$ uniformly],
    [$FF_(<= d)[Z] := {f in FF[Z] mid(|) deg f <= d}$],
    grid.cell(colspan: 2)[
      $eqop(y, x) := product_(s=1)^k (1 + y_s + x_s)$ #h(8pt) #text(fill: muted, style: "italic")[equality kernel on $FF^k$ in characteristic $2$]
    ],
    grid.cell(colspan: 2)[
      $tilde(f) (R) := sum_(u in {0, 1}^k) eqop(R, u) f_u$ #h(8pt) #text(fill: muted, style: "italic")[multilinear extension of $f in FF^({0, 1}^k)$]
    ],
  )
]

// ============================================================================
// MODULE 01: THE BINARY R1CS RELATION
// ============================================================================

#section-head("01", [The Binary R1CS Relation ($Rel_"R1CS"$)], top-space: 14pt)

Fix dimensions $64 divides n$, $1 <= n_0 <= n$, and $p <= m$. An instance specifies binary matrices $A, B, C, D$ and a public prefix $u$ ($u_0 = 1$) with
$
  A, B, C in FF_2^(([64] times {0, 1}^m) times n), quad
  D in FF_2^(([64] times {0, 1}^p) times n), quad
  u in FF_2^(n_0).
$
An unpacked witness is $w in FF_2^n tilde.equiv (FF_2^64)^(n \/ 64)$. For each cube index $j$, write $(M w)_j in FF_2^64$ for the 64-bit word $i mapsto (M w)_(i, j)$.

#relation-box(
  [DEFINITION  ·  R1CS SATISFACTION],
  [
    $
      (u ; w) in Rel_"R1CS" quad :<==> quad
      cases(
        w_(< n_0) = u & quad "(public prefix)",
        (A w)_j dot.o (B w)_j = (C w)_j & quad forall j in {0, 1}^m ",",
        (D w)_(j') = 0 & quad forall j' in {0, 1}^p "."
      )
    $
  ],
  footer: [In each scalar lane over $FF_2$, $(A w)_(i,j) (B w)_(i,j) + (C w)_(i,j) = 0$ for all $(i, j)$, and $(D w)_(i,j') = 0$ for all $(i, j')$.],
)

// ============================================================================
// MODULE 02: UNIVARIATE ZERO-SKIP (ATOMIC)
// ============================================================================

#pagebreak(weak: true)
#section-head(
  "02",
  [Univariate Skip ($Piskip$)],
  subtitle: [One round reducing vanishing on a finite set $S subset FF$ to a single evaluation.],
  top-space: 6pt,
)

Fix disjoint subsets $S, S' subset FF$ and degree $d_Z >= abs(S) - 1$ such that $abs(S') = d_Z + 1 - abs(S)$. Given any univariate polynomial $G in FF_(<= d_Z)[Z]$, protocol $Piskip(G)$ reduces the claim
$
  G(alpha) = 0 wide forall alpha in S
$
to a single point evaluation outside $S$:

#step-card(
  [Protocol $Piskip(G)$],
  loss: [$d_Z \/ (abs(FF) - abs(S))$],
  setup: [Because $deg G <= d_Z$ and $G|_S = 0$ pins $abs(S)$ values, $G$ is uniquely determined by its $abs(S')$ values on $S'$. \
  _(When $d_Z = abs(S) - 1$, $S' = emptyset$. The prover sends no message and $tilde(G) equiv 0$.)_],
  moves: (
    arrow-right(
      [$m_0 = G|_(S') in FF^(S')$],
      bottom-note: [$VV$ interpolates the unique $tilde(G) in FF_(<= d_Z)[Z]$ with $tilde(G)|_S = 0$ and $tilde(G)|_(S') = m_0$],
    ),
    arrow-left(
      [$z <- FF without S$],
      bottom-note: [set $T_0 := tilde(G) (z)$],
    ),
  ),
  claim: [$(z, T_0) in (FF without S) times FF$ #h(6pt) claiming #h(6pt) $G(z) = T_0$],
)

// ============================================================================
// MODULE 03: EQ-FACTORED QUADRATIC SUMCHECK (ATOMIC)
// ============================================================================

#pagebreak(weak: true)
#section-head(
  "03",
  [$eqop$-Factored Quadratic Sumcheck ($Pieq$)],
  subtitle: [Reducing an $eqop$-weighted hypercube sum of any quadratic polynomial $Q$ in $m$ degree-2 rounds.],
  top-space: 6pt,
)

Given $y in FF^m$, target $T_0 in FF$, and *any* polynomial $Q in FF[X_1, dots, X_m]$ of individual degree $deg_(X_k) Q <= 2$, protocol $Pieq(Q, y, T_0)$ reduces the weighted sum claim
$
  sum_(x in {0, 1}^m) eqop(y, x) med Q(x) = T_0
$
to a single evaluation of $Q$ by factoring $eqop(y_k, dot)$ out of each round:

#step-card(
  [Protocol $Pieq(Q, y, T_0)$],
  loss: [$2 m \/ (abs(FF) - 1)$],
  setup: [Initialize $e_0 := 1$. For $k = 1, dots, m$, factoring out $eqop(y_k, dot)$ yields a *degree-2* univariate polynomial:
  $
    g_k (X_k) := e_(k-1) sum_(x' in {0, 1}^(m-k)) eqop(y_(> k), x') med Q(r_(< k), X_k, x') in FF_(<= 2)[X_k].
  $
  Since $(1 + y_k) g_k (0) + y_k g_k (1) = T_(k-1)$, the constant term is $g_(k, 0) = T_(k-1) + y_k (g_(k, 1) + g_(k, 2))$.],
  moves: (
    arrow-right(
      [$(g_(k, 1), med g_(k, 2)) in FF^2$],
      bottom-note: [$VV$ reconstructs $g_k (X_k) = g_(k, 0) + g_(k, 1) X_k + g_(k, 2) X_k^2$],
    ),
    arrow-left(
      [$r_k <- FF without {1 + y_k}$],
      bottom-note: [given $eqop(y_k, r_k) != 0$, set $e_k := e_(k-1) eqop(y_k, r_k)$ and $T_k := eqop(y_k, r_k) g_k (r_k)$],
    ),
  ),
  claim: [$(r, T_m)$ with $e := eqop(y, r) != 0$ #h(6pt) claiming #h(6pt) $e dot Q(r) = T_m$],
)

// ============================================================================
// MODULE 04: SKIPPED ZEROCHECK (COMPOSITION OF 02 & 03)
// ============================================================================

#pagebreak(weak: true)
#section-head(
  "04",
  [Skipped Zerocheck ($Pizero$)],
  subtitle: [Composing an equality draw with $Piskip$ and $Pieq$ on a generic quadratic polynomial.],
  top-space: 6pt,
)

Fix $S subset FF$ and *any* polynomial $Q in FF[Z, X_1, dots, X_m]$ with $deg_Z Q <= d_Z$ ($d_Z >= abs(S) - 1$) and $deg_(X_k) Q <= 2$. Protocol $Pizero(Q)$ checks that
$
  Q(alpha, x) = 0 wide forall (alpha, x) in S times {0, 1}^m.
$

#step-card(
  [Protocol $Pizero(Q)$],
  loss: [$epsilon_"zero"$],
  moves: (
    arrow-left(
      [1. Sample $y <- FF^m$],
      bottom-note: [reduces to $G(alpha) = 0$ ($forall alpha in S$) for $G(Z) := sum_(x in {0, 1}^m) eqop(y, x) Q(Z, x) in FF_(<= d_Z)[Z]$],
    ),
    arrow-both(
      [2. Invoke $Piskip(G)$],
      bottom-note: [returns $(z, T_0)$ reducing to $sum_(x in {0, 1}^m) eqop(y, x) Q(z, x) = T_0$],
    ),
    arrow-both(
      [3. Invoke $Pieq(Q(z, dot), med y, med T_0)$],
      bottom-note: [returns $(r, T_m)$ with $e := eqop(y, r) != 0$],
    ),
  ),
  claim: [$(y, z, r, T_m)$ claiming $e dot Q(z, r) = T_m$, #h(6pt) with $epsilon_"zero" = m \/ abs(FF) + d_Z \/ (abs(FF) - abs(S)) + 2 m \/ (abs(FF) - 1)$],
)

// ============================================================================
// MODULE 05: FROBENIUS SWITCHING & MULTILINEAR EVALUATION
// ============================================================================

#pagebreak(weak: true)
#section-head(
  "05",
  [Frobenius Switching ($Pifrob$)],
  subtitle: [Switching an abstract unpacked functional to a packed functional while preserving multilinear evaluation.],
  top-space: 6pt,
)

Let $FF = FF_(2^d)$ with $d = 2^ell$ (in Epoch JoinSplit, $ell = 7, med d = 128$), Frobenius $phi(x) = x^2$, and trace $Tr(x) := sum_(s in [d]) phi^s (x) in FF_2$. Fix dual $FF_2$-bases ${b_j}, {b_j^*}_(j in {0, 1}^ell)$ of $FF$ ($Tr(b_i^* b_j) = delta_(i, j)$). For $N = 2^nu$, pack $w in FF_2^({0, 1}^nu times {0, 1}^ell)$ into $W = pack(w) in FF^({0, 1}^nu)$ via
$
  W_u := sum_(j in {0, 1}^ell) b_j w_(u, j) wide <==> wide w_(u, j) = Tr(b_j^* W_u).
$

For any unpacked functional $c in FF^({0, 1}^nu times {0, 1}^ell)$, substituting $w_(u, j) = Tr(b_j^* W_u)$ rewrites $chevron.l c, w chevron.r = v$ as $sum_(s in [d]) phi^s (S_s^(ell) (W)) = 0$, where $S_s^(ell) (W) := chevron.l q_s^(ell), W chevron.r + v delta_(s, 0)$ and $(q_s^(ell))_u := sum_j b_j^* phi^(-s) (c_(u, j))$.

#step-card(
  [Protocol $Pifrob(c, v)$ — Rounds $k = ell - 1, dots, 0$],
  loss: [$ell \/ abs(FF)$],
  setup: [At width $2^(k+1)$, split $sum_(s < 2^(k+1)) phi^s (S_s^(k+1) (W)) = L_k (W) + phi^(2^k) (U_k (W)) = 0$ into halves of size $2^k$.],
  moves: (
    arrow-right(
      [$m_k in FF$ #h(8pt) #text(size: 11.5pt, style: "italic", fill: muted)[(honestly $m_k = U_k (W)$)]],
      bottom-note: [pins $U_k (W) = m_k$ and $L_k (W) = phi^(2^k) (m_k)$],
    ),
    arrow-left(
      [$rho_k <- FF$],
      bottom-note: [fold slots $s in [2^k]$ into $S_s^(k) (W)$ so the new sum is $(L_k + phi^(2^k) (m_k)) + rho_k (U_k + m_k) = 0$],
    ),
  ),
  claim: [$(q, v') in FF^({0, 1}^nu) times FF$ #h(6pt) claiming #h(6pt) $chevron.l q, W chevron.r = v'$],
)

With $rho = (rho_(ell - 1), dots, rho_0)$ and $L_rho := (I + rho_0 phi^(-1)) compose dots compose (I + rho_(ell - 1) phi^(-2^(ell - 1))) = sum_(s in [d]) omega_s (rho) phi^(-s)$ (where $omega_s (rho) = product_(k : s_k = 1) phi^(-(s mod 2^k)) (rho_k)$), the switched functional has closed form
$
  q_u &= sum_(j in {0, 1}^ell) b_j^* med L_rho (c_(u, j)), \
  v' &= v + sum_(k=0)^(ell - 1) (rho_k m_k + beta_k m_k^2), quad beta_k := product_(t < k) phi^(-(2^t - 1)) (rho_t).
$

// ============================================================================
// MODULE 06: R1CS TO A PACKED FUNCTIONAL (PURE COMPOSITION)
// ============================================================================

#pagebreak(weak: true)
#section-head(
  "06",
  [R1CS Composition ($Pir1cs$)],
  subtitle: [Instantiating $Pizero$ and $Pifrob$ to reduce $Rel_"R1CS"$ to one packed functional.],
  top-space: 6pt,
)

Instantiate $abs(S) = 64$ (Lagrange basis $lambda(Z) in FF_(<= 63)[Z]^64$), $d = 128$ ($ell = 7$), and $n = 128 N$ ($N = 2^nu$). Lift each matrix output $M w$ via $hat(M)_w (Z, X) := (lambda(Z) times.o eqop(X))^top M w$ ($deg_Z <= 63$, $deg_(X_s) <= 1$), and define
$
  Q_w (Z, X) := hat(A)_w (Z, X) med hat(B)_w (Z, X) + hat(C)_w (Z, X) wide (d_Z = 126, quad deg_(X_s) <= 2).
$
Since $hat(D)_w$ is multilinear in $X'$ with $d_Z = 63 = abs(S) - 1$, zero-message $Piskip$ folds $D w = 0$ at the prefix $macron(y) := y_(1 .. p)$ and skip point $z$ of $Pizero(Q_w)$ to $hat(D)_w (z, macron(y)) = 0$.

#step-card(
  [Protocol $Pir1cs$],
  loss: [$epsilon_"R1CS"$],
  moves: (
    arrow-both(
      [1. Invoke $Pizero(Q_w)$],
      bottom-note: [yields $(y, z, r, T_m)$, $med e = eqop(y, r)$, $med hat(D)_w (z, macron(y)) = 0$],
    ),
    arrow-right(
      [2a. $m_A = hat(A)_w (z, r), quad m_B = hat(B)_w (z, r)$],
      bottom-note: [linearizes $e hat(C)_w (z, r) = T_m + e m_A m_B$],
    ),
    arrow-left(
      [2b. $(beta, gamma, delta) <- FF^3$],
      bottom-note: [batches $(A, B, C, D)$ into $chevron.l c, w chevron.r = v$ #h(4pt) (loss $1 \/ abs(FF)$)],
    ),
    arrow-both(
      [3. Invoke $Pifrob(c, v)$],
      bottom-note: [switches $(c, v)$ to packed $(q, v')$ #h(4pt) (loss $7 \/ abs(FF)$)],
    ),
  ),
  claim: [$chevron.l q, W chevron.r = v'$ on $W = pack(w) in FF^({0, 1}^nu)$ #h(6pt) (with $w_(< n_0) = u$)],
)

#pagebreak()
#section-head("05 + 06", [Evaluating the packed claim], top-space: 6pt)

The verifier can push a multilinear evaluation backwards through the two reductions. The following identities describe the unmasked case. Recovery evaluates a linear combination of terminal coefficients and includes the public offset, pad and mask terms separately.

#relation-box(
  [EVALUATION REDUCTION  ·  EVALUATING $tilde(q) (tau)$ FROM $tilde(c)$],
  accent-col: forest,
  [
    At the end of an outer sumcheck on $chevron.l q, W chevron.r = v'$, $VV$ evaluates $tilde(q) (tau) = sum_(u in {0, 1}^nu) eqop(tau, u) q_u$ at one point $tau in FF^nu$. Because $phi^s$ is a ring automorphism fixing ${0, 1}$, $eqop(tau, u) = phi^(-s) (eqop(phi^s (tau), u))$ for all $u in {0, 1}^nu$. Pulling $eqop(tau, u)$ inside $phi^(-s)$ gives
    $
      tilde(q) (tau) = sum_(s in [d]) omega_s (rho) med phi^(-s) lr((sum_(j in {0, 1}^ell) phi^s (b_j^*) med tilde(c) (phi^s (tau), j))).
    $
  ],
  footer: [Succinct evaluation of $tilde(c)$ implies succinct evaluation of $tilde(q) (tau)$ using at most $d^2 = O(1)$ queries to $tilde(c)$—independent of $N = 2^nu$.],
)

#relation-box(
  [COMPOSED OUTPUT & SUCCINCT EVALUATION],
  accent-col: forest,
  [
    Step 2 sets $v := m_A + beta m_B + gamma (T_m + e m_A m_B)$ and
    $
      c^top := (lambda(z) times.o eqop(r))^top (A + beta B + gamma e C) + delta (lambda(z) times.o eqop(macron(y)))^top D,
    $
    with total error $epsilon_"R1CS" <= (m + 8) \/ abs(FF) + 126 \/ (abs(FF) - 64) + 2 m \/ (abs(FF) - 1)$. Moreover, $tilde(c) (R, J) = c^top (eqop(R) times.o eqop(J))$ evaluates directly via the multilinear extensions $(tilde(A), tilde(B), tilde(C), tilde(D))$ of the sparse circuit matrices, so Module 05 evaluates $tilde(q) (tau)$ succinctly at the outer point #box[$tau in FF^nu$].
  ],
)
