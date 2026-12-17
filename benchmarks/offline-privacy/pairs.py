"""Exact aligned-pair frequencies for uniform subsets, and a sufficient gap event."""
from fractions import Fraction
from math import comb, log2


def freq(n, t, k):
    """Choose k full pairs and t-2k distinct singleton pairs and their sides."""
    return Fraction(comb(n//2, k) * comb(n//2-k, t-2*k) * 2**(t-2*k), comb(n, t))


def describe(p):
    return f"{float(p):.6g} (2^{log2(p):.4f})"


def link(n, t, w, m, u, masks, ood, dim, folds):
    k = masks - (w//2)*u - ood  # k pairs plus one sumcheck form overflow by one
    exact = freq(n, t, k)
    tail = sum(freq(n, t, i) for i in range(k, t//2 + 1))
    assert sum(freq(n, t, i) for i in range(t//2 + 1)) == 1
    # Conditional on exactly k pairs, put those pairs in distinct width-w blocks.
    distinct = Fraction(comb(n//w, k) * (w//2)**k, comb(n//2, k))
    # On one odd lane, p inherited readings start independent. Each additional
    # new query has at most k exceptional positions among those remaining.
    new = 1 - sum(Fraction(k, m-i) for i in range(u))
    # Union bound for random field draws under the hypotheses in the note.
    # Avoid a zero first-lane fold weight or a claim in the projected span,
    # dependent OOD evaluations, one zero high coordinate and one bad dot product.
    field = 1 - Fraction(folds + 1 + (ood+1)*dim + 1, 2**128)
    print(f"{t} queries, {k} aligned pairs required")
    print("  at least k pairs   ", describe(tail))
    print("  sufficient gap     ", describe(exact * distinct * new * field))
    print("  retry overhead    <=", describe(tail / (1 - tail)))


if __name__ == "__main__":
    link(2**20, 56, 16, 2**18, 38, 319, 6, 15, 4)
    link(2**18, 38, 32, 2**17, 11, 216, 30, 11, 8)
