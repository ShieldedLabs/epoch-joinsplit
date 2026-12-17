"""Construct an opening-independent nonzero specialization in GF(256) ⊂ GF(2^128)."""
import numpy as np


def multiply(a, b):
    r = 0
    for _ in range(8):
        if b & 1:
            r ^= a
        b >>= 1
        a = (a << 1) ^ (0x11B if a & 128 else 0)
    return r


M = np.array([[multiply(a, b) for b in range(256)] for a in range(256)], np.uint8)
inv = np.argmax(M == 1, axis=1)
assert all(inv[1:])


def dot(a, b):
    return np.bitwise_xor.reduce(M[a, b], axis=-1)


def basis(z, I):
    """Multilinear equality weights at the indicated Boolean addresses."""
    v = np.ones(len(I), dtype=np.uint8)
    for i, r in enumerate(z):
        v = M[v, (1 ^ r) ^ ((I >> i) & 1).astype(np.uint8)]
    return v


def elim(A, pivot_order):
    """Gaussian elimination over the AES field, returning the echelon form and pivots."""
    A = A.copy()
    r = 0
    P = []
    for j in pivot_order:
        nz = np.flatnonzero(A[r:, j])
        if len(nz) == 0:
            continue
        k = r + nz[0]
        A[[k, r]] = A[[r, k]]
        A[r] = M[A[r], inv[A[r, j]]]
        ii = np.flatnonzero(A[r + 1 :, j]) + r + 1
        if len(ii):
            jj = np.flatnonzero(A[r])
            A[np.ix_(ii, jj)] ^= M[A[ii, j, None], A[r, jj]]
        r += 1
        P.append(j)
    return A, P


def rank(A):
    return len(elim(A, range(A.shape[1]))[1])


counts = [456, 236, 124, 68, 319, 194, 105, 58, 216, 143, 89, 62, 50]
I = np.sort(
    np.concatenate(
        [(np.arange(n) * 2 + 1) << i for i, n in enumerate(counts)]
        + [np.arange(128) << 13]
    )
)
n = len(I)
spare = np.searchsorted(I, 405504)
assert I[spare] == 405504 and n == 2248


def vec(i):
    return np.eye(1, n, i, dtype=np.uint8)[0]


def exchange(index, taps):
    """Swap each low address with its distinct higher partner."""
    perm = np.arange(index.max() + 1)
    perm[: len(taps)] = taps
    perm[taps] = np.arange(len(taps))
    return perm[index]


def make(seed, links=False):
    """Build pullbacks on just the 2248 scatter addresses at formal scale zero."""
    rng = np.random.default_rng(seed)

    def rand(n):
        return rng.integers(2, 256, n, dtype=np.uint8)

    R = rng.integers(2, 256, 13, dtype=np.uint8)
    weights = rand(n)
    # Keep the top homogeneous part in the public weight vector.
    # Each sumcheck output uses the same weights folded as the masks.
    A = []
    pending = []
    stages = []
    offset = 0
    J = I.copy()
    Q = weights
    # mask maps an original mask to its current address. lam is the
    # coefficient along that path, after the analytical rescaling.
    mask = I.copy()
    lam = np.ones(n, np.uint8)
    for t, w, a, ff in [
        (56, 16, 2, [4] * 4),
        (38, 16, 2, [4] * 4),
        (11, 32, 27, [3] * 4 + [5]),
    ]:
        if links and stages:
            taps = TAPS[len(stages) - 1]
            perm = exchange(J, taps)
            assert np.array_equal(np.sort(perm), J)
            Q = Q[np.searchsorted(J, perm)]
            mask = exchange(mask, taps)
        stages.append((t, w, J, mask, lam))
        # At the formal specialization these openings read the low
        # coefficients directly. Only nonzero-index lanes are sent here.
        for j in range(t * w):
            if j % w:
                A.append(np.where(mask == j, lam, 0))
        d = 20 - offset
        anchors = [rand(d) for _ in range(a)]
        for f in ff:
            # A fresh pair is equivalent to its slope and its projected value.
            # The latter becomes a constraint on the successor.
            d -= 1
            fresh = [rand(d) for _ in range(f)]
            assert np.array_equal(J, np.unique(mask))
            V = np.zeros(J[-1] + 2, dtype=np.uint8)
            V[J] = Q
            A.extend(
                (
                    M[lam, V[mask] * (1 - (mask % 2).astype(np.uint8))],
                    M[lam, V[mask] ^ V[mask ^ 1]],
                )
            )
            for p in pending:
                A.append(M[lam, basis(p, mask)])
            anchors = [p[1:] for p in anchors]
            for p in anchors + fresh:
                A.append(M[lam, basis(p, mask >> 1)])
            pending = fresh
            r = R[offset]
            J = J[J % 2 == 0] // 2
            Q = M[1 ^ r, V[J * 2]] ^ M[r, V[J * 2 + 1]]
            lam = M[lam, (1 ^ r) ^ (mask & 1).astype(np.uint8)]
            mask = mask >> 1
            offset += 1
        pending += anchors
        if links and offset < 13:
            # These are old-domain openings, before the swap at the link.
            for j in range(t):
                A.append(np.where(mask == j, lam, 0))
    # Terminal head solves 32 projected OOD equations.
    head = np.array([basis(p, np.arange(32)) for p in pending])
    assert rank(head) == 32
    for j in range(128):
        A.append(np.where(mask == j, lam, 0))
    A.append(vec(spare))
    return np.array(A), stages


# Fixed XOR source indices for the first two encoders. Chosen once by
# taking the mask columns left free after removing the 94 link equations.
TAPS = (
    np.fromstring(
        "637, 658, 662, 666, 670, 674, 678, 682, 686, 690, 694, 698, 702, 706, 708, 710, 714, 716, 718, 722, 724, 726, 730, 732, 734, 738, 740, 742, 746, 748, 750, 754, 756, 758, 762, 764, 766, 770, 772, 774, 780, 788, 792, 796, 804, 812, 820, 824, 828, 836, 840, 856, 872, 888, 904, 920",
        sep=",",
        dtype=int,
    ),
    np.fromstring(
        "429, 431, 494, 498, 502, 506, 510, 514, 518, 522, 526, 530, 534, 538, 542, 546, 550, 554, 558, 562, 566, 570, 636, 644, 652, 660, 668, 676, 684, 692, 700, 708, 920, 936, 952, 968, 984, 1552",
        sep=",",
        dtype=int,
    ),
)


def run(s, links=False):
    A, S = make(s, links)
    eq = list(A)
    for i, h in enumerate(() if links else TAPS):
        t, w, J, mask, lam = S[i + 1]
        # A tap can affect only lane zero of the previous stage.
        prev_t, prev_w, prev_index, _, _ = S[i]
        assert min(h) >= max(np.bincount(prev_index % prev_w)[1:])
        assert min(h) >= prev_t and max(h) < 1 << (16 - 4 * i)
        assert len(h) == prev_t
        # Recode the folded values too. These are the inherited constraints.
        for j, k in enumerate(h):
            eq.append(np.where((mask == j) | (mask == k), lam, 0))
    eq = np.array(eq)
    assert eq.shape == (n, n)
    B, P = elim(np.column_stack([eq, vec(len(A) - 1)]), range(n))
    assert len(P) == n
    x = np.zeros(n, dtype=np.uint8)
    for i in reversed(range(n)):
        x[i] = B[i, -1] ^ dot(B[i, :-1], x)
    assert np.array_equal(dot(eq, x), vec(len(A) - 1))
    checks = []
    for t, w, J, mask, lam in S:
        y = np.zeros(mask[-1] + 1, dtype=np.uint8)
        np.bitwise_xor.at(y, mask, M[lam, x])
        L = np.bincount(J % w)[1:]
        b = L.min() - t
        cols = np.flatnonzero(L == L.min()) + 1
        high = y[w * (t + np.arange(b)[:, None]) + cols]
        checks.append((int(b), rank(high)))
        for lane in range(1, w):
            assert np.array_equal(J[J % w == lane] // w, np.arange(L[lane - 1]))
    assert checks == [(1, 1), (1, 1), (2, 2)]
    print("Terminal rank 32, augmented rank 2248, hidden-leaf minor sizes 1, 1, 2")
    return x


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable certificate checks.")
    run(1)
