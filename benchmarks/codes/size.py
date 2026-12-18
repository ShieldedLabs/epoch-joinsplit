from plan import siblings

# Fixed prefix, including two bridge responses, basis scalar, mu and a 16-bit mask nonce.
PREFIX = 4 + 16 * (114 + 2) + 2 * (2 + 21 + 1 + 7) + 2 * 16 + 2


def trials(stages):
    """Nominal expected tag trials, without finite nonce truncation."""
    return sum((1 << s.query_pow) + (s.b << s.fold_pow) for s in stages)


def stage_size(s, maximum=False):
    fields = s.u * (1 + s.b) + 2 * sum(s.fresh) + 2 * s.b
    fields += s.t * ((1 << s.b) - int(s.last))
    if s.last:
        fields += s.code.k - s.u - s.fresh[-1]
    paths = siblings(s.code.n.bit_length() - 1, s.t, maximum)
    return 32 + 4 * (s.b + 1 + int(not s.last)) + 16 * fields + 32 * paths


def size(stages, maximum=False):
    return PREFIX + sum(stage_size(s, maximum) for s in stages)
