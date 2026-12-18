"""Shared launch order and wire constraints for the crossed experiment."""

# The first block is a separate launch excluded from measured summaries.
BLOCKS = (
    (6,),
    (6, 1, 8, 4, 10),
    (10, 4, 6, 8, 1),
    (8, 10, 1, 6, 4),
    (4, 8, 10, 1, 6),
    (1, 6, 4, 10, 8),
)

# Wire tag, stage blowups and maximum serialized bytes.
MIXING = {
    "fast": ("MXF2", [8, 32, 1024], 99386),
    "compact": ("MXC2", [32, 128, 1024], 75002),
    "rsm2": ("MXM2", [16, 64, 1024], 83578),
}


def check_size(profile, size):
    if profile == "hinoki":
        valid = size > 0 and size % 32 == 6
    else:
        cap = MIXING[profile][2]
        valid = 0 < size <= cap and (cap - size) % 32 == 0
    if not valid:
        raise ValueError(f"unexpected {profile} proof length {size}")
