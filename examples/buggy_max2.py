"""A buggy 'maximum' that actually returns the minimum."""


def max2(a: int, b: int) -> int:
    return a if a <= b else b
