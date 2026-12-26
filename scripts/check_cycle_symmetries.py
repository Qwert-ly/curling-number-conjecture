"""Explore equality patterns in the six short cycles, independently of Lean.

Offsets start at zero. Each word starts at a label R of fixed phase.
We ignore the exceptional initial symbol and the extra order conditions
in the clipping rules. Only the internal copy equalities are tested.
"""


def pattern(word):
    """Names may change, but two positions must still agree exactly when they did."""
    return tuple(word.index(c) for c in word)


def symmetries(word):
    """All maps i -> sign*i + offset preserving equality up to a bijection."""
    n = len(word)
    for sign in (1, -1):
        for offset in range(n):
            image = "".join(word[(sign*i + offset) % n] for i in range(n))
            if pattern(image) == pattern(word):
                yield sign, offset


def phase_width(word):
    """Least number of successive labels that identifies a phase in a fixed word."""
    n = len(word)
    return next(k for k in range(1, n+1)
                if len({(word*2)[i:i+k] for i in range(n)}) == n)


def comparisons(word):
    """Return (shift, clip, distance from R to the exclusive endpoint).

    With n < 3h an internal test has 3p <= n+r <= 3h, so a shift
    different from h is smaller than h. Test every endpoint modulo h.
    """
    h = len(word)
    for p in range(2, h):
        for r in (0, 1):
            for end in range(1, h+1):
                if all(word[(end-j) % h] == word[(end-j-p) % h]
                       for j in range(1, 2*p-r)):
                    yield p, r, end


def check():
    # The final D is present only in the seven-letter cycles.
    for extra in ("", "D"):
        high, final, single = (s + extra for s in ("RABABA", "RABABB", "RAABAA"))
        reflection = (-1, 6 if extra else 0)
        for pairs, word in enumerate((high, final, single)):
            # The number of equal cyclic neighbours separates the three orbits.
            assert sum(x == y for x, y in zip(word, word[1:] + word[:1])) == pairs
            assert phase_width(word) == (4, 3, 3)[pairs]
            print(word, "symmetries", list(symmetries(word)),
                  "phase width", phase_width(word), "copies", list(comparisons(word)))
        assert list(symmetries(high)) == [(1, 0), reflection]
        assert list(symmetries(final)) == [(1, 0)]
        assert list(symmetries(single)) == (
            [(1, 0), reflection] if extra else [(1, 0), (1, 3), (-1, 0), (-1, 3)])
        assert list(comparisons(high)) == [(2, 0, 6), (2, 1, 5), (2, 1, 6)]
        assert list(comparisons(final)) == [(2, 1, 5)]
        assert not list(comparisons(single))

    # One period of C-counts between successive A's, without the closing A.
    counts = "212120110110"
    markers = "".join("A" + "C"*int(k) for k in counts)
    assert len(markers) == 24
    assert markers[12:] + markers[:12] == markers.translate(str.maketrans("AC", "CA"))
    other = "".join(str(len(run)) for run in (markers[1:] + markers[:1]).split("C")[1:])
    assert other == counts[5:] + counts[:5]
    print(markers, "C counts", counts, "A counts", other)


if __name__ == "__main__":
    check()
