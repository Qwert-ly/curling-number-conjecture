"""Reproduce the H2 window calculation using strings and no Lean imports.

This also tests why shortening *only* the horizon fails. The periodic
test word models the local tests. It is not a curling-number orbit.
"""
from functools import lru_cache
from itertools import combinations


def ordered(s):
    for q in range(1, len(s) // 3 + 1):
        a, b, c = s[-3*q:-2*q], s[-2*q:-q], s[-q:]
        if b == c and a[1:] == b[1:] and a[0] >= b[0]:
            return False
    return True


def legal(w, x):
    """String version of OMA.CurlingSmall.legal."""
    if not ordered(w + x) or w[-1] == x == "0":
        return False
    if x == "1":
        return True
    t = len(w)
    clip = int(x == "2")
    for q in range(1, (t + clip) // 2 + 1):
        i = t + clip - 3*q
        suffix = w[max(0, i+1):]
        if suffix[q:] != suffix[:-q]:
            continue
        if x == "0":
            if w[-q] > "0" and (i < 0 or w[i] < w[-q]):
                return True
        elif w[-q] == "1":
            d = w[-max(1, q-1)]
            if d == "0" or (d == "1" and (i < 0 or d < w[i])):
                return True
    return False


def grow(seed, limit=36):
    words = [seed]
    for _ in range(len(seed), limit):
        words = [w+x for w in words for x in "012" if legal(w, x)]
    return words


@lru_cache(None)
def rigid(u):
    return (u[0] != u[-1]
            and all(u[:k] != u[-k:] for k in range(1, len(u)))
            and all(u[-2*k:-k] != u[-k:] for k in range(1, len(u)//2 + 1)))


def patterns(w):
    s = "A" + "".join("C"*int(x) + "A" for x in w)
    return {s[i:j] for j in range(2, len(s)+1)
            for i in range(j-1) if rigid(s[i:j])}


def disjoint(a, b):
    for u, v in ((a, b), (b, a)):
        if u in v or any(u[-i:] == v[:i] for i in range(1, min(len(u), len(v))+1)):
            return False
    return True


def conflict(words):
    return any(disjoint(a, b) for a, b in combinations(words, 2))


def local_boundary():
    period = "212120110110"
    w = period * 4
    # Any seed of length 1..34 seen on the circle has a legal extension
    # on the circle. The order check applies to every occurrence.
    for n in range(1, 36):
        followers = {}
        for i in range(len(period)):
            u = w[i:i+n]
            assert "00" not in u and ordered(u)
            followers.setdefault(u, set()).add(w[i+n])
        if n < 35:
            for u, choices in followers.items():
                assert legal(u, min(choices, key="120".index))
    pool = set().union(*(patterns(w[i:i+35]) for i in range(len(period))))
    assert len(pool) == 10 and not conflict(pool)
    assert all(not ordered(w[i:i+36]) for i in range(len(period)))
    print("35 returns: all local tests pass on 12 phases, 10 compatible rigid words.")
    print("36 returns: each phase has three identical 12-return blocks.")


def restarted():
    front = grow("2")
    assert len(front) == 8
    failed = clashes = 0
    # Replay the exact choices in SmallCaps.impossible. In particular,
    # 010 can also be excluded by a clash, but the proof uses a dead end.
    slides = {"020": 2, "02120": 2, "010": 1, "012": 0, "201102": 1, "202": 1}
    for w in front:
        seed, = [s for s in slides if s in w]
        leaves = grow(seed)
        for _ in range(slides[seed]):
            assert len(leaves) == 1
            leaves = grow(leaves[0][1:])
        if seed in ("010", "012"):
            assert not leaves
            failed += 1
        else:
            assert len(leaves) == 1 and conflict(patterns(w) | patterns(leaves[0]))
            clashes += 1
    assert (failed, clashes) == (4, 4)
    print("36-return restart: 8 leaves, 4 dead ends, 4 rigid conflicts.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable all checks.")
    local_boundary()
    restarted()
    for n, count in ((64, 2), (65, 0)):
        front = grow("2", n)
        assert len(front) == 5
        assert sum(not conflict(patterns(w)) for w in front) == count
        print(f"Original single window at {n}: {count} of 5 survive the overlap test.")
