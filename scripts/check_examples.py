"""Check the finite examples from the exposition using only the standard library."""
from itertools import product


def counts(seq):
    """For every nonempty block length d, count consecutive copies at the end."""
    for d in range(1, len(seq) + 1):
        block = seq[-d:]
        copies = 1
        while (copies + 1) * d <= len(seq):
            end = len(seq) - copies * d
            if seq[end - d:end] != block:
                break
            copies += 1
        yield d, copies


def curl(seq):
    if not seq:
        raise ValueError('empty seed')
    return max(k for d, k in counts(seq))


def extend(seed, limit=100):
    seq = list(seed)
    out = []
    for _ in range(limit):
        value = curl(seq)
        out.append(value)
        if value == 1:
            return out
        seq.append(value)
    raise RuntimeError('no 1 within the step limit')


def append_steps(start, n):
    """Return n new entries, continuing even after a 1."""
    a = list(start)
    for _ in range(n):
        a.append(curl(a))
    return a[len(start):]


def test():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    assert extend([1, 1]) == [2, 1]
    assert extend([-5, 0, 10]) == [1]
    assert extend([2, 3, 2, 3]) == [2, 2, 2, 3, 1]
    assert curl([2] * 10) == 10
    assert dict((d, k) for d, k in counts([2, 3, 2, 2] * 3) if k > 1) == {1: 2, 4: 3}
    short = [2, 3, 2, 2, 2, 3, 2]
    assert extend(short) == [1]
    seed = short + [3]
    assert append_steps(seed, 5) == [2, 2, 2, 3, 2]
    g = [1] + append_steps([1], 219)
    assert g == append_steps(short, 220) == append_steps(seed, 278)[58:]
    assert g.index(3) == 8 and g.index(4) == 219
    out = extend(seed)
    assert len(out) == 59 and out[55] == 3
    tape = seed + out[:55]
    assert tape == tape[:21] * 3 and len(tape) == 63
    assert "".join(map(str, tape[:21])) == "232223232223222322322"
    assert out[55:] == [3, 3, 2, 1]
    assert curl(tape) == 3 and curl(tape[1:]) == 2
    assert {d for d, k in counts(tape[1:]) if k == 2} == {1, 3, 21}
    s = seed + out
    for _ in range(9):
        s.append(curl(s))
    assert s[-10:] == [1, 1, 2, 1, 1, 2, 2, 2, 3, 1]
    for n, expected in enumerate([0, 2, 2, 4, 4, 8, 8, 58], 1):
        longest = max(len(extend(s)) - 1 for s in product([2, 3], repeat=n))
        assert longest == expected
        print(f'length {n}   seeds {2**n:3d}   greatest wait {longest:2d}')
    print('Checked 510 binary seeds, moves 5 and 56, and 220 aligned entries.')

if __name__ == '__main__':
    test()
