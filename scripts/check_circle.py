"""Check the circular word used in the proof guide. No external dependencies."""

from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "data" / "circle_2327.txt"


def verify(word):
    n = len(word)
    if n != 2327 or set(word) != {"2", "3"}:
        raise ValueError("expected a binary circle of length 2327 over 2 and 3")
    tape = word * 4
    periods = []
    for cut in range(3 * n, 4 * n):
        for p in range(1, 29):
            if tape[cut - 2*p:cut - p] == tape[cut - p:cut]:
                periods.append(p)
                break
        else:
            raise ValueError(f"no short square at cut {cut % n}")

    # A cube of period p is exactly 2p consecutive matches at shift p.
    # For starts 0..n-1 the final required comparison is at n+2p-2.
    for p in range(1, n):
        run = 0
        for i in range(n + 2*p - 1):
            run = run + 1 if tape[i] == tape[i + p] else 0
            if run == 2*p:
                raise ValueError(f"cube of period {p} at start {i + 1 - 2*p}")

    if periods[0] != 19 or max(periods) != 28:
        raise ValueError("unexpected shortest-square statistics")
    print(f"All {n} cuts have squares. Maximum least period = {max(periods)}.")
    print(f"No cube of any period 1 through {n-1}, including across the seam.")
    print(f"Cut 0 precedes {word[0]}. Its shortest square has root {word[-periods[0]:]}.")


if __name__ == "__main__":
    verify("".join(DATA.read_text(encoding="ascii").split()))
