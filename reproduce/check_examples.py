"""Finite exact checks for the concrete examples of Section 7 and Figure 3.

The proof of positivity for small width uses continuity. This program
does not sample a connection matrix, integrate an ODE or certify a width.
It needs only the Python standard library.
"""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
FROZEN = {
    "reproduce/frozen/rows.py":
        "20b090ccc05e71300a586a12a5c264ec20e506227d4c6a14203a3d54ca12b40e",
    "evidence/rows-original.txt":
        "84f3f8db886701047d7f8e14dc66e43b7d0007adf0936568e6687bbbf95268ea",
}


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def product(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def shift(a, c):
    return [[v + c*(i == j) for j, v in enumerate(row)] for i, row in enumerate(a)]


def moves(n, j):
    """Check connectivity by moves to vacant adjacent sites in the jth compound."""
    states = set(combinations(range(n), j))
    seed = tuple(range(j))
    seen = {seed}
    queue = [seed]
    while queue:
        state = queue.pop()
        for i, x in enumerate(state):
            for y in (x-1, x+1):
                if y not in range(n) or y in state:
                    continue
                candidate = state[:i] + (y,) + state[i+1:]
                require(candidate in states, "an allowed move changed wedge orientation")
                if candidate not in seen:
                    queue.append(candidate)
                    seen.add(candidate)
    require(states == seen and len(seen) == comb(n, j), "disconnected compound")
    return len(seen)


def check_family(sizes, rates, expected_bounds):
    n = sum(sizes)
    r = sizes[-1]
    require(sizes[0] == 1 and r >= 2, "unexpected endpoint block sizes")
    entries = [a for a, size in zip(rates, sizes) for _ in range(size)]
    d = [[entries[i]*(i == j) for j in range(n)] for i in range(n)]
    d[n-r][n-r+1] = -1
    d[n-r+1][n-r] = 1
    b = [[int(abs(i-j) == 1) for j in range(n)] for i in range(n)]

    # p(z) vanishes on all blocks except the leading line.
    w = shift(d, -rates[-1])
    p = shift(product(w, w), 1)
    scale = (rates[0]-rates[-1])**2 + 1
    zeros = list(rates[1:-1])
    if r > 2:
        zeros.append(rates[-1])
    for a in zeros:
        p = product(p, shift(d, -a))
        scale *= rates[0]-a
    e11 = [[int(i == j == 0) for j in range(n)] for i in range(n)]
    require(scale != 0 and p == [[scale*x for x in row] for row in e11],
            "wrong polynomial projection")

    # The Krylov matrix has determinant one, so its n^2 outer products span.
    column = [[row[0]] for row in e11]
    for k in range(n):
        require(column[k] == [1] and all(t == [0] for t in column[k+1:]),
                "Krylov matrix not unit triangular")
        column = product(b, column)
    count = sum(moves(n, j) for j in range(1, n))

    index = next(i for i in range(1, len(sizes)+1) if sum(sizes[:i]) >= r)
    bounds = (F(rates[-1], rates[0]), F(rates[-1], rates[index-1]))
    require(bounds == expected_bounds, "squared endpoint error")
    print(f"n={n}, sizes={sizes}, p(gamma_1)={scale}, Krylov diagonal all 1, "
          f"{count} proper subset states, i*={index}, squared exits [{bounds[0]}, {bounds[1]}]")


def envelope(losses, last):
    """Partition by every pairwise intersection and merge identical active lines."""
    rates = (4, 3, 2, 1)
    lines = [(F(1, g), 2*loss/g) for loss, g in zip(losses, rates)]

    def value(i, x):
        a, b = lines[i]
        return a + b*x

    cuts = {F(0), last}
    for (a, b), (c, d) in combinations(lines, 2):
        if b != d:
            x = (c-a)/(b-d)
            if 0 < x < last:
                cuts.add(x)
    cuts = sorted(cuts)
    points, active = [], []
    for left, right in zip(cuts, cuts[1:]):
        i = min(range(len(lines)), key=lambda k: value(k, (left+right)/2))
        for endpoint in (left, right):
            require(all(value(i, endpoint) <= value(k, endpoint) for k in range(4)),
                    "line leaves the lower envelope")
        if not active or active[-1] != i + 1:
            points.append((left, value(i, left)))
            active.append(i + 1)
    points.append((last, value(active[-1]-1, last)))
    return points, active


def check_figure():
    source = (ROOT / "paper/figures/competition.tex").read_text()
    # Only the two data curves use an explicit line width and start at (0,.25).
    paths = re.findall(r"\\draw\[(?:deepblue|burnt),line width=[^\]]+\]\s*"
                       r"(\(0,\.25\)[^;]+);", source)
    require(len(paths) == 2, "Figure 3 curve count changed")
    data = [
        ("prepared", (F(1), F(1, 2), F(1, 6), F(0)), [1, 2, 3, 4]),
        ("fixed", (F(1), F(1), F(1), F(0)), [1, 4]),
    ]
    for path, (label, losses, expected) in zip(paths, data):
        points, active = envelope(losses, F(71, 20))
        plotted = [tuple(F(z.strip("{}")) for z in pair.strip("()").split(","))
                   for pair in path.split("--")]
        require(active == expected and plotted == points, "incorrect curve for " + label)
        print(label, "active groups", active, "vertices",
              " ".join(f"({x},{y})" for x, y in points))


if __name__ == "__main__":
    check_family((1, 2), (2, 1), (F(1, 2), F(1)))
    check_family((1, 1, 2), (3, 2, 1), (F(1, 3), F(1, 2)))
    check_family((1, 2, 1, 5), (4, 3, 2, 1), (F(1, 4), F(1)))
    check_figure()
    for filename, checksum in FROZEN.items():
        require(sha256((ROOT / filename).read_bytes()).hexdigest() == checksum,
                "digest mismatch for " + filename)
    print("Unchanged row check source and prior receipt verified by SHA-256.")
