"""Finite algebra checks of the row projections in Theorems 7.6 and 7.9.

All arithmetic is exact over the Gaussian rationals. These examples check
the conjugations, cut indices and inverse formula. The estimates for general
matrices and slow time in the paper do not rely on this script.
"""
from itertools import accumulate
from random import Random

import sympy as sp


def equal(left, right, label):
    difference = left - right
    if isinstance(difference, sp.MatrixBase):
        if difference.applyfunc(sp.cancel).is_zero_matrix is True:
            return
    elif sp.cancel(difference) == 0:
        return
    raise ArithmeticError(label)


def check(ranks, rng):
    n = sum(ranks)
    cuts = list(accumulate(ranks, initial=0))
    blocks = list(zip(cuts, cuts[1:]))

    def matrix(m, k):
        def entry(i, j):
            return rng.randint(-2, 2) + sp.I * rng.randint(-2, 2)
        return sp.Matrix(m, k, entry)

    x = matrix(n, n) + 5 * sp.eye(n)
    shear = sp.eye(n)
    inverse = sp.eye(n)
    factors = []
    for index, (start, end) in enumerate(blocks):
        r = end - start
        factors.append(matrix(r, r) + (index + 1) * 5 * sp.eye(r))
        if start:
            shear[start:end, :start] = matrix(r, start)
            previous = x[:start, :]
            dual = previous.H * (previous * previous.H).inv()
            inverse[start:end, :start] = -(x[start:end, :] * dual).applyfunc(sp.cancel)
    v = sp.diag(*factors)
    if x.det() == 0 or v.det() == 0:
        raise ArithmeticError("singular test matrix")

    lower = inverse.inv()
    rows = (inverse * x).applyfunc(sp.cancel)
    equal(lower * rows, x, "block factorization")
    observed = shear * v * x
    for index, (start, end) in enumerate(blocks):
        # Orthogonalize the observed rows again, including the end shear.
        current = observed[start:end, :]
        if start:
            previous = observed[:start, :]
            projection = previous.H * (previous * previous.H).inv() * previous
            current = current * (sp.eye(n) - projection)
            equal(rows[start:end, :] * x[:start, :].H, sp.zeros(end-start, start),
                  "orthogonality to the preceding rows")
        equal(current, (v * rows)[start:end, :], "effect of the end shear")

        first = x[:end, :]
        gram = first * first.H
        final = observed[:end, :]
        equal((final * final.H).det(), abs(v[:end, :end].det())**2 * gram.det(),
              "measured leading volume")
        if end == n:
            continue
        # The last input block gives entries of L for every later block.
        # The first output block gives an entire row of L^{-1} below the diagonal.
        coeff = (x[end:, :] * first.H * gram.inv()).applyfunc(sp.cancel)
        equal(coeff[:, start:end], lower[end:, start:end], "forward cut")
        next_end = cuts[index+2]
        equal(coeff[:next_end-end, :], -inverse[end:next_end, :end], "inverse cut")
        for i in range(end, n):
            for j in range(end):
                alternate = first.copy()
                alternate[j, :] = x[i, :]
                equal((alternate * first.H).det(), gram.det() * coeff[i-end, j],
                      "replacement of a single row")
    print("Exact projection, inverse and volume checks passed for block sizes", ranks)


def run():
    rng = Random(427)
    for ranks in [(1, 2, 1), (2, 1, 3), (1, 2, 2, 1)]:
        check(ranks, rng)


if __name__ == "__main__":
    run()
