"""Exact arithmetic for the two scope checks in evidence/AFFECTED.md.

The small interpolation grids certify polynomial identities of known degrees.
The asymptotic arguments and the claims about the cited sources are analytic.
"""
from fractions import Fraction as F
from itertools import product


def require(condition, name):
    if not condition:
        raise ValueError(name)


def multiply(a, b):
    return tuple(tuple(sum(u*v for u, v in zip(row, col)) for col in zip(*b))
                 for row in a)


def det(a):
    return a[0][0] * a[1][1] - a[1][0] * a[0][1]


def a_r(x):
    return ((0, 1), (-2*x*x, 3*x))


def angular_tuples():
    # z = tan(theta). Clear 1+z^2 in each field. For A_R both
    # numerators are homogeneous quadratics with no explicit epsilon.
    def numerators(x, z):
        (a11, a12), (a21, a22) = a_r(x)
        actual = (a21 + a22*z) - z*(a11 + a12*z)  # (-z,1) A_R (1,z)^T
        printed = a21 + (a22 - a11)*z + a12*z*z  # [12], (9c)
        return actual, printed

    axes_and_sum = zip(numerators(0, 1), numerators(1, 0), numerators(1, 1), strict=True)
    return tuple((alpha, F(total - alpha - gamma, 2), gamma, 0)
                 for alpha, gamma, total in axes_and_sum)


def angular_square(coefficients):
    alpha, beta, gamma, rho = coefficients
    numerator = beta + rho*alpha
    radicand = beta**2 - gamma*alpha
    require(numerator > 0 and radicand > 0, "positive angular parameter")
    return numerator**2 / radicand


def common_zero():
    # q = 1/epsilon. S' + S J = q (A_R - x I) S,
    # where J is the unscaled generator for (r,v).
    # Both sides have degree at most 4 in x and 2 in q. Five by three
    # distinct nodes suffice, also for det S and the spectral data.
    for x, q in product(map(F, (-2, -1, 0, 1, 2)), map(F, (1, 2, 3))):
        a = a_r(x)
        require(det(a) == 2*x*x and a[0][0] + a[1][1] == 3*x, "roots")
        s = ((1, q*x), (x, 1 + q*x*x))
        ds = ((0, q), (1, 2*q*x))
        j = ((q*x, 0), (-1, 0))
        sj = multiply(s, j)
        left = tuple(tuple(q*(a[i][k] - (x if i == k else 0)) for k in (0, 1))
                     for i in (0, 1))
        right = tuple(tuple(ds[i][k]+sj[i][k] for k in (0, 1)) for i in (0, 1))
        require(det(s) == 1 and multiply(left, s) == right, "triangularization")
        if x == -1:
            require(multiply(s, ((q,), (1,))) == ((0,), (1,)), "entry")
    actual, printed = angular_tuples()
    require(actual == (-1, F(3, 2), -2, 0), "actual angular tuple")
    require(printed == (+1, F(3, 2), -2, 0), "printed (9c) angular tuple")
    squares = angular_square(actual), angular_square(printed)
    require(squares == (F(9), F(9, 17)), "angular parameters in (19)")
    # Integrate x on [-1,0] and 2x on [0,x1].
    x1_squared = -F(1, 2) * (0**2 - (-1)**2)
    low, high = F(2, 3), F(4, 5)
    require(low**2 < x1_squared < high**2, "predicted root")
    scalar = (high**2 - 1)/2
    action = lambda t: (t*t - 1 + max(F(0), t)**2)/2
    support = max(action(-F(1, 4)), action(F(1, 4)))
    require(scalar == -F(9, 50) and support == -F(7, 16), "scalar and support")
    require(action(high) == F(7, 50) and 2*support + action(high) == -F(147, 200),
            "physical correction exponent")
    print("M1  Exact characteristic data, determinant, change of variables and entry.")
    print("    (alpha, beta, gamma, rho) in (18), lambda_ang > 0 in (19)")
    for name, coeffs, square in zip(("actual", "printed (9c)"),
                                    (actual, printed), squares, strict=True):
        print(f"    {name} ({', '.join(map(str, coeffs))}), lambda_ang^2 = {square}")
    print(f"    Switched root squared {x1_squared}.")
    print("    On [2/3,4/5] the linear and correction exponents are at most -9/50 and -147/200.")


def diagonal():
    # Track epsilon times log of each positive diagonal entry.
    # The first integral and both terminal volume exponents are affine in r
    # on [0,1]. Endpoints here test the identities by continuity only.
    for r in (F(0), F(1), F(1, 2)):
        primitive = lambda t: t - (1+r)*t**3
        entry = primitive(0) - primitive(-1)
        at_b = (entry + 1, F(0))
        log_m = max(entry, F(0))
        loss = 1 + log_m - max(at_b)
        specified = 1 + log_m - at_b[0]
        require((entry, log_m, loss, specified) == (-r, 0, r, r), "terminal data")
        p = (1+r)/2
        require(loss-p == -(1-r)/2, "test exponent at p")
        # At each listed affine section, all exponents in this comparison
        # are affine in r. Signed differences isolate the open range 0<r<1.
        for x in (F(0), r/2, r, p, F(1)):
            true = (entry + x, F(0))
            predictor = (at_b[0] - (1-x), at_b[1])
            require(predictor == true, "left error")
            gap = predictor[0] - predictor[1]
            require(loss-x == specified-x == -gap, "two test exponents")
            extrapolated = max(at_b) - (1-x)
            require(max(true)-extrapolated == max(F(0), r-x), "prefix discrepancy")
            require((gap > 0) == (x > r) and (gap == 0) == (x == r), "ordering")
    print("M2  Integral -r, both losses r, both test exponents r-x, identical row images.")
    print("    At r=1/2, p=3/4, test exponent -1/4 at p. At x=1/4, order is reversed.")
    print("    The tie is at x=r. The excess over extrapolated (6.15) at k=1 is (r-x)_+.")


if __name__ == "__main__":
    common_zero()
    diagonal()
