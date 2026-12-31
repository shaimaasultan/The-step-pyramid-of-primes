"""The step pyramid of primes - a reference implementation.

Companion code for "The step pyramid of primes: a geometric view of the
6k +/- 1 structure" by Shaimaa Soltan.  Every function names the result it
implements.  Run this file to verify those results, or use it as a library.

    python pyramid.py verify            check the paper's claims
    python pyramid.py levels 1 20       the pyramid, levels 1 to 20
    python pyramid.py zigzag 5 60       the zigzag of 5 up to level 60
    python pyramid.py window 10**9 2000 sieve a window of 2,000 levels
    python pyramid.py twins 1 200       twin pairs among levels 1 to 200
    python pyramid.py nextprime 9973    the next prime, two ways
    python pyramid.py gaps 10**4 10**5 the largest gap between two levels

The pyramid places the positive integers three to a level, so level L holds
3L-2, 3L-1 and 3L.  Multiples of 3 fill the base vertex; every prime above 3
sits on one of the other two, alternating between them level by level.

MIT License.  Copyright (c) 2026 Shaimaa Soltan.  See LICENSE-CODE.
"""
from __future__ import annotations

import sys
from fractions import Fraction
from math import atan, atan2, comb, cos, exp, factorial, gamma, gcd, hypot, isqrt, log, pi, prod, sin, sqrt
from typing import Iterator, Sequence

__all__ = [
    "level", "vertex", "e_of", "candidate", "is_candidate",
    "odd_index", "level_to_odd_index", "odd_index_to_level", "drift",
    "zigzag_steps", "zigzag_levels", "zigzag_residues", "rotation",
    "odd_line_progression", "window_entry", "window_prime_levels",
    "first_new_marks", "next_prime_from_zigzag", "next_prime",
    "twin_parameter", "twin_levels", "cousin_levels",
    "twin_by_forms", "diagonal", "diagonal_is_new", "twin_square_window",
    "twin_coordinates", "square_window", "window_interior_strikes", "gap_residues", "next_candidate_multiple", "column_period", "vertex_gap", "gap_limits",
    "vertex_gap_bounds", "factorial_run", "covering_run", "triangle_angles", "triangle_tilt", "chains_through", "tilt_factors", "RHIND_2_OVER_N", "mean_split",
    "ulam_number", "diagonal_polynomial", "strike_classes", "spiral_constant",
    "diagonal_field", "strike_sieve", "gaussian_candidate", "gaussian_orbit", "gaussian_rectangles", "mirror_squares", "line_fit",
    "is_gaussian_prime", "mirror_match",
    "gaussian_exponent", "angle_decomposition", "arctan_formula",
    "odd_factorial_quotient", "factorial_formula", "wilson_root", "gaussian_gcd",
    "jacobi", "mirror_plane", "mirror_test", "strong_test", "circle_test", "wilson_test", "prime_check",
    "circle_rectangles", "principal_form", "form_points", "rectangle_test", "euler_factor",
    "split_bits", "class_from_bits", "zeta8_norm", "zeta8_factors", "zeta8_point",
    "zeta8_star", "octagonal_set",
    # Section 16 - the twelve sectors of the hexagonal plane
    "EISENSTEIN_UNITS", "eisenstein_norm", "eisenstein_prime", "eisenstein_point",
    "eisenstein_orbit", "eisenstein_sector",
    # Section 17 - counting the form x^2 + xy + y^2
    "form_disc", "eisenstein_reps", "loeschian", "ellipse_points", "ellipse_law",
    # Section 18 - one sector, and the sign of the twelve maps
    "eisenstein_sign_split", "fundamental_place", "sector_census",
    # Section 19 - the sign character and the race mod 3
    "prime_race", "race_bias", "race_normal",
    "mod30_progressions", "primes_upto",
]

# --------------------------------------------------------------------------
# Section 2 - the pyramid
# --------------------------------------------------------------------------

def level(n: int) -> int:
    """The level holding n.  L(n) = ceil(n/3)."""
    if n < 1:
        raise ValueError("n must be positive")
    return -(-n // 3)


def vertex(n: int) -> str:
    """Which vertex n sits on: 'base', 'right' or 'top' (Proposition 1)."""
    return ("base", "right", "top")[n % 3]


def e_of(L: int) -> int:
    """1 on an even level, 2 on an odd one.  The candidate is 3L - e."""
    return 1 if L % 2 == 0 else 2


def candidate(L: int) -> int:
    """The candidate vertex of level L: top if L is even, right if odd.

    Theorem 1: every prime above 3 sits on a candidate vertex.
    """
    return 3 * L - e_of(L)


def is_candidate(n: int) -> bool:
    """Whether n occupies a candidate vertex, i.e. n = +/-1 (mod 6)."""
    return n % 6 in (1, 5)


# --------------------------------------------------------------------------
# Section 7 - the odd line
# --------------------------------------------------------------------------

def odd_index(n: int) -> int:
    """The position of odd n among 1, 3, 5, 7, ... counted from 0."""
    if n % 2 == 0:
        raise ValueError("odd_index is defined for odd n")
    return (n - 1) // 2


def level_to_odd_index(L: int) -> int:
    """Odd index of the candidate of level L (Proposition 7).

    l = (3L - e - 1) / 2, so l = (3L-2)/2 on an even level and 3(L-1)/2 on
    an odd one.
    """
    return (3 * L - e_of(L) - 1) // 2


def odd_index_to_level(l: int) -> int:
    """Inverse of level_to_odd_index: L = ceil((2l + 1) / 3)."""
    return -(-(2 * l + 1) // 3)


def drift(L: int) -> int:
    """C = l - L, the gap between the two indexes.  C = floor(L/2) - 1.

    It depends only on the level, gaining 1 every two levels, and says
    nothing about what sits there.
    """
    return L // 2 - 1


# --------------------------------------------------------------------------
# Section 6 - the composite zigzags
# --------------------------------------------------------------------------

def zigzag_steps(p: int) -> tuple[int, int]:
    """The two level steps of the zigzag of p, long first (Theorem 2).

    long = 2p - 2Lp + 1, short = 2Lp - 1, and they sum to 2p.
    """
    Lp = level(p)
    return 2 * p - 2 * Lp + 1, 2 * Lp - 1


def zigzag_residues(p: int) -> tuple[int, int]:
    """The two residues of the zigzag of p modulo 2p (Corollaries 1 and 5).

    The zigzag levels are L = Lp and L = 2p + 1 - Lp, each modulo 2p.
    """
    Lp, per = level(p), 2 * p
    return Lp % per, (per + 1 - Lp) % per


def triangle_angles(p: int) -> dict[str, float]:
    """The triangle of p, in radians.  (Remark after Proposition 5)

    One period of the zigzag is a triangle over 2p levels, in the two
    steps of Theorem 2.  Scaled so the base is pi, the steps are two
    angles adding to pi, and the shorter is the phase of p at its own
    level in Proposition 5:

        phi = pi (2Lp - 1) / 2p = pi/3 - pi/(6p)   p = 5 (mod 6)
                                = pi/3 + pi/(6p)   p = 1 (mod 6)

    Splitting pi/3 off the longer gives the triangle (phi, pi/3,
    2pi/3 - phi): the equilateral one tilted by pi/(6p), or 30/p
    degrees.  Any candidate 6k +/- 1 has one - 25 included - so the
    tilt identifies p, not its primality.
    """
    if p % 6 not in (1, 5) or p < 5:
        raise ValueError("p must be a candidate 6k +/- 1, at least 5")
    a, b = zigzag_steps(p)
    phi = pi * (2 * level(p) - 1) / (2 * p)
    return {"phi": phi, "steps": (pi * a / (2 * p), pi * b / (2 * p)),
            "triangle": (phi, pi / 3, 2 * pi / 3 - phi),
            "tilt": phi - pi / 3}


def triangle_tilt(n: int) -> Fraction:
    """The tilt of n's triangle, angles measured in half-turns.

    With every triangle's angles adding to 1 they are 1/3 + tau,
    1/3, 1/3 - tau, where tau = +1/(6n) for n = 1 (mod 6) and
    -1/(6n) for n = 5 (mod 6).  Tilts multiply:
    tau(m k) = 6 tau(m) tau(k), so a composite's triangle is made
    from its factors' and a prime's cannot be.  (Remark after
    Proposition 5)
    """
    if n % 6 not in (1, 5) or n < 5:
        raise ValueError("n must be a candidate 6k +/- 1, at least 5")
    return Fraction(1 if n % 6 == 1 else -1, 6 * n)


def chains_through(n: int) -> list[int]:
    """Every candidate m <= n whose zigzag passes through n's level.

    The progressions of Corollary 1 make sense for any candidate m,
    and n's level is on m's exactly when m divides n.  So a prime
    has one chain, its own; a composite has at least two - it is
    where chains cross.  Trying every m is trial division; this is
    a description, not a shortcut.  (Remark after Proposition 5)
    """
    if n % 6 not in (1, 5) or n < 5:
        raise ValueError("n must be a candidate 6k +/- 1, at least 5")
    L = level(n)
    return [m for m in range(5, n + 1)
            if m % 6 in (1, 5) and L % (2 * m) in zigzag_residues(m)]


def tilt_factors(n: int) -> dict[str, object]:
    """How n's tilt breaks into prime tilts.  (Remark after Proposition 5)

    With n = p1 p2 ... pk (k counted with repetition),
    tau(n) = 6^(k-1) tau(p1) ... tau(pk).  The chains through n's
    level number prod(e_i + 1) - 1, which is 2^k - 1 = sum C(k, j)
    when the primes are distinct, and the tilt splits into two smaller
    tilts in (prod(e_i + 1) - 2) / 2 ways, rounded up for a square.
    A prime is k = 1: one chain, no split.  Finding these needs the
    factorisation, so this describes n rather than testing it.
    """
    if n % 6 not in (1, 5) or n < 5:
        raise ValueError("n must be a candidate 6k +/- 1, at least 5")
    f, m, d = {}, n, 5
    while d * d <= m:
        while m % d == 0:
            f[d] = f.get(d, 0) + 1
            m //= d
        d += 2
    if m > 1:
        f[m] = f.get(m, 0) + 1
    divisors = prod(e + 1 for e in f.values())
    return {"factors": f, "k": sum(f.values()),
            "product": 6 ** (sum(f.values()) - 1)
                       * prod(triangle_tilt(p) ** e for p, e in f.items()),
            "chains": divisors - 1, "splits": (divisors - 1) // 2}


# The 2/n entries of the Rhind papyrus used in the historical note
# after Proposition 5 (Chace's edition): denominators of the unit
# fractions, for the primes 5..19 and the composites n <= 99 cited.
RHIND_2_OVER_N: dict[int, tuple[int, ...]] = {
    5: (3, 15), 7: (4, 28), 11: (6, 66), 19: (12, 76, 114),
    15: (10, 30), 21: (14, 42), 25: (15, 75), 33: (22, 66), 35: (30, 42),
    39: (26, 78), 49: (28, 196), 51: (34, 102), 55: (30, 330),
    57: (38, 114), 65: (39, 195), 69: (46, 138), 75: (50, 150),
    77: (44, 308), 85: (51, 255), 87: (58, 174), 91: (70, 130),
    93: (62, 186), 95: (60, 380, 570),
}


def mean_split(p: int, q: int) -> tuple[int, int, int]:
    """The scribes' mean rule: 2/(pq) = 1/(p m) + 1/(q m), m = (p+q)/2.

    Returns (m, p m, q m).  For 5 and 7, m = 6 and the two terms are
    the tilts of 5 and 7; the papyrus uses this rule for 35 and 91.
    (Historical note after Proposition 5)
    """
    if (p + q) % 2:
        raise ValueError("p + q must be even")
    m = (p + q) // 2
    return m, p * m, q * m


def ulam_number(x: int, y: int) -> int:
    """The number at (x, y) in Ulam's square spiral.  (Section 9)

    1 sits at the origin and the spiral turns counter-clockwise,
    2 at (1, 0), 3 at (1, 1), 4 at (0, 1).  Ring k = max(|x|, |y|)
    ends at its bottom-right corner (k, -k) with (2k + 1)^2.
    """
    k = max(abs(x), abs(y))
    m = (2 * k + 1) ** 2
    if y == -k:
        return m - (k - x)
    if x == -k:
        return m - 2 * k - (y + k)
    if y == k:
        return m - 4 * k - (x + k)
    return m - 6 * k - (k - y)


def diagonal_polynomial(x0: int, y0: int, dx: int, dy: int) -> tuple[int, int, int]:
    """The quadratic along a diagonal ray of Ulam's spiral.  (Section 9)

    The points (x0 + n dx, y0 + n dy), with dx, dy = +/-1, carry the
    numbers 4n^2 + bn + c for every n >= n0, once the ray has settled
    on one side of the rings.  Returns (b, c, n0).
    """
    if abs(dx) != 1 or abs(dy) != 1:
        raise ValueError("a diagonal moves by +/-1 in both directions")
    u = lambda n: ulam_number(x0 + n * dx, y0 + n * dy)
    N = 4 * (abs(x0) + abs(y0)) + 8
    b = u(N + 1) - u(N) - 4 * (2 * N + 1)
    c = u(N) - 4 * N * N - b * N
    n0 = N
    while n0 > 0 and u(n0 - 1) == 4 * (n0 - 1) ** 2 + b * (n0 - 1) + c:
        n0 -= 1
    return b, c, n0


def strike_classes(b: int, c: int, p: int) -> list[int]:
    """The steps n mod p at which p divides 4n^2 + bn + c.  (Prop. 19)

    The spiral's version of a zigzag: 16 f(n) = (8n + b)^2 - D with
    D = b^2 - 16c, so for odd p there are 1 + (D/p) classes, and two
    classes mirror each other about -b/8, adding up to -b/4 mod p.
    """
    return [n for n in range(p) if (4 * n * n + b * n + c) % p == 0]


def spiral_constant(b: int, c: int, limit: int = 3000) -> float:
    """C(f) for f = 4n^2 + bn + c, the product over p <= limit of
    (1 - rho(p)/p) / (1 - 1/p), rho(p) the number of strike classes.
    The Bateman-Horn conjecture predicts about C(f) sum 1/log f(n)
    primes among f(1), ..., f(N).  (Section 9)
    """
    out = 1.0
    for p in primes_upto(limit):
        out *= (1 - len(strike_classes(b, c, p)) / p) / (1 - 1 / p)
    return out


# Imaginary quadratic fields whose integers factor uniquely (class
# number one): Q(sqrt(-d)) for these d, by Heegner, Baker and Stark.
CLASS_NUMBER_ONE = (1, 2, 3, 7, 11, 19, 43, 67, 163)


def diagonal_field(b: int, c: int) -> dict[str, int]:
    """A spiral diagonal as a norm form.  (Section 9)

    With b = 2 beta, 4 (4n^2 + bn + c) = (4n + beta)^2 + k, where
    k = 4c - beta^2, so f(n) lives in Q(sqrt(-k)): an odd prime p not
    dividing k strikes the diagonal exactly when -k is a square mod p,
    which is when p splits there.  d is the squarefree part of k.
    """
    if b % 2:
        raise ValueError("b must be even")
    beta = b // 2
    k = 4 * c - beta * beta
    d, q = k, 2
    while q * q <= d:
        while d % (q * q) == 0:
            d //= q * q
        q += 1
    return {"beta": beta, "k": k, "d": d}


def strike_sieve(a: int, b: int, c: int, limit: int) -> list[int]:
    """Every n in 0..limit with a n^2 + bn + c prime, by striking forward.

    Walk n once.  At its turn v[n] holds what no earlier prime removed:
    usually 1 or a single prime p, rarely a product of primes that first
    strike together (then it is factored).  Each prime found strikes its
    two mirrored classes, n and -b/a - n mod p, from there on.  For
    n^2 + 1 this is the sieve of the Gaussian primes n + i.  (Section 9)
    """
    f = lambda n: a * n * n + b * n + c
    v = [f(n) for n in range(limit + 1)]
    found = []
    for n in range(limit + 1):
        rest = v[n]
        if rest == 1:
            continue
        # A prime first striking at turn n has n as its smaller root.  When
        # b = 0 the roots are +-n, so p >= 2n, and two of them would exceed
        # what is left: below 4n^2 the rest is prime without a test.
        prime = (b == 0 and rest < 4 * n * n) or _is_prime(rest)
        if prime and rest == f(n):
            found.append(n)
        ps, q = [], 2
        while not prime:
            while q * q <= rest and rest % q:
                q += 1
            ps.append(q)
            while rest % q == 0:
                rest //= q
            prime = rest == 1 or _is_prime(rest)
        if rest > 1:
            ps.append(rest)
        for p in ps:
            if p > a * limit * limit + abs(b) * limit + abs(c):
                continue
            if (2 * a) % p:
                cls = {n % p, (-b * pow(a, -1, p) - n) % p}
            else:
                cls = {r for r in range(p) if f(r) % p == 0}
            for r in cls:
                start = r if r > n else r + p * ((n - r) // p + 1)
                for m in range(start, limit + 1, p):
                    while v[m] % p == 0:
                        v[m] //= p
    return found


def gaussian_candidate(x: int, y: int) -> bool:
    """Can x + yi be a Gaussian prime other than 1 + i and its rotations?

    Only if x and y have opposite parity: if they match, 1 + i divides
    x + yi, as x + yi = (1 + i)((x + y)/2 + i (y - x)/2).  The
    Gaussian 6k +/- 1: a candidate, not a test (3 + 4i has norm 25).
    """
    return (x - y) % 2 == 1


def gaussian_orbit(x: int, y: int) -> list[tuple[int, int]]:
    """The copies of x + yi under the 8 symmetries of the square.

    Sign changes and the diagonal flip y + xi = i(x - yi) are units times
    conjugates, so all of them are prime together (Corollary 19).  There
    are 8 copies, or 4 when x + yi lies on an axis or a diagonal.  The
    flip swaps even + i odd with odd + i even.
    """
    return sorted({(sx * a, sy * b) for a, b in ((x, y), (y, x))
                   for sx in (1, -1) for sy in (1, -1)})


def gaussian_rectangles(p: int) -> tuple[list[tuple[int, int]], list[tuple[int, int]]]:
    """The Gaussian primes of norm p (or of norm p^2 for p = 3 mod 4), in two rectangles.

    For p = 1 mod 4 write p = a^2 + b^2 with a odd and b even (one way only).
    The first rectangle +-a +- bi has every corner odd + i even; turning it
    by 90 degrees (multiplying by i) gives the second, +-b +- ai, every corner
    even + i odd.  For p = 3 mod 4 both flatten to segments: +-p and +-pi.
    For p = 2 there is one square, +-1 +- i, odd + i odd.
    """
    if p == 2:
        sq = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
        return sq, sq
    if p % 4 == 3:
        return [(p, 0), (-p, 0)], [(0, p), (0, -p)]
    a = next(a for a in range(1, isqrt(p) + 1, 2) if isqrt(p - a * a) ** 2 == p - a * a)
    b = isqrt(p - a * a)
    first = sorted({(sa * a, sb * b) for sa in (1, -1) for sb in (1, -1)})
    return first, sorted((-y, x) for x, y in first)


def mirror_squares(x: int, y: int) -> dict[str, float]:
    """Grid squares from the cell of x + yi to each of the four mirror lines.

    Each line runs through the middle of a row, a column or a diagonal of
    cells, so every count ends in a half: |y| - 1/2 to the real axis,
    |x| - 1/2 to the imaginary axis, and, along a row, |x - y| - 1/2 and
    |x + y| - 1/2 to the diagonals.  For a Gaussian prime other than
    +-1 +- i, the axes give one even and one odd count before the half,
    and both diagonals give odd ones (Proposition 20).
    """
    return {"real": abs(y) - 0.5, "imaginary": abs(x) - 0.5,
            "y=x": abs(x - y) - 0.5, "y=-x": abs(x + y) - 0.5}


def line_fit(points: list[tuple[int, int]], angle: float, power: float = 2) -> float:
    """Sum of |distance|^power from the points to the line through 0 at angle.

    For the Gaussian primes, power 2 gives the same sum for every angle,
    since each prime's eight copies lie on a circle.  Other powers have no
    settled winner: which line fits best changes with the radius, and the
    spread shrinks.  Being mirror lines, the axes and diagonals are balance
    points of the fit whatever the power.
    """
    s, c = sin(angle), cos(angle)
    return sum(abs(x * s - y * c) ** power for x, y in points)


def is_gaussian_prime(x: int, y: int) -> bool:
    """x + yi is a Gaussian prime: on an axis, |x + y| is a prime 3 mod 4; else x^2 + y^2 is prime."""
    x, y = abs(x), abs(y)
    if x == 0 or y == 0:
        return _is_prime(x + y) and (x + y) % 4 == 3
    return _is_prime(x * x + y * y)


def mirror_match(line: str, c: float = 0, R: int = 40) -> float:
    """Percent (2c a whole number) of Gaussian primes in |x|, |y| <= R whose mirror image in a line is prime.

    line "x" is the vertical line x = c, "y" the horizontal line y = c,
    "y=x" the line y = x + c and "y=-x" the line y = -x + c.  Only the
    axes and the diagonals through 0 give 100.  A line at a multiple of 5
    (and, more weakly, of 13, 17, ...) is a partial mirror: it keeps which
    points have a norm divisible by 5, though not which are prime.  (Remark
    after Corollary 19.)
    """
    flip = {"x": lambda x, y: (2 * c - x, y), "y": lambda x, y: (x, 2 * c - y),
            "y=x": lambda x, y: (y - c, x + c), "y=-x": lambda x, y: (c - y, c - x)}[line]
    hit = total = 0
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            if not is_gaussian_prime(x, y):
                continue
            u, v = (int(t) for t in flip(x, y))              # 2c is a whole number
            if max(abs(u), abs(v)) > R:
                continue
            total += 1
            hit += is_gaussian_prime(u, v)
    return round(100 * hit / total, 1)


def gaussian_exponent(p: int) -> tuple[float, float]:
    """The exponent of p's Gaussian prime: a + bi = e^(r + i theta).  (Section 10)

    For p = 1 mod 4, a + bi is the odd + i even corner of p = a^2 + b^2, so
    r = (1/2) ln p and theta = arctan(b/a), strictly between 0 and pi/2.  Its
    eight copies are e^(r + i(+-theta + k pi/2)).  For p = 2 the prime is
    1 + i, theta = pi/4; for p = 3 mod 4 it is p itself, r = ln p, theta = 0.
    """
    if p == 2:
        return log(2) / 2, pi / 4
    if p % 4 == 3:
        return log(p), 0.0
    (a, b) = max(gaussian_rectangles(p)[0])
    return log(p) / 2, atan2(b, a)


def angle_decomposition(n: int) -> list[tuple[int, int, int]]:
    """arctan(1/n) as a sum of prime angles, mod pi/2.  (Section 10)

    Returns (p, e, sign) for each p^e exactly dividing n^2 + 1, so that
    arctan(1/n) = sum of sign * e * theta_p  (mod pi/2), theta_p from
    gaussian_exponent.  The sign is the strike class: +1 when the corner
    a + bi divides n + i, that is n = a/b (mod p), and -1 when its
    conjugate does, n = -a/b.  Only 2 and primes 1 mod 4 divide n^2 + 1.
    """
    m, out, q = n * n + 1, [], 2
    while m > 1:
        if q * q > m:
            q = m
        if m % q == 0:
            e = 0
            while m % q == 0:
                m //= q
                e += 1
            if q == 2:
                out.append((2, e, 1))
            else:
                (a, b) = max(gaussian_rectangles(q)[0])
                out.append((q, e, 1 if (n - a * pow(b, -1, q)) % q == 0 else -1))
        q += 1
    return out


def arctan_formula(terms: list[tuple[int, int]]) -> bool:
    """Is sum of c * arctan(1/n) over (c, n) exactly pi/4?  (Section 10)

    Exact, in the Gaussian integers: the product of (n + i)^c, with the
    conjugate for c < 0, must be a positive multiple of 1 + i.  Euler's
    [(1, 2), (1, 3)] and Machin's [(4, 5), (-1, 239)] both are.
    """
    x, y = 1, 0
    for c, n in terms:
        u, v = n, (1 if c > 0 else -1)
        for _ in range(abs(c)):
            x, y = x * u - y * v, x * v + y * u
    return x == y and x > 0


def odd_factorial_quotient(x: float) -> float:
    """x! / (2^((x-1)/2) ((x-1)/2)!), the block in the author's formula.  (Section 11)

    For odd x it is the double factorial x!! = x (x - 2) ... 3 * 1, since
    x! = x!! (x - 1)!! and (x - 1)!! = 2^((x-1)/2) ((x-1)/2)!.  For other
    real x > -1 the factorials are read as Gamma(x + 1).
    """
    return gamma(x + 1) / (2 ** ((x - 1) / 2) * gamma((x + 1) / 2))


def factorial_formula(x: float) -> float:
    """The author's formula: (sqrt F(x) + x sqrt F(x-2)) / (2 sqrt F(x)) - 1/2.

    F is odd_factorial_quotient.  Since F(x) = x F(x - 2), the value is
    sqrt(x)/2 for every real x > 1, prime or not.  (Section 11)
    """
    F = odd_factorial_quotient
    return (sqrt(F(x)) + x * sqrt(F(x - 2))) / (2 * sqrt(F(x))) - 0.5


def wilson_root(p: int) -> int:
    """((p-1)/2)! mod p.  For p = 1 mod 4 its square is -1 mod p.  (Section 11)

    By Wilson's theorem, so it is one of p's two strike classes on n^2 + 1.
    """
    r = 1
    for k in range(2, (p - 1) // 2 + 1):
        r = r * k % p
    return r


def gaussian_gcd(a: tuple[int, int], b: tuple[int, int]) -> list[tuple[int, int]]:
    """Euclid's algorithm in the Gaussian integers; the steps, gcd last.

    gaussian_gcd((p, 0), (wilson_root(p), 1)) ends at a Gaussian prime of
    norm p, a point of p's circle.  (Section 11)
    """
    steps = [a, b]
    while b != (0, 0):
        (x, y), (u, v) = a, b
        n = u * u + v * v
        qr = (2 * (x * u + y * v) + n) // (2 * n)          # nearest whole parts
        qi = (2 * (y * u - x * v) + n) // (2 * n)
        a, b = b, (x - (qr * u - qi * v), y - (qr * v + qi * u))
        steps.append(b)
    return steps[:-1]


def jacobi(a: int, n: int) -> int:
    """The Jacobi symbol (a/n) for odd n > 0: +1, -1, or 0 when gcd(a, n) > 1.  (Section 12)"""
    a %= n
    r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            r = -r
        a %= n
    return r if n == 1 else 0


def mirror_plane(n: int) -> int:
    """The first D in -1, 2, -2, 3, -3, 5, ... with jacobi(D, n) = -1, or 0.  (Section 12)

    In Z[sqrt D] a prime n with (D/n) = -1 stays prime: it sits on the axis
    of that plane, as p = 3 mod 4 does among the Gaussian integers (D = -1).
    0 means some D shares a factor with n before such a D is found.
    """
    d = 1
    while True:
        for D in ((-1,) if d == 1 else (d, -d)):
            if D > 0 and isqrt(D) ** 2 == D:
                continue
            j = jacobi(D, n)
            if j == -1:
                return D
            if j == 0 and gcd(D, n) < n:
                return 0
        d += 1


def mirror_test(n: int) -> bool:
    """The mirror: z^n = conj(z) (mod n) for z = 2 + sqrt D in the plane of n.  (Section 12)

    Raising z = e^(r + i theta) to the n-th power multiplies its angle by n;
    for a prime n that stays prime in Z[sqrt D], this is Frobenius, which
    reflects z in the real axis.  Odd n > 1, not a square.
    """
    if n < 2 or n % 2 == 0:
        return n == 2
    if isqrt(n) ** 2 == n:
        return False
    D = mirror_plane(n)
    if D == 0:
        return any(n == q for q in (3, 5, 7))
    g = gcd(4 - D, n)                                          # z must be a unit mod n
    if g != 1:
        return g == n and _is_prime(n)
    x, y, r0, r1, e = 2, 1, 1, 0, n
    while e:
        if e & 1:
            r0, r1 = (r0 * x + D * r1 * y) % n, (r0 * y + r1 * x) % n
        x, y = (x * x + D * y * y) % n, (2 * x * y) % n
        e >>= 1
    return (r0, r1) == (2, n - 1)


def strong_test(n: int, a: int = 2) -> bool:
    """The strong (Miller-Rabin) test of odd n > 2 to the base a.  (Section 12)"""
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    x = pow(a, d, n)
    if x in (1, n - 1):
        return True
    for _ in range(r - 1):
        x = x * x % n
        if x == n - 1:
            return True
    return False


def circle_test(n: int) -> bool:
    """Exact test for n = 1 mod 4, from the circle.  (Section 12)

    n is prime exactly when it is not a square and has one a^2 + b^2 with
    a > b > 0, with gcd(a, b) = 1.  About sqrt(n)/2 steps.
    """
    if n % 4 != 1 or n == 1 or isqrt(n) ** 2 == n:
        return False
    reps = [(isqrt(n - b * b), b) for b in range(1, isqrt(n // 2) + 1)
            if isqrt(n - b * b) ** 2 == n - b * b and isqrt(n - b * b) > b]
    return len(reps) == 1 and gcd(*reps[0]) == 1


def wilson_test(n: int) -> bool:
    """Exact test from Wilson's theorem: (n - 1)! = -1 (mod n).  About n steps.  (Section 12)"""
    if n < 2:
        return False
    f = 1
    for k in range(2, n):
        f = f * k % n
    return f == n - 1


def prime_check(n: int) -> tuple[bool, str]:
    """The pyramid, the strong test to base 2 and the mirror, with the reason.  (Section 12)

    Fast (about log n steps).  It agrees with a sieve below 3,000,000; like
    the Baillie-PSW test it follows, it has no known counterexample but no
    proof either.  _is_prime is the proven test, exact below 2^64.
    """
    if n < 2:
        return False, "below 2"
    if n in (2, 3):
        return True, "2 and 3 are the base of the pyramid"
    if n % 6 not in (1, 5):
        return False, f"{n} = 6k + {n % 6}: not a candidate vertex, divisible by {2 if n % 2 == 0 else 3}"
    for q in (5, 7, 11, 13):
        if n % q == 0:
            return n == q, f"{n} is {'the prime ' + str(q) if n == q else 'divisible by ' + str(q)}"
    if not strong_test(n):
        return False, "fails the strong test to base 2"
    if not mirror_test(n):
        return False, f"fails the mirror: (2 + sqrt({mirror_plane(n)}))^n is not the conjugate mod n"
    return True, f"probable prime: 6k +- 1, strong base 2, and the mirror in Z[sqrt({mirror_plane(n)})]"


def circle_rectangles(n: int) -> list[tuple[int, int]]:
    """Every (a, b) with a >= b >= 0 and a^2 + b^2 = n: one per rectangle on the circle.

    A pair with a > b > 0 stands for a rectangle of eight points, +-a +- bi
    and its quarter turn; b = 0 or a = b stands for four points on an axis
    or a diagonal.  (Section 13)
    """
    out = []
    for b in range(isqrt(n // 2) + 1):
        a = isqrt(n - b * b)
        if a * a + b * b == n and a >= b:
            out.append((a, b))
    return out


def principal_form(d: int) -> dict[str, object]:
    """The principal form of Q(sqrt(-d)), its discriminant and its units.  (Section 13)

    For d = 3 mod 4 it is x^2 + xy + ((1 + d)/4) y^2, of discriminant -d;
    otherwise x^2 + d y^2, of discriminant -4d.  The units are 4 for d = 1
    (the circle, where each rectangle has eight points), 6 for d = 3, and
    2 for the rest.
    """
    if d % 4 == 3:
        abc, disc = (1, 1, (1 + d) // 4), -d
    else:
        abc, disc = (1, 0, d), -4 * d
    return {"abc": abc, "disc": disc, "units": 4 if d == 1 else 6 if d == 3 else 2}


def form_points(n: int, d: int) -> list[tuple[int, int]]:
    """Every (x, y) with the principal form of Q(sqrt(-d)) equal to n.  (Section 13)

    For d = 1 these are the lattice points of the circle x^2 + y^2 = n; for
    the other eight d of CLASS_NUMBER_ONE they are the points of an ellipse.
    """
    A, B, C = principal_form(d)["abc"]
    disc = principal_form(d)["disc"]
    out = []
    ylim = isqrt(4 * n * A // -disc) if disc else 0
    for y in range(-ylim, ylim + 1):
        r = 4 * A * n - (-disc) * y * y                   # (2Ax + By)^2 = 4An - |disc| y^2
        u = isqrt(r)
        if u * u != r:
            continue
        for uu in {u, -u}:
            if (uu - B * y) % (2 * A) == 0:
                out.append(((uu - B * y) // (2 * A), y))
    return sorted(set(out))


def rectangle_test(n: int) -> tuple[bool | None, int]:
    """Is odd n prime, counted off the circle or an ellipse?  (Section 13)

    In the first field of CLASS_NUMBER_ONE where n splits, n is prime exactly
    when the principal form represents it in 2w ways, w the units, and every
    representation is primitive: one rectangle, and no common factor.  Each
    extra prime factor doubles the count.  None means no field splits n, so
    the test cannot decide; that happens for about one odd number in 300.
    """
    for d in CLASS_NUMBER_ONE:
        f = principal_form(d)
        if n % abs(f["disc"]) == 0 or jacobi(f["disc"], n) != 1:
            continue
        pts = form_points(n, d)
        return len(pts) == 2 * f["units"] and all(gcd(x, y) == 1 for x, y in pts), d
    return None, 0


def euler_factor(n: int) -> int:
    """A proper factor of n from two of its rectangles, or 0.  (Section 13)

    Euler's method: if n = a^2 + b^2 = c^2 + d^2 in two ways, then the
    greatest common divisor of n with ac + bd, ac - bd, ad + bc or ad - bc
    is a proper factor.  (Section 13)
    """
    r = [p for p in circle_rectangles(n) if p[1] > 0]
    for i, (a, b) in enumerate(r):
        for (c, e) in r[i + 1:]:
            for g in (gcd(n, a * c + b * e), gcd(n, a * c - b * e),
                      gcd(n, a * e + b * c), gcd(n, a * e - b * c)):
                if 1 < g < n:
                    return g
    return 0


# The eight classes mod 24, and the plane of the eighth roots of unity.
CLASSES_MOD_24 = (1, 5, 7, 11, 13, 17, 19, 23)


def split_bits(p: int) -> tuple[bool, bool, bool]:
    """Does p split in Q(i), in Q(sqrt(-2)) and in Q(sqrt(-3))?  (Section 14)

    Three planes of CLASS_NUMBER_ONE, of discriminant -4, -8 and -3, so the
    three answers depend on p mod 4, mod 8 and mod 3 and nothing else.
    """
    return tuple(jacobi(principal_form(d)["disc"], p) == 1 for d in (1, 2, 3))


def class_from_bits(bits: tuple[bool, bool, bool]) -> int:
    """The class mod 24 that those three answers name.  (Proposition 27)

    (Z/24)* has eight elements and every one squares to 1, so it is three
    independent yes-or-no choices, and the three planes are the three.
    """
    for r in CLASSES_MOD_24:
        if (r % 4 == 1, r % 8 in (1, 3), r % 3 == 1) == tuple(bits):
            return r
    raise ValueError("no class")


def zeta8_norm(a: int, b: int, c: int, d: int) -> int:
    """The norm of a + b z + c z^2 + d z^3 in Z[z], z = (1 + i)/sqrt(2).  (Section 15)

    The four embeddings pair off into |sigma_1|^2 = A + B sqrt(2) and
    |sigma_3|^2 = A - B sqrt(2), so the quartic norm is the Q(sqrt(2)) norm
    A^2 - 2B^2 of them, with A the sum of the squares of the coefficients.
    """
    A = a * a + b * b + c * c + d * d
    B = a * b + b * c + c * d - d * a
    return A * A - 2 * B * B


def zeta8_factors(p: int) -> int:
    """How many primes of Z[zeta8] lie over p.  (Proposition 28)

    2 is totally ramified, 2 = unit (1 - z)^4, so one prime lies over it.
    For odd p the count is 4 / f with f the order of p mod 8: four primes of
    norm p when p = 1 (mod 8), and otherwise two of norm p^2.
    """
    if p == 2:
        return 1
    f = 1
    while pow(p, f, 8) != 1:
        f += 1
    return 4 // f


def zeta8_point(a: int, b: int, c: int, d: int) -> complex:
    """a + b z + c z^2 + d z^3 as a point of the plane, z = (1 + i)/sqrt(2)."""
    r = sqrt(0.5)
    return complex(a + (b - d) * r, c + (b + d) * r)


def zeta8_star(a: int, b: int, c: int, d: int) -> complex:
    """Its conjugate under z -> z^3: the inner point that the window judges."""
    r = sqrt(0.5)
    return complex(a + (d - b) * r, -c + (b + d) * r)


def octagonal_set(radius: float) -> list[tuple[int, int, int, int]]:
    """Z[zeta8] cut down to a discrete eight-fold point set.  (Section 15)

    Z[zeta8] is dense in the plane, so keep only the points whose conjugate
    falls inside a regular octagon of apothem (1 + sqrt(2))/2: the window of
    the Ammann-Beenker tiling.  Turning a point by z sends its coefficients
    to (-d, a, b, c) and its conjugate by z^3, which the octagon survives, so
    the set is carried onto itself by every eighth of a turn.
    """
    lim = (1 + sqrt(2)) / 2
    out, R = [], int(radius + 4)
    for a in range(-R, R + 1):
        for b in range(-R, R + 1):
            for c in range(-R, R + 1):
                for d in range(-R, R + 1):
                    w = zeta8_star(a, b, c, d)
                    if max(abs(w.real), abs(w.imag),
                           abs(w.real + w.imag) / sqrt(2),
                           abs(w.real - w.imag) / sqrt(2)) > lim:
                        continue
                    if abs(zeta8_point(a, b, c, d)) <= radius:
                        out.append((a, b, c, d))
    return sorted(out)


# ---------------------------------------------------------------- Section 16
# The hexagonal plane folds into twelve sectors, as the Gaussian folds into
# eight.  Points are written a + b w, w = (-1 + sqrt(-3))/2, so that w^2 =
# -1 - w and the norm is the form x^2 + xy + y^2 of Section 13 in the variables
# (a, -b).  Six units give six mirror lines and so twelve sectors of 30 degrees.

EISENSTEIN_UNITS = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))


def eisenstein_norm(a: int, b: int) -> int:
    """The norm of a + b w, w = (-1 + sqrt(-3))/2.  (Section 16)

    >>> eisenstein_norm(1, 1), eisenstein_norm(2, 1), eisenstein_norm(3, 1)
    (1, 3, 7)
    """
    return a * a - a * b + b * b


def eisenstein_prime(a: int, b: int) -> bool:
    """Is a + b w an Eisenstein prime?  (Section 16)

    Its norm is prime, or its norm is the square of a prime q = 2 (mod 3),
    which stays whole because it does not split in this plane.

    >>> eisenstein_prime(3, 1), eisenstein_prime(2, 1), eisenstein_prime(2, 0)
    (True, True, True)
    >>> eisenstein_prime(4, 0), eisenstein_prime(1, 0)
    (False, False)
    """
    n = eisenstein_norm(a, b)
    if n < 2:
        return False
    if _is_prime(n):
        return True
    r = isqrt(n)
    return r * r == n and _is_prime(r) and r % 3 == 2


def eisenstein_point(a: int, b: int) -> complex:
    """Where a + b w sits in the plane.  (Section 16)"""
    return complex(a - b / 2, b * sqrt(3) / 2)


def _eis_mul(p: tuple[int, int], u: tuple[int, int]) -> tuple[int, int]:
    """(a + b w)(c + d w), using w^2 = -1 - w."""
    a, b = p
    c, d = u
    return (a * c - b * d, a * d + b * c - b * d)


def eisenstein_orbit(a: int, b: int) -> list[tuple[int, int]]:
    """The images of a + b w under the twelve symmetries of the plane.

    The six units act by multiplication, and conjugation sends a + b w to
    (a - b) - b w.  Together they are the twelve maps that carry the lattice
    onto itself.  A point off every mirror line has twelve images; one on a
    mirror line has six.  Every image is prime exactly when the point is.
    (Section 16)

    >>> len(eisenstein_orbit(3, 1)), len(eisenstein_orbit(2, 0))
    (12, 6)
    >>> sorted(eisenstein_orbit(1, 0)) == sorted(EISENSTEIN_UNITS)
    True
    """
    z = (a, b)
    conj = (a - b, -b)
    return sorted({_eis_mul(q, u) for q in (z, conj) for u in EISENSTEIN_UNITS})


def eisenstein_sector(a: int, b: int) -> int | None:
    """Which of the twelve 30-degree sectors a + b w falls in, or None.

    None means the point lies on one of the six mirror lines, which are the
    sectors' shared edges and belong to no sector.  (Section 16)

    >>> eisenstein_sector(3, 1), eisenstein_sector(1, 3)
    (0, 3)
    >>> eisenstein_sector(1, 0) is None, eisenstein_sector(2, 1) is None
    (True, True)
    """
    if a == 0 and b == 0:
        return None
    z = eisenstein_point(a, b)
    t = (atan2(z.imag, z.real) % (2 * pi)) / (pi / 6)
    return None if abs(t - round(t)) < 1e-9 else int(t) % 12


# ---------------------------------------------------------------- Section 17
# The form x^2 + b x y + y^2 has matrix [[1, b/2], [b/2, 1]], determinant
# 1 - b^2/4 and discriminant D = b^2 - 4.  For b = 0 it is the Gaussian
# x^2 + y^2 and for b = 1 the hexagonal x^2 + xy + y^2, whose completed square
# (x + y/2)^2 + (3/4) y^2 shows the determinant 3/4 directly.  When D < 0 the
# level set is an ellipse of area 2 pi N / sqrt|D|, which is the counting law.

def form_disc(b: int) -> int:
    """The discriminant of x^2 + b x y + y^2, which is b^2 - 4.  (Section 17)

    Negative for b = -1, 0, 1, the three values that give an ellipse: the
    hexagonal plane twice and the Gaussian plane once.

    >>> form_disc(0), form_disc(1), form_disc(-1), form_disc(2)
    (-4, -3, -3, 0)
    """
    return b * b - 4


def ellipse_law(limit: float, b: int = 1) -> float:
    """How many points the law expects inside x^2 + b x y + y^2 <= limit.

    The area of the ellipse, 2 pi N / sqrt|D|, equal to pi N / sqrt(det).
    For b = 1 that is 2 pi N / sqrt 3, and for b = 0 the familiar pi N.
    (Section 17)

    >>> round(ellipse_law(1000, 1), 1), round(ellipse_law(1000, 0), 1)
    (3627.6, 3141.6)
    """
    d = form_disc(b)
    if d >= 0:
        raise ValueError(f"x^2 + {b}xy + y^2 has discriminant {d} >= 0: no ellipse")
    return 2 * pi * limit / sqrt(-d)


def ellipse_points(limit: int, b: int = 1) -> int:
    """The points, counted exactly, with 0 < x^2 + b x y + y^2 <= limit.

    >>> ellipse_points(100), ellipse_points(100, 0)
    (366, 316)
    """
    d = form_disc(b)
    if d >= 0:
        raise ValueError(f"x^2 + {b}xy + y^2 has discriminant {d} >= 0: no ellipse")
    reach = isqrt(4 * limit // -d) + 2
    total = 0
    for x in range(-reach, reach + 1):
        for y in range(-reach, reach + 1):
            n = x * x + b * x * y + y * y
            if 0 < n <= limit:
                total += 1
    return total


def eisenstein_reps(n: int) -> int:
    """How many pairs (x, y) have x^2 + xy + y^2 = n.

    Six times the divisors of n that are 1 mod 3, less those that are 2 mod 3:
    the six is the unit count, as four is in the Gaussian two-square count.
    (Section 17)

    >>> [eisenstein_reps(n) for n in (1, 3, 7, 13, 49, 91)]
    [6, 6, 12, 12, 18, 24]
    >>> eisenstein_reps(2), eisenstein_reps(5)
    (0, 0)
    """
    if n < 1:
        return 0
    good = bad = 0
    i = 1
    while i * i <= n:
        if n % i == 0:
            for d in {i, n // i}:
                if d % 3 == 1:
                    good += 1
                elif d % 3 == 2:
                    bad += 1
        i += 1
    return 6 * (good - bad)


def loeschian(n: int) -> bool:
    """Is n of the form x^2 + xy + y^2?

    It is exactly when every prime q = 2 (mod 3) divides n to an even power,
    since those primes stay whole in the hexagonal plane.  (Section 17)

    >>> [n for n in range(1, 30) if loeschian(n)]
    [1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28]
    >>> loeschian(2), loeschian(4), loeschian(10), loeschian(100)
    (False, True, False, True)
    """
    if n < 1:
        return False
    m = n
    q = 2
    while q * q <= m:
        if m % q == 0:
            e = 0
            while m % q == 0:
                m //= q
                e += 1
            if q % 3 == 2 and e % 2:
                return False
        q += 1
    return not (m > 1 and m % 3 == 2)


# ---------------------------------------------------------------- Section 18


def eisenstein_sign_split(a: int, b: int) -> tuple[int, int]:
    """How the twelve symmetries of the plane split by sign at a + b w.

    Six of the twelve maps are rotations, of determinant +1, and six are
    reflections, of determinant -1.  Off every mirror line the orbit has
    twelve points, each reached by a single map, so the pair is (12, 0) and
    the signs fall six and six.  On a mirror line the orbit has six points
    and each is reached by one rotation and one reflection, so the sign
    cannot tell them apart and the pair is (0, 6).  (Section 18)

    >>> eisenstein_sign_split(11, 3)
    (12, 0)
    >>> eisenstein_sign_split(2, 0), eisenstein_sign_split(2, 1)
    ((0, 6), (0, 6))
    """
    seen: dict[tuple[int, int], set[int]] = {}
    for q, sign in (((a, b), 1), ((a - b, -b), -1)):
        for u in EISENSTEIN_UNITS:
            seen.setdefault(_eis_mul(q, u), set()).add(sign)
    return (sum(1 for v in seen.values() if len(v) == 1),
            sum(1 for v in seen.values() if len(v) == 2))


def fundamental_place(a: int, b: int) -> str | None:
    """Where a + b w sits in the sector from 0 to 30 degrees, if it sits there.

    Drawn in the plane the point has x = a - b/2 and y = b sqrt3 / 2, so the
    ray at 0 degrees is b = 0 with a > 0, the ray at 30 degrees is a = 2b with
    b > 0, and the open wedge between them is b > 0 with a > 2b.  No square
    roots are needed: the three tests are exact in integers.  (Section 18)

    >>> fundamental_place(5, 1), fundamental_place(2, 0), fundamental_place(2, 1)
    ('inside', 'unit line', 'mid line')
    >>> fundamental_place(1, 3) is None, fundamental_place(0, 0) is None
    (True, True)
    """
    if b == 0 and a > 0:
        return "unit line"
    if b > 0 and a == 2 * b:
        return "mid line"
    if b > 0 and a > 2 * b:
        return "inside"
    return None


def sector_census(limit: int) -> tuple[int, int, int, int]:
    """Eisenstein primes of norm at most limit, placed in the one sector.

    Returns how many lie strictly inside the sector, how many on its unit-line
    ray, how many on its mid-line ray, and how many lie in the whole plane.
    The twelve maps then account for every prime exactly once, the ones on a
    ray being counted six times rather than twelve:

        12 * inside + 6 * (unit + mid) = total.          (Section 18)

    >>> sector_census(400)
    (37, 4, 1, 474)
    >>> i, u, m, t = sector_census(2000); (i, u, m, t), 12 * i + 6 * (u + m) == t
    ((148, 7, 1, 1824), True)
    """
    reach = isqrt(4 * limit // 3) + 2
    inside = unit = mid = total = 0
    for a in range(-reach, reach + 1):
        for b in range(-reach, reach + 1):
            if (a, b) == (0, 0) or eisenstein_norm(a, b) > limit:
                continue
            if not eisenstein_prime(a, b):
                continue
            total += 1
            place = fundamental_place(a, b)
            if place == "inside":
                inside += 1
            elif place == "unit line":
                unit += 1
            elif place == "mid line":
                mid += 1
    return inside, unit, mid, total


# ---------------------------------------------------------------- Section 19


def prime_race(x: int) -> tuple[int, int]:
    """The rational primes up to x, split by class mod 3.

    Returns (how many are 1 mod 3, how many are 2 mod 3).  The first are the
    primes that split in the hexagonal plane and carry a full twelve-point
    orbit; the second are the inert ones, whose orbit collapses to six.  The
    ramified 3 belongs to neither and is left out.  (Section 19)

    >>> prime_race(100)
    (11, 13)
    >>> a, b = prime_race(100000); (a, b, b - a)
    (4784, 4807, 23)
    """
    return (sum(1 for q in primes_upto(x) if q % 3 == 1),
            sum(1 for q in primes_upto(x) if q % 3 == 2))


def race_bias(x: int) -> int:
    """The mean value of the race mod 3: the inert primes below sqrt x.

    Every square of a prime other than 3 is 1 mod 3, so the class 1 mod 3
    carries a systematic deficit of one for each inert prime q with q*q <= x.
    That count is exactly the number of primes Section 18 places on the
    unit-line ray of the one sector, and it is the mean value that
    pi(x;3,2) - pi(x;3,1) oscillates about.  (Section 19)

    >>> race_bias(400), race_bias(40000), race_bias(10**7)
    (4, 24, 229)
    >>> race_bias(400) == sector_census(400)[1]
    True
    """
    return sum(1 for q in primes_upto(isqrt(x)) if q % 3 == 2)


def race_normal(x: int) -> float:
    """The race mod 3, scaled so that its mean value is 1.

    (log x / sqrt x) * (pi(x;3,2) - pi(x;3,1)).  The scaling is the size of
    race_bias(x), so this hovers about 1 and dips below only when the
    oscillation from the zeros of L(s, chi_-3) runs against the bias.  Its
    going negative at all is Littlewood\'s theorem, and the first x where it
    does is far past anything here.  (Section 19)

    >>> round(race_normal(100), 3), round(race_normal(100000), 3)
    (0.921, 0.837)
    """
    if x < 3:
        return 0.0
    a, b = prime_race(x)
    return (log(x) / sqrt(x)) * (b - a)


def zigzag_levels(p: int, limit: int, start: int = 1) -> Iterator[int]:
    """Levels in [start, limit] whose candidate is a multiple of p.

    Corollary 5 in closed form, entered by Proposition 9 so that nothing
    below `start` is visited.  Yielded in ascending order, the two branches
    interleaving in the long and short steps of Theorem 2.
    """
    per = 2 * p
    nxt = sorted(window_entry(start, r, per) for r in zigzag_residues(p))
    while nxt[0] <= limit:
        yield nxt[0]
        nxt[0] += per
        nxt.sort()


def rotation(p: int, turns: int = 1) -> list[tuple[int, int, str]]:
    """Every multiple of p, candidate or not, as (multiple, level, vertex).

    Proposition 3: the multiples cycle through the three vertices, climbing
    exactly p levels per turn.
    """
    out = []
    for m in range(1, 3 * turns + 1):
        n = p * m
        out.append((n, level(n), vertex(n)))
    return out


def odd_line_progression(p: int, count: int) -> list[int]:
    """Odd indexes of the odd multiples of p (Proposition 8).

    On the odd line the zigzag straightens into one progression of step p:
    l = lp + p*j, where lp = (p-1)/2.  The term at index j is a multiple of
    3 exactly when j = 1 (mod 3), whatever p is; dropping those and mapping
    back by odd_index_to_level recovers the two pyramid progressions.
    """
    lp = (p - 1) // 2
    return [lp + p * j for j in range(count)]


# --------------------------------------------------------------------------
# Section 7 - sieving a window
# --------------------------------------------------------------------------

def window_entry(A: int, r: int, period: int) -> int:
    """First level at or above A congruent to r modulo `period`.

    Proposition 9: L = A + ((r - A) mod period).  One division puts you
    inside the window without walking up to it.
    """
    return A + (r - A) % period


def primes_upto(limit: int) -> list[int]:
    """The primes up to `limit`, by a plain sieve."""
    if limit < 2:
        return []
    sieve = bytearray([1]) * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i :: i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i in range(2, limit + 1) if sieve[i]]


def window_prime_levels(A: int, B: int, no_prime_list: bool = False) -> list[int]:
    """Levels in [A, B] whose candidate is prime.

    Nothing below A is visited and the memory used is proportional to
    B - A, not to B.  Levels 1 and below are skipped, and 2 and 3 never
    appear: they sit off the candidate vertices.

    With no_prime_list, Proposition 10 is used instead - every q = +/-1
    (mod 6) up to sqrt(3B) acts as a generator, prime or not.  Same answer,
    about ln(3B)/6 times the work, and no prime list is needed at all.
    """
    if A < 1 or B < A:
        raise ValueError("need 1 <= A <= B")
    A = max(A, 2)
    bound = isqrt(3 * B) + 1
    if no_prime_list:
        gens: Sequence[int] = [q for q in range(5, bound + 1) if q % 6 in (1, 5)]
    else:
        gens = [p for p in primes_upto(bound) if p >= 5]

    width = B - A + 1
    composite = bytearray(width)
    for q in gens:
        Lq, per = level(q), 2 * q
        for r in zigzag_residues(q):
            L = window_entry(A, r, per)
            while L <= B:
                if L != Lq:          # q is not a proper multiple of itself
                    composite[L - A] = 1
                L += per
    return [A + i for i in range(width) if not composite[i]]


# --------------------------------------------------------------------------
# Section 6 - twin and cousin pairs by level
# --------------------------------------------------------------------------

def twin_parameter(q: int) -> int:
    """t with q = 6t - 1 or 6t + 1.  Equals floor(L_q / 2) (Proposition 11).

    So the pyramid's own index for q, halved, is the parameter that governs
    which twin pairs q destroys.  It is the nearest integer to q / 6.
    """
    if q % 6 == 5:
        return (q + 1) // 6
    if q % 6 == 1:
        return (q - 1) // 6
    raise ValueError("q must be +/-1 mod 6")


def twin_levels(A: int, B: int, no_prime_list: bool = False) -> list[int]:
    """Even levels L in [A, B] holding a twin pair (Proposition 11).

    A twin pair occupies two consecutive levels, L even and L + 1, and is
    (6M - 1, 6M + 1) for M = L / 2.  Level 2M carries a twin exactly when

        M is not congruent to +/- t_q modulo q

    for every prime 5 <= q <= sqrt(6M + 1), the single value M = t_q
    excepted.  Two struck residues per generator, against one for a lone
    prime, which is the Hardy-Littlewood factor (1 - 2/q).

    The upper member of a pair found at L = B sits at level B + 1, just
    past the window.  With no_prime_list, every q = +/-1 (mod 6) generates,
    as in Proposition 10.
    """
    lo, hi = max((max(A, 2) + 1) // 2, 1), B // 2
    if hi < lo:
        return []
    bound = isqrt(6 * hi + 1) + 1
    if no_prime_list:
        gens: Sequence[int] = [q for q in range(5, bound + 1) if q % 6 in (1, 5)]
    else:
        gens = [p for p in primes_upto(bound) if p >= 5]

    dead = bytearray(hi - lo + 1)
    for q in gens:
        t = twin_parameter(q)
        for r in (t % q, (-t) % q):
            M = window_entry(lo, r, q)
            while M <= hi:
                if M != t:           # q itself is not a proper multiple
                    dead[M - lo] = 1
                M += q
    return [2 * M for M in range(lo, hi + 1) if not dead[M - lo]]


def cousin_levels(A: int, B: int) -> list[int]:
    """Odd levels L in [A, B] holding a cousin pair (Proposition 4).

    A cousin pair is (6M + 1, 6M + 5), the right vertex of an odd level and
    the top of the next, straddling the base 6M + 3.
    """
    out = []
    for L in range(A if A % 2 else A + 1, B + 1, 2):
        if _is_prime(candidate(L)) and _is_prime(candidate(L + 1)):
            out.append(L)
    return out


def twin_by_forms(N: int) -> list[int]:
    """Twin positions M <= N with no modular arithmetic (Proposition 12).

    A product of two candidates is a candidate, and there are three such
    products.  Expanding each gives a bilinear form:

        (6i + 1)(6j + 1) = 6(6ij + i + j) + 1
        (6i - 1)(6j - 1) = 6(6ij - i - j) + 1
        (6i - 1)(6j + 1) = 6(6ij + i - j) - 1

    So (6M - 1, 6M + 1) is a twin pair exactly when M is not a value of
    F1 = 6ij + i + j, F2 = 6ij - i - j or F3 = 6ij + i - j for i, j >= 1.
    The twin counterpart of Sundaram's sieve.
    """
    hit = bytearray(N + 1)
    i = 1
    while 6 * i * i - 2 * i <= N:
        j = 1
        while True:
            vals = (6*i*j + i + j, 6*i*j - i - j, 6*i*j + i - j, 6*i*j - i + j)
            if min(v for v in vals if v > 0) > N and j > i:
                break
            for v in vals:
                if 1 <= v <= N:
                    hit[v] = 1
            j += 1
            if 6 * i * j - i - j > N:
                break
        i += 1
    return [M for M in range(1, N + 1) if not hit[M]]


def diagonal(p: int) -> int:
    """D = (p*p - 1)/6, where p's row of the forms meets the diagonal i = j.

    There the cofactor equals p itself and the upper member is p squared.
    Below D the cofactor is smaller than p, above it larger.
    """
    return (p * p - 1) // 6


def diagonal_is_new(p: int) -> bool:
    """Whether p's strike at its diagonal is one no smaller prime has made.

    Proposition 13(ii): it is new exactly when p*p - 2 is prime.  The upper
    member of the pair at D is p*p, which no smaller prime divides, so the
    question falls entirely on the lower member p*p - 2.  True for 153 of
    the first 667 primes, so the diagonal is where a new strike becomes
    possible, not where one is guaranteed.
    """
    return _is_prime(p * p - 2)


# --------------------------------------------------------------------------
# Section 7 - the window between a twin pair's two squares
# --------------------------------------------------------------------------

def twin_square_window(t: int) -> dict[str, int]:
    """The window between the squares of the twin pair at index t.

    P2 = 6t - 1 and P1 = 6t + 1 = P2 + 2 share the index t, so by
    Corollary 8 they share the parameter t as well - the same residue
    against two different moduli, which is why their zigzags differ.
    Proposition 14 places their three products evenly (step 2t):

        P2*P2  at M = 6t^2 - 2t     an upper member, 6M + 1
        P1*P2  at M = 6t^2          a LOWER member,  6M - 1
        P1*P1  at M = 6t^2 + 2t     an upper member, 6M + 1

    so the window is 4t wide in M, and inside it the only position the
    index t strikes is the midpoint.  Everything else there is struck by
    smaller indices alone, which makes the window one clean stage of the
    sieve: a candidate between the squares with no factor below P2, other
    than P1*P2, is prime.
    """
    lo, hi = 6 * t - 1, 6 * t + 1
    return {"P2": lo, "P1": hi,
            "D2": 6*t*t - 2*t, "mid": 6*t*t, "D1": 6*t*t + 2*t,
            "width": 4 * t, "step": 2 * t,
            "P2_squared": lo * lo, "product": lo * hi, "P1_squared": hi * hi}


def twin_coordinates(t: int) -> dict[str, object]:
    """Where the twin pair at index t sits, in each of three coordinates.

    Proposition 15.  The pair P2 = 6t - 1 and P1 = 6t + 1 is one object
    seen three ways:

        level L        2t and 2t + 1     consecutive (Proposition 4)
        odd index l    3t - 1 and 3t     consecutive
        twin axis M    t                 a single position

    so t = floor(L_p / 2) for either member (Corollary 8), and t = C + 1,
    where C is the drift of Section 7.  Their three products spread out
    differently in each:

        M    6t^2 - 2t     6t^2        6t^2 + 2t     steps 2t,     2t
        L    12t^2-4t+1    12t^2       12t^2+4t+1    steps 4t - 1, 4t + 1
        l    18t^2 - 6t    18t^2 - 1   18t^2 + 6t    steps P2,     P1

    The level steps are uneven because the two squares are 1 mod 6, and so
    fall on right vertices of odd levels, while the product is -1 mod 6 and
    falls on the top vertex of an even level: a window symmetric on the twin
    axis is not symmetric in the pyramid.

    On the odd line the two steps are the pair itself - Corollary 10, which
    is Proposition 8 read backwards.  The odd line straightens each zigzag
    to a single step p, so P2^2 -> P1P2 is one step of P2's progression and
    P1P2 -> P1^2 one step of P1's.  That re-proves Proposition 14(iv) in a
    line: consecutive terms of a progression have no term between them, so
    the pair's only interior strike is the shared endpoint P1P2.
    """
    P2, P1 = 6 * t - 1, 6 * t + 1
    return {
        "P2": P2, "P1": P1,
        "levels": (2 * t, 2 * t + 1),
        "odd_indexes": (3 * t - 1, 3 * t),
        "M": t,
        "drift": t - 1,
        "product_M": (6*t*t - 2*t, 6*t*t, 6*t*t + 2*t),
        "product_levels": (12*t*t - 4*t + 1, 12*t*t, 12*t*t + 4*t + 1),
        "product_odd_indexes": (18*t*t - 6*t, 18*t*t - 1, 18*t*t + 6*t),
        "M_steps": (2 * t, 2 * t),
        "level_steps": (4 * t - 1, 4 * t + 1),
        "odd_index_steps": (P2, P1),
        "M_span": 4 * t, "level_span": 8 * t, "odd_index_span": 12 * t,
    }


def square_window(p: int, q: int) -> dict[str, object]:
    """The window from p^2 to q^2 for any two primes p < q.

    Proposition 16.  Write d = q - p.  Twins are the case d = 2, and
    setting d = 2 here recovers every part of Proposition 14, which is
    what makes that proposition a statement about twins rather than a
    coincidence:

        spans         d(p+q)/6 on M, d(p+q)/3 in levels, d(p+q)/2 on the
                      odd line - always in the ratio 1 : 2 : 3, for every
                      pair, twin or not
        odd steps     pd/2 then qd/2; at d = 2 these are p and q
        interiors     d/2 - 1 terms of p's progression strictly inside
                      the lower half, the same count of q's in the upper.
                      These are progression terms, not candidates: every
                      third is a base vertex (Proposition 8)
        offset        pq sits below the midpoint on M by (d^2 - 4)/12 if
                      p and q differ mod 6, else by d^2/12

    d is even for every pair, since every prime above 2 is odd, and the
    half-gap e = d/2 is what the formulas are really in terms of:

        spans         e(p+q)/3, 2e(p+q)/3, e(p+q)
        odd steps     pe and qe
        interiors     e - 1 on each side
        offset        (e^2 - 1)/3 if p and q differ mod 6, else e^2/3
        a twin pair   e = 1

    6 | d exactly when p = q (mod 6), that is when 3 | e, which is the
    case where e^2/3 is whole; otherwise 3 does not divide e and
    (e^2 - 1)/3 is.  Parity also makes every square 1 mod 24, so the
    three spans are divisible by 4, 8 and 12, never merely even.

    Corollary 11: that offset is zero exactly when d = 2, so the even
    spacing of the three products characterises twin pairs.

    Proposition 16(v) is the part that bears on sieving, and it is NOT
    the interior count above.  A cousin pair's one interior progression
    term is p(p + 2), and since p = 1 mod 6 forces p + 2 = 3 mod 6, that
    term is a base vertex and strikes nothing.  The strikes that matter
    come from the far side: a cousin pair strikes inside at q(q - 6) and
    p(p + 6).  window_interior_strikes() counts them, and the interior is
    empty for twin pairs and for no others.

    'offset' is returned as a pair (numerator, 12): it is a whole number
    of positions only when 12 divides it, and the midpoint itself is a
    half-integer whenever the span is odd.
    """
    if q <= p:
        raise ValueError("need p < q")
    if p % 6 not in (1, 5) or q % 6 not in (1, 5):
        raise ValueError("p and q must be +/-1 mod 6")
    d = q - p
    opposite = p % 6 != q % 6
    return {
        "p": p, "q": q, "gap": d, "half_gap": d // 2, "opposite_mod6": opposite,
        "M": (_M(p*p), _M(p*q), _M(q*q)),
        "levels": (level(p*p), level(p*q), level(q*q)),
        "odd_indexes": (odd_index(p*p), odd_index(p*q), odd_index(q*q)),
        "M_span": d * (p + q) // 6,
        "level_span": d * (p + q) // 3,
        "odd_index_span": d * (p + q) // 2,
        "odd_index_steps": (p * d // 2, q * d // 2),
        "interior_terms": (d // 2 - 1, d // 2 - 1),
        "offset": ((d*d - 4) if opposite else d*d, 12),
        "evenly_spaced": d == 2,
    }


def window_interior_strikes(p: int, q: int) -> list[int]:
    """Candidates strictly inside the window from p^2 to q^2, other than
    pq, that p or q divides.

    Proposition 16(v): this is empty exactly when q = p + 2.  It is the
    sieving-relevant count, unlike the progression count of part (iii),
    which includes base vertices.
    """
    lo, hi, mid = _M(p*p), _M(q*q), _M(p*q)
    out = []
    for M in range(lo + 1, hi):
        if M == mid:
            continue
        if any(n % p == 0 or n % q == 0 for n in (6*M - 1, 6*M + 1)):
            out.append(M)
    return out


def gap_limits(first_level: int, last_level: int) -> dict[str, object]:
    """The largest and smallest vertex gap among levels first..last.
    (Corollary 15)

    Returns the observed extremes together with the proved bounds.  Keep
    the two apart: the bounds are Corollary 15, true of every level
    forever; "max_level_gap" is a measurement, and says nothing at all
    about levels past last_level.

    Pairs are ranked by (dL, d), so max_gap and min_gap are the largest
    and smallest prime gaps in range too, not merely a d that happens
    to share the extreme dL.

    Corollary 15 is a bound per prime, dL <= Lp - 1, so two numbers
    come from it and they are not the same:

        bound_at_max   Lp - 1 at the prime where the largest gap starts,
                       the figure the paper's table prints
        bound          last_level - 1, the most it permits for any pair
                       starting in the range

    The proved bound grows linearly in the level and the observed
    maximum like (log p)^2, so the gap between them is vast - at level
    1,000,000 Corollary 15 permits 999,999 where 49 is seen.

    "best_at_max" is the strongest proved bound at that same prime, the
    least of Corollaries 15 and 16 (see vertex_gap_bounds).

    min_level_gap is 1 in every range anyone has searched.  dL = 1 means
    d = 2 or 4, so "1 recurs forever" says infinitely many consecutive
    primes differ by 2 or by 4 - weaker than the twin prime conjecture,
    and open.  What is proved is dL <= 82 infinitely often (Corollary 17).
    """
    if first_level < 2 or last_level < first_level:
        raise ValueError("need 2 <= first_level <= last_level")
    best = worst = None            # (level_gap, gap, level, prime)
    prev = None
    L = first_level
    while L <= 4 * last_level + 64:               # the +64 covers tiny ranges
        n = candidate(L)
        if _is_prime(n):
            if prev is not None:
                item = (L - prev[0], n - prev[1], prev[0], prev[1])
                # rank by (dL, d), not dL alone: one dL carries up to two
                # gaps (3dL - 1 and 3dL + 1), and dL is monotone in d, so
                # this picks the largest and smallest d as well
                if best is None or item[:2] > best[:2]:
                    best = item
                if worst is None or item[:2] < worst[:2]:
                    worst = item
            # a pair counts when it STARTS at or below last_level, so the
            # search has to run past last_level to close the final one
            if L > last_level:
                break
            prev = (L, n)
        L += 1
    if best is None:
        return {"first_level": first_level, "last_level": last_level,
                "max_level_gap": None, "min_level_gap": None,
                "bound_at_max": None, "best_at_max": None,
                "bound": last_level - 1, "bound_is_proved": True}
    return {"first_level": first_level, "last_level": last_level,
            "max_level_gap": best[0], "max_gap": best[1],
            "max_at_level": best[2], "max_at_prime": best[3],
            "min_level_gap": worst[0], "min_gap": worst[1],
            "min_at_level": worst[2], "min_at_prime": worst[3],
            "bound_at_max": best[2] - 1,
            "best_at_max": vertex_gap_bounds(best[3])["best"],
            "bound": last_level - 1, "bound_is_proved": True}


def vertex_gap_bounds(p: int) -> dict[str, int | None]:
    """Every proved bound on the vertex gap after the prime p.
    (Corollaries 15 and 16)

        bertrand   Lp - 1                        any p > 3      Corollary 15
        nagura     floor((Lp + 1) / 5)           p >= 29        Corollary 16(i)
        dusart     largest integer below
                   Lp / (25 ln^2 p) + 1/3        p >= 396,738   Corollary 16(ii)
        best       the least of those that apply

    None marks a bound whose hypothesis p does not meet.  Nagura's needs
    its threshold: at p = 23 the gap to 29 is dL = 2 > (8 + 1)/5.  The
    asymptotic dL = O(Lp^0.525) of Corollary 16(iii) has no explicit
    constant, so it has no entry here.

    These are theorems, not measurements - but only Bertrand's is
    formalized in lean/; Nagura's and Dusart's are cited.
    """
    if p <= 3 or not _is_prime(p):
        raise ValueError("p must be a prime above 3")
    Lp = level(p)
    out: dict[str, int | None] = {"bertrand": Lp - 1, "nagura": None, "dusart": None}
    if p >= 29:
        out["nagura"] = (Lp + 1) // 5
    if p >= 396738:
        x = Lp / (25 * log(p) ** 2) + 1 / 3            # dL < x, strictly
        out["dusart"] = -int(-x // 1) - 1             # ceil(x) - 1
    out["best"] = min(v for v in out.values() if v is not None)
    return out


def factorial_run(n: int) -> dict[str, int]:
    """The consecutive primes around n!+2 .. n!+n.  (Corollary 17(i))

    Those n - 1 numbers are composite (n!+k has the factor k), so the
    primes on either side are at least n apart and the vertex gap
    between them is at least (n - 1)/3 - for every n, so vertex gaps
    are unbounded.  Returns that pair and its gap.
    """
    if n < 2:
        raise ValueError("n must be at least 2")
    f = 1
    for k in range(2, n + 1):
        f *= k
    p = f + 1
    while not _is_prime(p):
        p -= 1
    q = f + n + 1
    while not _is_prime(q):
        q += 1
    return {"n": n, "p": p, "q": q, "d": q - p,
            "level_gap": level(q) - level(p)}


def covering_run(r: int) -> dict[str, int]:
    """The longest run the steep waves can cover alone.  (Proposition 18)

    Take only the zigzags of the primes 5 .. r - the waves of slope at
    least pi/r, by Proposition 5.  Their strikes repeat with period
    2 x 5 x 7 x ... x r levels, so one period decides the longest run
    of consecutive candidate vertices that every one of them hits.
    Returns that run, its period, and the first level it starts at.

        r      5   7   11   13   17   19   23
        run    1   2    4    6    8   10   12

    Inside a prime gap every vertex is composite, so if all of them
    were struck by waves of slope >= pi/r the gap would have
    dL - 1 <= run.  A gap with dL >= run + 2 therefore needs at least
    one shallower wave, from a prime above r.

    The run is attained in every period, so runs of that length made
    of steep strikes alone recur forever - but whether primes sit at
    both ends of one is not something this says.
    """
    if r < 5 or not _is_prime(r):
        raise ValueError("r must be a prime, at least 5")
    ws = [w for w in primes_upto(r) if w >= 5]
    period = 2
    for w in ws:
        period *= w
    n = period + 4 * r + 8                 # room for a run that wraps
    hit = bytearray(n)
    for w in ws:
        for r0 in zigzag_residues(w):
            hit[r0::2 * w] = b"\x01" * len(range(r0, n, 2 * w))
    raw = bytes(hit)
    run = max(len(seg) for seg in raw.split(b"\x00"))
    return {"r": r, "period": period, "run": run,
            "at_level": raw.find(b"\x01" * run)}


def vertex_gap(p: int, q: int) -> dict[str, int]:
    """The gap between two primes measured in vertices.  (Proposition 17)

    candidate(L) = 3L - 1 - (L mod 2) runs 5, 7, 11, 13, 17, ... one
    vertex to a level, defined without any appeal to primality: 25 sits
    in it as comfortably as 23.  Against that fixed sequence a prime
    gap is a count rather than a distance.

        d  = 3*dL - ((Lq mod 2) - (Lp mod 2))
        dL = the nearest integer to d/3

    "between" counts the vertices strictly between p and q, which is
    dL - 1; for consecutive primes every one of them is composite.

    This is an exact change of coordinates, not new information: dL and
    d determine each other, so vertex gaps are distributed exactly as
    prime gaps are, at a third of the scale.  What it buys is the
    sieve's phrasing - Polignac asks whether runs of composite vertices
    of every length recur forever, twins whether runs of length 0 do.
    """
    Lp, Lq = level(p), level(q)
    d, dL = q - p, Lq - Lp
    assert d == 3 * dL - ((Lq % 2) - (Lp % 2))
    return {"d": d, "level_gap": dL, "Lp": Lp, "Lq": Lq,
            "between": dL - 1, "d_mod_3": d % 3}


def column_period(p: int, m: int) -> dict[str, tuple[int, int, int]]:
    """How far p's column advances when the cofactor steps by 6.
    (Corollary 14)

    p, 2p, 3p on the twin axis, in levels and on the odd line - the
    ratio 1 : 2 : 3.  m need not be prime, a candidate, or coprime to
    6: the coordinates are floor divisions by 6, 3 and 2, and 6p is an
    exact multiple of each divisor.  That is why every quantity read in
    all three arrives in this ratio, the spans of square_window() and
    twin_coordinates() included.

    Corollary 13(iv) follows: two of any six cofactors are coprime to
    6, so each period carries two marks whose gaps sum to it - the long
    and short steps of Theorem 2.  On the odd line the cofactor steps
    by 2 instead, so 3p splits into three equal steps of p, one of the
    three landing on a base vertex, which is Proposition 8.
    """
    a, b = p * m, p * (m + 6)
    # the raw floors, not _M()/odd_index(), which guard for candidates:
    # the point of the corollary is that it holds for every cofactor
    tw = lambda n: (n + 1) // 6
    out = {"twin_axis": (tw(a), tw(b), p), "level": (level(a), level(b), 2 * p)}
    if a % 2:
        out["odd_index"] = ((a - 1) // 2, (b - 1) // 2, 3 * p)
    return out


def next_candidate_multiple(p: int) -> int:
    """The first candidate multiple of p above p^2.  (Corollary 13)

    p^2 + 2p when p = 5 (mod 6), p^2 + 4p when p = 1 (mod 6): in the
    second case p + 2 = 3 (mod 6), so p(p + 2) is a base vertex and
    strikes nothing.

    p^2 + p is never a candidate for any p - it is p(p + 1) with p + 1
    even - so the textbook "start at p^2, step by p" holds on the odd
    line and nowhere else.  Among the numbers the step is 2p; on the
    twin axis the period is p and in levels 2p, each as two alternating
    steps (Theorem 2).

    This counts p's own marks, struck or not, unlike first_new_marks(),
    which counts marks no smaller prime has reached.  For p = 23 this
    returns 575 = 23 x 25, which 5 struck long before.
    """
    if p % 6 not in (1, 5):
        raise ValueError("p must be +/-1 mod 6")
    return p * p + (2 * p if p % 6 == 5 else 4 * p)


def gap_residues(d: int) -> tuple[int, int] | None:
    """Which residues mod 6 a pair of primes with gap d must have.

    Corollary 12.  Every gap between primes above 3 is even, and its
    residue mod 6 fixes the pair's own residues:

        d = 2 (mod 6)   p = 5, q = 1   twins among them
        d = 4 (mod 6)   p = 1, q = 5   cousins among them
        d = 0 (mod 6)   p = q          either residue; returns None

    So a twin pair is always (6t - 1, 6t + 1) and a cousin pair always
    (6t + 1, 6t + 5) - the gap decides, not a choice of notation.

    This is a constraint on the FORM of a pair, not a claim that one
    exists.  Whether every even d occurs as a prime gap, and infinitely
    often, is de Polignac's conjecture; nothing here touches it.
    """
    if d <= 0 or d % 2:
        raise ValueError("a gap between primes above 3 is positive and even")
    r = d % 6
    if r == 2:
        return (5, 1)
    if r == 4:
        return (1, 5)
    return None


def _M(n: int) -> int:
    """The twin-axis position of n, which must be +/-1 mod 6."""
    if n % 6 == 1:
        return (n - 1) // 6
    if n % 6 == 5:
        return (n + 1) // 6
    raise ValueError("n must be +/-1 mod 6")


# --------------------------------------------------------------------------
# Corollaries 6 and 7 - where a zigzag's new marks begin
# --------------------------------------------------------------------------

def first_new_marks(p: int, count: int = 5) -> list[int]:
    """Multiples of p not already struck by the zigzag of a smaller prime.

    Corollary 6: the first is p*p and the second is p*q, where q is the
    next prime after p.
    """
    out, m = [], p
    while len(out) < count:
        if _lpf_at_least(m, p):
            out.append(p * m)
        m += 1
    return out


def _lpf_at_least(m: int, p: int) -> bool:
    """Whether m > 1 has no prime factor below p."""
    if m < 2:
        return False
    d = 2
    while d * d <= m:
        if d >= p:
            return True          # no factor below p was found
        if m % d == 0:
            return False
        d += 1
    return m >= p                # m is prime, so its least factor is m


def next_prime_from_zigzag(p: int) -> int:
    """The next prime after p, read out of p's own zigzag (Corollary 7).

    Exact, but inverted as a method: finding the second new mark needs every
    prime below p, and the window it points at is p times wider than needed.
    Use next_prime instead.
    """
    return first_new_marks(p, 2)[1] // p


def next_prime(p: int) -> int:
    """The next prime after p, the cheap way.

    Bertrand's postulate puts it below 2p, so the band [p+1, 2p] settles it
    with only the primes up to sqrt(2p).
    """
    small = primes_upto(isqrt(2 * p) + 1)
    n = p + 1
    while True:
        if all(n % s for s in small) and n > 1:
            return n
        n += 1


# --------------------------------------------------------------------------
# Section 8 - the mod-30 pyramid
# --------------------------------------------------------------------------

SPOKES = (1, 7, 11, 13, 17, 19, 23, 29)


def mod30_progressions(p: int) -> list[tuple[int, int, int]]:
    """The 8 progressions of p on the mod-30 pyramid (Proposition 6).

    Returns (spoke, offset, period) with L = p*k + offset on spoke
    (p*u) mod 30.  The mirror rule gives offset(u) + offset(30-u) = p + 1,
    so four offsets determine all eight.
    """
    if p < 7:
        raise ValueError("p must be at least 7")
    out = []
    for u in SPOKES:
        offset = -(-(p * u) // 30)        # ceil(p*u / 30)
        out.append(((p * u) % 30, offset, p))
    return out


# --------------------------------------------------------------------------
# verification
# --------------------------------------------------------------------------

def verify(loud: bool = True) -> bool:
    """Check the paper's claims at sizes that run in a few seconds."""
    ok = True

    def check(name: str, condition: bool) -> None:
        nonlocal ok
        ok &= condition
        if loud:
            print(f"  {'pass' if condition else 'FAIL'}  {name}")

    if loud:
        print("verifying the step pyramid of primes")

    # Theorem 1 and its converse
    primes = primes_upto(200_000)
    check("Theorem 1: every prime above 3 is on a candidate vertex",
          all(is_candidate(p) for p in primes if p > 3))
    check("the converse fails: 25, 35 and 49 are candidates but composite",
          all(is_candidate(n) for n in (25, 35, 49)))

    # Proposition 7 and the drift
    check("Proposition 7: level <-> odd index, both ways, to 100,000",
          all(odd_index_to_level(level_to_odd_index(L)) == L
              and level_to_odd_index(L) == odd_index(candidate(L))
              for L in range(1, 100_001)))
    check("drift C = floor(L/2) - 1 to 100,000",
          all(level_to_odd_index(L) - L == drift(L) for L in range(1, 100_001)))

    # Theorem 2 and Corollary 5
    good = True
    for p in primes[2:60]:
        lo, sh = zigzag_steps(p)
        good &= lo + sh == 2 * p
        levels = list(zigzag_levels(p, 40 * p))
        good &= all(candidate(L) % p == 0 for L in levels)
        truth = [L for L in range(1, 40 * p + 1) if candidate(L) % p == 0]
        good &= levels == sorted(levels) and set(levels) == set(truth)
    check("Theorem 2 and Corollary 5: zigzag levels are exactly the multiples", good)

    # Proposition 3
    good = True
    for p in primes[2:40]:
        seq = [v for _, _, v in rotation(p, 4)]
        good &= seq[:3] in (["top", "right", "base"], ["right", "top", "base"])
        good &= seq[:3] * 4 == seq
    check("Proposition 3: multiples cycle through the three vertices", good)

    # Proposition 8
    good = True
    for p in primes[2:40]:
        prog = odd_line_progression(p, 60)
        good &= all(2 * l + 1 == p * (2 * j + 1) for j, l in enumerate(prog))
        good &= all(((p * (2 * j + 1)) % 3 == 0) == (j % 3 == 1) for j in range(60))
        kept = sorted({odd_index_to_level(l)
                       for j, l in enumerate(prog) if j % 3 != 1})
        good &= kept == sorted(set(zigzag_levels(p, max(kept))))
    check("Proposition 8: the odd line straightens the zigzag", good)

    # Propositions 9 and 10
    good = True
    for A, B in ((2, 3_000), (50_000, 53_000), (1_000_000, 1_003_000)):
        truth = [L for L in range(max(A, 2), B + 1)
                 if _is_prime(candidate(L))]
        good &= window_prime_levels(A, B) == truth
        good &= window_prime_levels(A, B, no_prime_list=True) == truth
    check("Propositions 9 and 10: window sieve, with and without a prime list",
          good)

    # Corollaries 6 and 7
    good = True
    for i, p in enumerate(primes[2:40], start=2):
        marks = first_new_marks(p, 2)
        good &= marks[0] == p * p
        good &= marks[1] == p * primes[i + 1]
        good &= next_prime_from_zigzag(p) == primes[i + 1] == next_prime(p)
    check("Corollaries 6 and 7: first new marks are p^2 then p*q", good)

    # Proposition 11
    good = True
    for q in [x for x in primes if x >= 5][:2000]:
        t = twin_parameter(q)
        good &= t == level(q) // 2 and q in (6 * t - 1, 6 * t + 1)
    check("Proposition 11: t_p = floor(L_p/2) and p = 6t +/- 1", good)

    good = True
    for A, B in ((2, 4_000), (40_000, 44_000), (400_000, 404_000)):
        truth = [L for L in range(A + A % 2, B + 1, 2)
                 if _is_prime(candidate(L)) and _is_prime(candidate(L + 1))]
        good &= twin_levels(A, B) == truth
        good &= twin_levels(A, B, no_prime_list=True) == truth
    check("Proposition 11 and Corollary 8: twin levels by the +/-t_p rule", good)

    good = True
    gens = [x for x in primes if x >= 5]
    for i, q in enumerate(gens[:120]):
        t, first = twin_parameter(q), (q * q - 1) // 6
        smaller = [(r, twin_parameter(r)) for r in gens[:i]]
        for M in range(1, first):
            if M != t and M % q in (t % q, (-t) % q):
                # q strikes M, but some smaller generator must strike it too
                good &= any(M != tr and M % r in (tr % r, (-tr) % r)
                            for r, tr in smaller)
    check("Proposition 13(i): p adds nothing new below M = (p^2 - 1)/6", good)

    # Propositions 12 and 13
    N = 60_000
    check("Proposition 12: three bilinear forms give exactly the twins",
          twin_by_forms(N) == [L // 2 for L in twin_levels(2, 2 * N)])

    good = True
    for p in [x for x in primes if x >= 5][:300]:
        t, e = twin_parameter(p), (1 if p % 6 == 1 else -1)
        good &= diagonal(p) == t * (p + e) == 6*t*t + 2*t*e
        good &= 6 * diagonal(p) + 1 == p * p
        for j in range(1, 8):      # Corollary 9: the rows are progressions
            # M = pj + t puts p(6j + 1) on one member, M = pj - t puts p(6j - 1)
            good &= 6 * (p*j + t) + e == p * (6*j + 1)
            good &= 6 * (p*j - t) - e == p * (6*j - 1)
    check("Corollary 9: p's rows are the progressions M = pj +/- t", good)

    good = True
    gens = [x for x in primes if x >= 5]
    for i, p in enumerate(gens[:80]):
        t, D = twin_parameter(p), diagonal(p)
        smaller = [(r, twin_parameter(r)) for r in gens[:i]]
        for M in range(1, D):      # (i) nothing new below the diagonal
            if M != t and M % p in (t % p, (-t) % p):
                good &= any(M != tr and M % r in (tr % r, (-tr) % r)
                            for r, tr in smaller)
        isnew = not any(D != tr and D % r in (tr % r, (-tr) % r)
                        for r, tr in smaller)
        good &= isnew == diagonal_is_new(p)      # (ii) iff p*p - 2 is prime
    check("Proposition 13: the diagonal law, both parts", good)

    # Proposition 14
    good = True
    for t in range(1, 400):
        lo, hi = 6*t - 1, 6*t + 1
        if not (_is_prime(lo) and _is_prime(hi)):
            continue
        w = twin_square_window(t)
        good &= w["D2"] == diagonal(lo) and w["D1"] == diagonal(hi)
        good &= w["D1"] - w["D2"] == 4*t == (hi*hi - lo*lo) // 6
        good &= w["product"] == 36*t*t - 1 == 6*w["mid"] - 1
        good &= w["mid"] - w["D2"] == w["D1"] - w["mid"] == 2*t
        for M in range(w["D2"] + 1, w["D1"]):     # only the midpoint, inside
            struck = (6*M - 1) % lo == 0 or (6*M + 1) % lo == 0 \
                  or (6*M - 1) % hi == 0 or (6*M + 1) % hi == 0
            good &= struck == (M == w["mid"])
    check("Proposition 14: the window between a twin pair's squares", good)

    # Proposition 15 and Corollary 10
    good = True
    for t in range(1, 400):
        lo, hi = 6*t - 1, 6*t + 1
        if not (_is_prime(lo) and _is_prime(hi)):
            continue
        c = twin_coordinates(t)
        good &= c["levels"] == (level(lo), level(hi)) == (2*t, 2*t + 1)
        good &= c["odd_indexes"] == (odd_index(lo), odd_index(hi)) == (3*t - 1, 3*t)
        good &= twin_parameter(lo) == twin_parameter(hi) == t == drift(level(lo)) + 1
        prods = (lo*lo, lo*hi, hi*hi)
        good &= c["product_levels"] == tuple(level(n) for n in prods)
        good &= c["product_odd_indexes"] == tuple(odd_index(n) for n in prods)
        k0, k1, k2 = c["product_levels"]
        good &= (k1 - k0, k2 - k1) == (4*t - 1, 4*t + 1)      # uneven in L
        l0, l1, l2 = c["product_odd_indexes"]
        good &= (l1 - l0, l2 - l1) == (lo, hi)                # Corollary 10
        good &= l2 - l0 == lo + hi == 12*t
    check("Proposition 15 and Corollary 10: t in level and odd index", good)

    # Proposition 16 and Corollary 11
    good = True
    small = [n for n in range(5, 4000) if _is_prime(n) and n % 6 in (1, 5)]
    seen_zero = set()
    for i, p in enumerate(small):
        for q in small[i+1:]:
            if q - p > 30:
                break
            d, w = q - p, square_window(p, q)
            good &= w["M_span"] == _M(q*q) - _M(p*p) == d*(p+q)//6
            good &= w["level_span"] == 2*w["M_span"] == level(q*q) - level(p*p)
            good &= w["odd_index_span"] == 3*w["M_span"] == odd_index(q*q) - odd_index(p*p)
            a, b, c = w["odd_indexes"]
            good &= (b - a, c - b) == w["odd_index_steps"] == (p*d//2, q*d//2)
            good &= ((b - a)//p - 1, (c - b)//q - 1) == w["interior_terms"]
            num, den = w["offset"]                       # 12*(midpoint - M(pq))
            good &= 6*(_M(p*p) + _M(q*q)) - den*_M(p*q) == num
            if num == 0:
                seen_zero.add(d)
    good &= seen_zero == {2}                             # Corollary 11
    check("Proposition 16 and Corollary 11: any two prime squares", good)

    # Proposition 16(v) - the interior is empty for twins and no one else
    good = True
    small2 = [n for n in range(5, 900) if _is_prime(n) and n % 6 in (1, 5)]
    for i, p in enumerate(small2):
        for q in small2[i+1:]:
            if q - p > 20:
                break
            empty = not window_interior_strikes(p, q)
            good &= empty == (q - p == 2)
            if q - p == 4:                       # both ends strike, as claimed
                hit = window_interior_strikes(p, q)
                good &= _M(q*(q - 6)) in hit and _M(p*(p + 6)) in hit
    check("Proposition 16(v): a clean interior means a twin pair", good)

    # the half-gap form, and what parity forces
    good = True
    for i, p in enumerate(small):
        for q in small[i+1:]:
            if q - p > 40:
                break
            w = square_window(p, q)
            e = w["half_gap"]
            good &= w["gap"] == 2 * e                    # always even
            good &= (w["gap"] % 6 == 0) == (not w["opposite_mod6"])
            good &= (w["M_span"], w["level_span"], w["odd_index_span"]) == \
                    (e*(p+q)//3, 2*e*(p+q)//3, e*(p+q))
            good &= w["odd_index_steps"] == (p*e, q*e)
            good &= w["interior_terms"] == (e - 1, e - 1)
            num, den = w["offset"]                       # 12*offset = 4*(e^2-1) or 4e^2
            good &= num == (4*(e*e - 1) if w["opposite_mod6"] else 4*e*e)
            good &= (w["M_span"] % 4, w["level_span"] % 8, w["odd_index_span"] % 12) == (0, 0, 0)
    check("the half-gap e = d/2, and spans divisible by 4, 8 and 12", good)

    # Corollary 12 - the gap's residue fixes the pair's residues
    good = True
    big = [n for n in range(5, 30000) if _is_prime(n) and n % 6 in (1, 5)]
    both = set()
    for i, p in enumerate(big):
        for q in big[i+1:]:
            d = q - p
            if d > 24:
                break
            good &= d % 2 == 0
            want = gap_residues(d)
            if want is None:                       # 6 | d: residues match
                good &= p % 6 == q % 6
                both.add(p % 6)
            else:
                good &= (p % 6, q % 6) == want
    good &= both == {1, 5}                         # both arise when 6 | d
    check("Corollary 12: the gap mod 6 fixes the pair's residues", good)

    # Corollary 13 - where p's next mark falls
    good = True
    for p in (n for n in range(5, 6000) if _is_prime(n) and n % 6 in (1, 5)):
        good &= (p * p + p) % 6 not in (1, 5)          # p^2 + p: never a candidate
        nxt = next_candidate_multiple(p)
        good &= nxt % 6 in (1, 5)
        good &= all(x % 6 not in (1, 5) for x in range(p * p + 2 * p, nxt, 2 * p))
        for j in range(1, 15):                          # odd line: common difference p
            good &= odd_index(p * (p + 2 * j)) == odd_index(p * p) + p * j
        marks = [p * m for m in range(p, p + 60) if (p * m) % 6 in (1, 5)]
        for a, c in zip(marks, marks[2:]):              # M period p, level period 2p
            good &= _M(c) - _M(a) == p and level(c) - level(a) == 2 * p
    check("Corollary 13: p's next mark, and the step in each coordinate", good)

    # Corollary 14 - the period, for every cofactor, candidate or not
    good = True
    for p in (n for n in range(5, 4000) if _is_prime(n) and n % 6 in (1, 5)):
        for m in range(1, 201):
            for lo, hi, step in column_period(p, m).values():
                good &= hi - lo == step
    check("Corollary 14: the column period is p, 2p, 3p", good)

    # Proposition 17 - the vertex gap
    good = all(candidate(L) % 6 in (1, 5) and level(candidate(L)) == L
               for L in range(2, 60000))
    primes = [n for n in range(5, 60000) if _is_prime(n)]
    for p, q in zip(primes, primes[1:]):
        v = vertex_gap(p, q)                       # asserts (ii) internally
        d, dL, Lp, Lq = v["d"], v["level_gap"], v["Lp"], v["Lq"]
        good &= candidate(Lp) == p and candidate(Lq) == q
        good &= 3 * dL - 1 <= d <= 3 * dL + 1 and abs(3 * dL - d) <= 1
        good &= dL == (d + 1) // 3 if d % 3 == 2 else dL == d // 3
        good &= {0: Lp % 2 == Lq % 2, 1: Lp % 2 == 1 and Lq % 2 == 0,
                 2: Lp % 2 == 0 and Lq % 2 == 1}[d % 3]
        mid = [candidate(L) for L in range(Lp + 1, Lq)]
        good &= len(mid) == v["between"] and not any(_is_prime(c) for c in mid)
    check("Proposition 17: the vertex gap is the nearest integer to d/3", good)

    # Corollary 15 - Bertrand bounds the vertex gap, very loosely
    good = True
    primes = [n for n in range(5, 300000) if _is_prime(n)]
    worst = 0
    for p, q in zip(primes, primes[1:]):
        Lp, dL = level(p), level(q) - level(p)
        good &= dL <= Lp - 1                       # Corollary 15
        worst = max(worst, dL)
    good &= worst == 29                            # the observed max, far under the bound
    g = gap_limits(2, 100)
    good &= g["max_level_gap"] == 5 and g["min_level_gap"] == 1
    # a pair counts when it STARTS in range, so the widest gap of a narrow
    # range is usually the one straddling its top: 3001 to 3011 here
    g = gap_limits(999, 1001)
    good &= (g["max_level_gap"], g["max_gap"], g["max_at_prime"]) == (3, 10, 3001)
    good &= gap_limits(3, 9)["max_at_prime"] == 23        # 23 to 29, dL = 2
    good &= gap_limits(31, 32)["max_level_gap"] is None   # 91 and 95, no prime
    # ties in dL are broken by d: one dL carries two gaps
    good &= gap_limits(2, 377)["max_gap"] == 22           # 1129 to 1151, not 887 to 907
    good &= gap_limits(250, 780)["min_gap"] == 2          # a twin pair, not a cousin
    # the paper's table, rows 1 to 4: dL, d, at p, and Lp - 1 there
    for a, b, row in ((2, 100, (5, 14, 113, 37)),
                      (100, 1000, (11, 34, 1327, 442)),
                      (1000, 10000, (17, 52, 19609, 6536)),
                      (10000, 100000, (29, 86, 155921, 51973))):
        g = gap_limits(a, b)
        good &= (g["max_level_gap"], g["max_gap"], g["max_at_prime"],
                 g["bound_at_max"]) == row
    check("Corollary 15: the vertex gap is at most Lp - 1", good)

    # Corollary 16 - Nagura and Dusart, far tighter than Bertrand
    good = True
    big = [n for n in primes_upto(3_000_000) if n >= 5]
    for p, q in zip(big, big[1:]):
        b, dL = vertex_gap_bounds(p), level(q) - level(p)
        good &= dL <= b["best"]
        if p >= 396738:
            good &= q - p <= p / (25 * log(p) ** 2)        # Dusart itself
    good &= vertex_gap_bounds(23)["nagura"] is None       # 23 to 29 breaks (Lp+1)/5
    good &= level(29) - level(23) == 2 > (level(23) + 1) / 5
    # the paper's table: the best proved bound at each record prime
    good &= [vertex_gap_bounds(p)["best"] for p in (113, 1327, 19609, 155921, 2010733)] \
        == [7, 88, 1307, 10395, 127]
    check("Corollary 16: dL <= (Lp + 1)/5, and below Lp/(25 ln^2 p) + 1/3", good)

    # Corollary 17 - vertex gaps are unbounded; dL <= 82 is what recurs
    good = True
    for n in range(2, 16):
        r = factorial_run(n)
        good &= r["d"] >= n and 3 * r["level_gap"] >= n - 1
    # d <= 246 forces dL <= 82, and d <= 6 forces dL <= 2: dL is at most
    # (d + 1)/3 for any two candidates, prime or not, so check them all
    for p in range(5, 2000):
        if p % 6 not in (1, 5):
            continue
        for d in range(2, 247, 2):
            if (p + d) % 6 in (1, 5):
                dL = level(p + d) - level(p)
                good &= dL <= 82 and (d > 6 or dL <= 2)
    check("Corollary 17: unbounded above, and d <= 246 gives dL <= 82", good)

    # Proposition 18 - steep waves alone cover only short runs
    runs = {r: covering_run(r) for r in (5, 7, 11, 13, 17, 19)}
    good = [runs[r]["run"] for r in runs] == [1, 2, 4, 6, 8, 10]
    for r in (5, 7, 11, 13):                      # against a plain scan
        ws = [w for w in (5, 7, 11, 13) if w <= r]
        best = cur = 0
        for L in range(1, 2 * runs[r]["period"] + 2):
            cur = cur + 1 if any(candidate(L) % w == 0 for w in ws) else 0
            best = max(best, cur)
        good &= best == runs[r]["run"]
    for r in (13, 19):                            # the run found really is struck
        a, k = runs[r]["at_level"], runs[r]["run"]
        good &= all(any(candidate(L) % w == 0 for w in primes_upto(r) if w >= 5)
                    for L in range(a, a + k))
    # every gap below 300,000: if all its vertices fall to waves 5..r, dL <= run + 1
    def lpf(n: int) -> int:
        w = 5
        while w * w <= n:
            if n % w == 0:
                return w
            w += 2
        return n
    for p, q in zip(primes, primes[1:]):
        inner = [lpf(candidate(L)) for L in range(level(p) + 1, level(q))]
        if inner and max(inner) <= 19:
            r = min(r for r in runs if r >= max(inner))
            good &= len(inner) <= runs[r]["run"]
    # the bound is met by real gaps: 113 to 127 falls to 5, 7, 11 alone,
    # 9439 to 9461 to 5, 7, 11, 13 alone
    for p, q, r in ((113, 127, 11), (9439, 9461, 13)):
        inner = [lpf(candidate(L)) for L in range(level(p) + 1, level(q))]
        good &= max(inner) == r and len(inner) == runs[r]["run"]
    check("Proposition 18: waves 5..r alone cover at most 1, 2, 4, 6, 8, 10", good)

    # Remark after Proposition 5 - the triangle of each prime
    good = True
    for p in [n for n in primes_upto(20000) if n >= 5]:
        t = triangle_angles(p)
        good &= abs(sum(t["steps"]) - pi) < 1e-12 and abs(sum(t["triangle"]) - pi) < 1e-12
        good &= abs(t["phi"] - min(t["steps"])) < 1e-12
        good &= abs(t["tilt"] - (pi / (6 * p) if p % 6 == 1 else -pi / (6 * p))) < 1e-12
    good &= [round(x * 180 / pi, 1) for x in triangle_angles(5)["triangle"]] == [54.0, 60.0, 66.0]
    good &= [round(x * 180 / pi, 1) for x in triangle_angles(7)["triangle"]] == [64.3, 60.0, 55.7]
    gens = [n for n in primes_upto(400) if n >= 5]
    for L in range(2, 20001):
        n = candidate(L)
        struck = any(abs(cos(pi * (2 * L - 1) / (2 * q)) - cos(triangle_angles(q)["phi"])) < 1e-9
                     for q in gens if q * q <= n)
        good &= struck != _is_prime(n)
    check("the triangle of p: angles pi/3 -+ pi/(6p), and the angle test", good)

    # Remark after Proposition 5 - triangles interact
    cands = [n for n in range(5, 6000) if n % 6 in (1, 5)]
    good = True
    for n in cands:
        t = triangle_tilt(n)
        good &= (Fraction(1, 3) + t) + Fraction(1, 3) + (Fraction(1, 3) - t) == 1
        good &= sorted(x * 6 * n for x in (Fraction(1, 3) + t, Fraction(1, 3),
                                         Fraction(1, 3) - t)) == [2 * n - 1, 2 * n, 2 * n + 1]
    good &= all(triangle_tilt(m * k) == 6 * triangle_tilt(m) * triangle_tilt(k)
                for m in cands[:150] for k in cands[:150])
    good &= triangle_tilt(35) == Fraction(-1, 210)
    for n in cands:
        ch = chains_through(n)
        good &= ch == [m for m in cands if m <= n and n % m == 0]
        good &= (len(ch) == 1) == _is_prime(n)
    good &= chains_through(35) == [5, 7, 35] and chains_through(121) == [11, 121]
    check("triangles interact: tilts multiply, and chains cross at composites", good)

    # Remark after Proposition 5 - counting the crossings
    good = True
    for n in [c for c in range(5, 4000) if c % 6 in (1, 5)]:
        t = tilt_factors(n)
        ch = chains_through(n)
        good &= t["product"] == triangle_tilt(n) and t["chains"] == len(ch)
        good &= t["splits"] == sum(1 for m in ch if m * m < n) + (isqrt(n) ** 2 == n)
        good &= (t["k"] == 1) == _is_prime(n) and (t["splits"] == 0) == _is_prime(n)
        if all(e == 1 for e in t["factors"].values()):
            k = t["k"]
            good &= t["chains"] == sum(comb(k, j) for j in range(1, k + 1)) == 2 ** k - 1
            good &= t["splits"] == 2 ** (k - 1) - 1
    good &= tilt_factors(5005)["product"] == Fraction(1, 30030)
    good &= [(tilt_factors(n)["chains"], tilt_factors(n)["splits"])
             for n in (35, 385, 5005)] == [(3, 1), (7, 3), (15, 7)]
    for n in [c for c in range(5, 2000) if c % 6 in (1, 5)][:300]:
        p = _is_prime(n)
        good &= (factorial(n - 1) % n == n - 1) == p
        good &= all(comb(n, j) % n == 0 for j in range(1, n)) == p
    check("counting the crossings: 6^(k-1) prod tau(p), 2^k - 1 chains, Wilson", good)

    # Historical note after Proposition 5 - the Rhind table and the CRT
    R = RHIND_2_OVER_N
    good = all(sum(Fraction(1, d) for d in ds) == Fraction(2, n) for n, ds in R.items())
    good &= all(R[n][-1] == 6 * (n // 3) and Fraction(1, R[n][-1]) == abs(triangle_tilt(n // 3))
                for n in R if n % 3 == 0)
    good &= mean_split(5, 7) == (6, 30, 42) and (30, 42) == (
        1 / abs(triangle_tilt(5)), 1 / abs(triangle_tilt(7)))
    for n, (p, q) in {25: (5, 5), 35: (5, 7), 49: (7, 7), 55: (5, 11), 65: (5, 13),
                      77: (7, 11), 85: (5, 17), 91: (7, 13), 95: (5, 19)}.items():
        by_mean = tuple(sorted(mean_split(p, q)[1:]))
        by_q = tuple(d * q for d in R[p]) if p in R else None
        by_p = tuple(d * p for d in R[q]) if q in R else None
        good &= R[n] in (by_mean, by_q, by_p)
        good &= (R[n] == by_mean) == (n in (35, 91))
    ps = [x for x in primes_upto(60) if x >= 5]
    for i, p in enumerate(ps):
        for q in ps[i + 1:]:
            meet = [L for L in range(1, 2 * p * q + 1)
                    if L % (2 * p) in zigzag_residues(p) and L % (2 * q) in zigzag_residues(q)]
            good &= meet == [L for L in range(1, 2 * p * q + 1)
                             if L % (2 * p * q) in zigzag_residues(p * q)] and len(meet) == 2
            b = pow(p, -1, q)
            good &= Fraction((1 - b * p) // q, p) + Fraction(b, q) == Fraction(1, p * q)
    check("the Rhind table holds the tilts, and chains cross by the CRT", good)

    # Section 9 - the spiral by the same method
    good = True
    seen, x, y, k, step, d = {(0, 0): 1}, 0, 0, 1, 1, 0
    while step <= 61:
        for _ in range(2):
            ex, ey = ((1, 0), (0, 1), (-1, 0), (0, -1))[d % 4]
            for _ in range(step):
                x, y, k = x + ex, y + ey, k + 1
                seen[(x, y)] = k
            d += 1
        step += 1
    good &= all(ulam_number(*xy) == v for xy, v in seen.items())
    rays = {(1, 1): (-2, 1), (-1, 1): (0, 1), (-1, -1): (2, 1), (1, -1): (4, 1)}
    for (dx, dy), (b, c) in rays.items():
        good &= diagonal_polynomial(0, 0, dx, dy) == (b, c, 0)
    for x0 in range(-6, 7):
        for y0 in range(-6, 7):
            for dx, dy in rays:
                b, c, n0 = diagonal_polynomial(x0, y0, dx, dy)
                good &= all(ulam_number(x0 + n * dx, y0 + n * dy) == 4 * n * n + b * n + c
                            for n in range(n0, n0 + 300)) and n0 <= 2 * (abs(x0) + abs(y0)) + 2
    for b, c in [(-2, 1), (0, 1), (2, 1), (2, 41), (0, 3), (2, 3), (0, 15), (2, 5)]:
        D = b * b - 16 * c
        for p in primes_upto(400)[1:]:
            r = strike_classes(b, c, p)
            leg = 0 if D % p == 0 else (1 if pow(D % p, (p - 1) // 2, p) == 1 else -1)
            good &= len(r) == 1 + leg
            if len(r) == 2:
                good &= (r[0] + r[1] + b * pow(4, -1, p)) % p == 0
    good &= all(not strike_classes(2, 41, p) for p in primes_upto(40)[1:])
    good &= all(_is_prime(4 * n * n + 2 * n + 41) for n in range(20)) and 4 * 400 + 40 + 41 == 41 ** 2
    good &= not any(_is_prime((2 * n + 1) ** 2) for n in range(1, 2000))
    # the table's rays: first cell, direction, f = 4m^2 + bm + c, first m, primes
    # among the 4,000 cells from the first one on
    table = [((20, -20), (-1, -1), 2, 41, 20, 1698), ((-1, 1), (-1, 1), 0, 1, 1, 700),
             ((-7, -7), (-1, 1), 0, 15, 7, 646), ((1, 1), (1, 1), -2, 1, 1, 582),
             ((-1, -1), (-1, 1), 0, 3, 1, 580), ((-1, -1), (-1, -1), 2, 1, 1, 566),
             ((2, -2), (-1, -1), 2, 5, 2, 472), ((1, -1), (-1, -1), 2, 3, 1, 255)]
    for (x0, y0), (dx, dy), b, c, m0, want in table:
        f = [ulam_number(x0 + k * dx, y0 + k * dy) for k in range(4000)]
        good &= f == [4 * m * m + b * m + c for m in range(m0, m0 + 4000)]
        got = sum(1 for v in f if _is_prime(v))
        pred = spiral_constant(b, c) * sum(1 / log(v) for v in f)
        good &= got == want and abs(got - pred) <= 0.03 * pred
    good &= ulam_number(20, -20) == 41 ** 2
    # the same eight polynomials counted on their own, n = 1 to 4,000
    for (b, c), want in {(2, 41): 1707, (0, 1): 700, (0, 15): 649, (-2, 1): 582,
                         (0, 3): 580, (2, 1): 566, (2, 5): 473, (2, 3): 255}.items():
        f = [4 * n * n + b * n + c for n in range(1, 4001)]
        got = sum(1 for v in f if _is_prime(v))
        pred = spiral_constant(b, c) * sum(1 / log(v) for v in f)
        good &= got == want and abs(got - pred) <= 0.03 * pred
    check("Section 9: the spiral's diagonals, strike classes and their counts", good)

    # Section 9 - the diagonals as complex numbers
    good = True
    fields = {(2, 41): 163, (0, 1): 1, (0, 15): 15, (-2, 1): 3,
              (0, 3): 3, (2, 1): 3, (2, 5): 19, (2, 3): 11}
    for (b, c), d in fields.items():
        F = diagonal_field(b, c)
        good &= F["d"] == d and (d in CLASS_NUMBER_ONE) == (d != 15)
        good &= all(4 * (4 * n * n + b * n + c) == (4 * n + F["beta"]) ** 2 + F["k"]
                    for n in range(200))
        good &= all((len(strike_classes(b, c, p)) == 2) == (pow(-F["k"] % p, (p - 1) // 2, p) == 1)
                    for p in primes_upto(2000)[1:] if F["k"] % p)
        good &= strike_sieve(4, b, c, 20000) == [n for n in range(20001)
                                                if _is_prime(4 * n * n + b * n + c)]
    good &= all(-163 % p and pow(-163 % p, (p - 1) // 2, p) != 1 for p in primes_upto(40)[1:])
    good &= 4 * 41 - 1 == 163
    gp = strike_sieve(1, 0, 1, 1_000_000)
    good &= len(gp) == 54110 and gp[:8] == [1, 2, 4, 6, 10, 14, 16, 20]
    good &= [n for n in gp if n <= 100_000] == [n for n in range(100_001) if _is_prime(n * n + 1)]
    good &= [n for n in gp if n % 2] == [1]
    C1 = 1.0
    for p in primes_upto(20000)[1:]:
        C1 *= (1 - (2 if p % 4 == 1 else 0) / p) / (1 - 1 / p)
    pred = C1 * sum(1 / log(n * n + 1) for n in range(1, 1_000_001))
    good &= round(C1, 4) == 1.3716 and round(pred) == 53924
    for p in primes_upto(5000)[1:]:
        r = [n for n in range(p) if (n * n + 1) % p == 0]
        if p % 4 == 3:
            good &= r == []
        else:
            x = next(x for x in range(1, isqrt(p) + 1) if isqrt(p - x * x) ** 2 == p - x * x)
            y = isqrt(p - x * x)
            good &= sorted(r) == sorted({x * pow(y, -1, p) % p, -x * pow(y, -1, p) % p})
    def gprime(x, y):
        if x == 0 or y == 0:
            m = abs(x or y)
            return _is_prime(m) and m % 4 == 3
        return _is_prime(x * x + y * y)
    tally = {"opposite": 0, "odd-odd": [], "even-even": 0}
    for x in range(-60, 61):
        for y in range(-60, 61):
            if gprime(x, y):
                if gaussian_candidate(x, y):
                    tally["opposite"] += 1
                elif x % 2:
                    tally["odd-odd"].append((x, y))
                else:
                    tally["even-even"] += 1
    good &= tally == {"opposite": 2500, "odd-odd": [(-1, -1), (-1, 1), (1, -1), (1, 1)],
                      "even-even": 0}
    good &= gaussian_candidate(3, 4) and not gprime(3, 4)
    check("Section 9: diagonals as x^2 + k, the Gaussian sieve and parity", good)

    # Corollary 19: the diagonal flip
    good = True
    gp = {(x, y) for x in range(-60, 61) for y in range(-60, 61) if gprime(x, y)}
    good &= all(set(gaussian_orbit(x, y)) <= gp for x, y in gp)
    sizes = {}
    for x, y in gp:
        n = len(gaussian_orbit(x, y))
        sizes[n] = sizes.get(n, 0) + 1
    good &= sizes == {8: 2464, 4: 40}
    small = sorted((x, y) for x, y in gp if len(gaussian_orbit(x, y)) == 4)
    good &= sorted(abs(x or y) for x, y in small if x == 0 or y == 0) == sorted(
        [q for q in primes_upto(60) if q % 4 == 3] * 4)
    good &= {(abs(x), abs(y)) for x, y in small if x and y} == {(1, 1)}
    eo = sum(1 for x, y in gp if x % 2 == 0 and y % 2)
    oe = sum(1 for x, y in gp if x % 2 and y % 2 == 0)
    good &= eo == oe == 1250
    good &= all(gaussian_candidate(x, y) == gaussian_candidate(y, x) for x, y in gp)
    for p in primes_upto(5000)[1:]:
        if p % 4 == 1:
            x = next(x for x in range(1, isqrt(p) + 1) if isqrt(p - x * x) ** 2 == p - x * x)
            y = isqrt(p - x * x)
            for a, b in ((x, y), (y, x)):        # a + bi and its flip
                n = a * pow(b, -1, p) % p          # where a + bi divides n + i
                good &= (n * a + b) % p == 0 and (a - n * b) % p == 0
            good &= y * pow(x, -1, p) % p == -x * pow(y, -1, p) % p
    good &= (2 * pow(3, -1, 13) % 13, 3 * pow(2, -1, 13) % 13) == (5, 8)
    # (iv): one parity class in rectangles, and its quarter turn
    O = {(x, y) for x, y in gp if x % 2 and y % 2 == 0}
    E = {(x, y) for x, y in gp if x % 2 == 0 and y % 2}
    good &= {(-y, x) for x, y in O} == E and len(O) == len(E) == 1250
    good &= gp == O | E | {(1, 1), (1, -1), (-1, 1), (-1, -1)}
    built = set()
    for p in primes_upto(2 * 60 * 60):
        first, second = gaussian_rectangles(p)
        if p > 2:
            good &= all(x % 2 and y % 2 == 0 for x, y in first)
            good &= all(x % 2 == 0 and y % 2 for x, y in second)
            good &= {(-y, x) for x, y in first} == set(second)
        built |= {(x, y) for x, y in first + second if abs(x) <= 60 and abs(y) <= 60}
    good &= built == gp
    for p in primes_upto(20000):
        if p % 4 == 1:
            reps = [a for a in range(1, isqrt(p) + 1, 2) if p - a * a > 0
                    and isqrt(p - a * a) ** 2 == p - a * a and isqrt(p - a * a) % 2 == 0]
            good &= len(reps) == 1
    good &= gaussian_rectangles(13) == ([(-3, -2), (-3, 2), (3, -2), (3, 2)],
                                        [(-2, -3), (-2, 3), (2, -3), (2, 3)])
    check("Corollary 19: the diagonal flip of the Gaussian primes", good)

    # Half squares to the mirror lines, and fitting a line
    good = True
    for x, y in gp:
        m = mirror_squares(x, y)
        good &= all(v + 0.5 == int(v + 0.5) for v in m.values())
        if abs(x) == abs(y) == 1:
            good &= m["real"] == m["imaginary"] == 0.5
            continue
        if x == 0 or y == 0:
            good &= min(m["real"], m["imaginary"]) == -0.5
        else:
            good &= (m["real"] + 0.5) % 2 != (m["imaginary"] + 0.5) % 2
        good &= (m["y=x"] + 0.5) % 2 == 1 and (m["y=-x"] + 0.5) % 2 == 1
    good &= [mirror_squares(*z)["real"] for z in ((22, 17), (13, 20))] == [16.5, 19.5]
    disk = [(x, y) for x, y in gp if hypot(x, y) <= 60]
    good &= len(disk) == 2016
    good &= sum(x for x, _ in disk) == sum(y for _, y in disk) == 0
    good &= sum(x * y for x, y in disk) == 0
    good &= sum(x * x for x, _ in disk) == sum(y * y for _, y in disk) == 1676674
    angles = [k * pi / 180 for k in (0, 10, 22.5, 45, 70)]
    good &= all(abs(line_fit(disk, t) - 1676674) < 1e-3 for t in angles)
    for a, b in ((22, 17), (13, 20), (3, 2)):
        good &= all(abs(line_fit(gaussian_orbit(a, b), t) - 4 * (a * a + b * b)) < 1e-6 for t in angles)
    # any other power has no settled winner: it flips with the radius and the
    # spread shrinks, as Hecke's equidistribution of the angles predicts
    big = [(x, y) for x in range(-100, 101) for y in range(-100, 101)
           if hypot(x, y) <= 100 and gprime(x, y)]
    good &= len(big) == 4928
    f60 = [line_fit(disk, t, 4) for t in (0, pi / 4)]
    f100 = [line_fit(big, t, 4) for t in (0, pi / 4)]
    good &= f60[1] < f60[0] and f100[0] < f100[1]
    good &= abs(f100[0] - f100[1]) / min(f100) < abs(f60[0] - f60[1]) / min(f60)
    # the table of fits, as printed
    table = {(1, 60): [48454, 48593, 48700], (1, 100): [199542, 199569, 199495],
             (2, 60): [1676674] * 3, (2, 100): [11517586] * 3,
             (4, 60): ["2.994e+09", "2.954e+09", "2.915e+09"],
             (4, 100): ["5.642e+10", "5.652e+10", "5.662e+10"]}
    for (k, r), want in table.items():
        got = [line_fit(disk if r == 60 else big, a * pi / 180, k) for a in (0, 22.5, 45)]
        good &= [f"{v:.3e}" for v in got] == want if k == 4 else [round(v) for v in got] == want
    l1 = [line_fit(disk, j * pi / 360, 1) for j in range(91)]
    good &= min(range(91), key=l1.__getitem__) == 9          # 4.5 degrees: not a mirror line
    eps = 1e-4
    for t in (0, pi / 4):                                   # balance points of every fit
        for k in (1, 2, 3, 4):
            good &= abs(line_fit(disk, t + eps, k) - line_fit(disk, t - eps, k)) < 1e-6 * line_fit(disk, t, k)
    check("Section 9: half squares to the mirror lines, and fitting a line", good)

    # Remark after Corollary 19: the partial mirror lines
    good = all(mirror_match(*l) == 100.0 for l in (("x", 0), ("y", 0), ("y=x", 0), ("y=-x", 0)))
    strong = [mirror_match("x", c) for c in (5, 10, 15, 30)] + [mirror_match("y=x", c) for c in (10, 30)]
    weak = [mirror_match("x", c) for c in (1, 2, 3, 4, 6)]
    good &= min(strong) > 55 and max(weak) < 40
    good &= all(mirror_match("x", c) < 1 for c in (0.5, 1.5, 2.5))
    far = {c: mirror_match("x", c, 150) for c in (3, 5, 7, 13, 21, 65, 85)}
    good &= far[65] > far[85] > far[5] > 40 > 29 > max(far[3], far[7], far[13], far[21])
    for q in (5, 13, 17):                       # q | c keeps q | x^2 + y^2, for every point
        for c in (q, 2 * q, 3 * q):
            good &= all(((x * x + y * y) % q == 0) == (((2 * c - x) ** 2 + y * y) % q == 0)
                        for x in range(-40, 41) for y in range(-40, 41))
    share = {q: sum((x * x + y * y) % q == 0 for x in range(q) for y in range(q)) for q in (3, 5, 7, 13, 17)}
    good &= share == {3: 1, 5: 9, 7: 1, 13: 25, 17: 33}            # 2q - 1 of q^2 when q splits, 1 when not
    check("Corollary 19 remark: only four exact mirror lines, and the partial ones at 5k", good)

    # Section 10 - the circles in e^x form
    good = True
    for p in primes_upto(5000):
        r, t = gaussian_exponent(p)
        if p % 4 == 1:
            (a, b) = max(gaussian_rectangles(p)[0])
            good &= 0 < t < pi / 2 and abs(t - pi / 4) > 1e-9
            z = complex(exp(r) * cos(t), exp(r) * sin(t))
            good &= abs(z - complex(a, b)) < 1e-8
            copies = {(round(exp(r) * cos(s * t + k * pi / 2)), round(exp(r) * sin(s * t + k * pi / 2)))
                      for s in (1, -1) for k in range(4)}
            good &= copies == set(gaussian_orbit(a, b))
    good &= [round(gaussian_exponent(p)[1] * 180 / pi, 2) for p in (2, 5, 13, 29, 41, 389)] == \
        [45.0, 63.43, 33.69, 21.8, 38.66, 30.47]
    for n in range(1, 3001):
        d = angle_decomposition(n)
        good &= prod(q ** e for q, e, _ in d) == n * n + 1
        s_ = sum(sg * e * gaussian_exponent(q)[1] for q, e, sg in d) - atan(1 / n)
        good &= abs(s_ - round(s_ / (pi / 2)) * pi / 2) < 1e-9
        good &= abs(sum(e * log(q) for q, e, _ in d) - log(n * n + 1)) < 1e-9
    good &= angle_decomposition(239) == [(2, 1, 1), (13, 4, -1)]
    good &= angle_decomposition(7) == [(2, 1, 1), (5, 2, -1)]
    formulas = {"Euler": [(1, 2), (1, 3)], "Hutton": [(2, 3), (1, 7)],
                "Machin": [(4, 5), (-1, 239)], "Gauss": [(12, 18), (8, 57), (-5, 239)]}
    for terms in formulas.values():
        good &= arctan_formula(terms)
        good &= abs(sum(c * atan(1 / n) for c, n in terms) - pi / 4) < 1e-12
    good &= not arctan_formula([(4, 5), (-1, 238)]) and not arctan_formula([(1, 2), (1, 4)])
    angles = [gaussian_exponent(p)[1] for p in primes_upto(100000) if p % 4 == 1]
    bins = [0] * 4
    for t in angles:
        bins[min(3, int(t / (pi / 8)))] += 1
    good &= len(angles) == 4783 and bins == [1191, 1197, 1201, 1194]
    # Remark: the three places of the Gaussian primes, found by trial division alone
    R = 30
    pts = [(x, y) for x in range(-R, R + 1) for y in range(-R, R + 1)]
    def divides(w, z):
        (u, v), (x, y) = w, z
        d = u * u + v * v
        return (x * u + y * v) % d == 0 and (y * u - x * v) % d == 0
    small = [w for w in pts if 1 < w[0] ** 2 + w[1] ** 2]
    def g_prime(z):
        N = z[0] ** 2 + z[1] ** 2
        return N > 1 and not any(w[0] ** 2 + w[1] ** 2 < N and divides(w, z) for w in small)
    for z in pts:
        if not g_prime(z):
            continue
        x, y = abs(z[0]), abs(z[1])
        if x == 0 or y == 0:                                  # on an axis: a prime 3 mod 4, radius p
            q = x + y
            good &= _is_prime(q) and q % 4 == 3
        elif x == y:                                          # on a diagonal: only +-1 +- i
            good &= x == 1
        else:                                                 # elsewhere: norm a prime 1 mod 4
            good &= _is_prime(x * x + y * y) and (x * x + y * y) % 4 == 1
    good &= all((a * a + b * b) % 4 != 3 for a in range(8) for b in range(8))
    good &= not g_prime((13, 0)) and not g_prime((5, 0)) and g_prime((7, 0)) and g_prime((0, 19))
    good &= g_prime((3, 2)) and g_prime((1, 1)) and not g_prime((3, 3))
    check("Section 10: the circles in e^x form, angle sums and Machin", good)

    # Section 11 - from the factorial to the circle
    good = True
    for x in range(3, 60, 2):
        dfac = prod(range(x, 0, -2))
        good &= factorial(x) // (2 ** ((x - 1) // 2) * factorial((x - 1) // 2)) == dfac
        good &= abs(odd_factorial_quotient(x) / dfac - 1) < 1e-12
        good &= abs(factorial_formula(x) - sqrt(x) / 2) < 1e-9
    good &= factorial(7) // (2 ** 3 * factorial(3)) == 105 and factorial(5) // (2 ** 2 * factorial(2)) == 15
    seven = (sqrt(105) + 7 * sqrt(15)) / (2 * sqrt(105)) - sqrt(7) / 2
    good &= abs(seven - 0.5) < 1e-12
    good &= all(abs(factorial_formula(x) - sqrt(x) / 2) < 1e-9 for x in (1.5, 2.5, 4.0, 10.3, 13.7))
    for p in primes_upto(3000):
        if p % 4 != 1:
            continue
        n = wilson_root(p)
        good &= factorial((p - 1) // 2) % p == n and (n * n + 1) % p == 0
        (a, b) = max(gaussian_rectangles(p)[0])
        good &= n in (a * pow(b, -1, p) % p, -a * pow(b, -1, p) % p)
        g = gaussian_gcd((p, 0), (n, 1))[-1]
        good &= tuple(g) in gaussian_orbit(a, b)
        good &= pow(2, (p - 1) // 2, p) == (1 if p % 8 == 1 else p - 1)
        den = pow(2, (p - 1) // 2, p) * n % p                # (p-1)!!, the formula's denominator at x = p
        good &= den == prod(range(p - 1, 0, -2)) % p and den in (n, p - n)
    good &= [wilson_root(p) for p in (5, 13, 17, 29, 37, 41, 389)] == [2, 5, 13, 12, 31, 9, 274]
    good &= gaussian_gcd((13, 0), (5, 1)) == [(13, 0), (5, 1), (-2, -3)]
    good &= all((wilson_root(p) ** 2 + 1) % p == 2 for p in (3, 7, 11, 19, 23))   # p = 3 mod 4: +1, not -1
    check("Section 11: the factorial formula, Wilson's root and the circle", good)

    # Section 12 - a prime check from the mirror
    good = True
    LIM = 1_000_000
    sieve = bytearray(LIM)
    for q in primes_upto(LIM):
        sieve[q] = 1
    good &= all(mirror_test(q) for q in range(3, 100_000, 2) if sieve[q])          # no prime is lost
    spsp = [m for m in range(5, LIM, 2) if m % 6 in (1, 5) and not sieve[m] and strong_test(m)]
    mirror_psp = [m for m in range(9, 100_000, 2) if not sieve[m] and mirror_test(m)]
    good &= len(spsp) == 46 and spsp[:4] == [2047, 3277, 4033, 4681]
    good &= mirror_psp == [209, 5473, 13529, 20705, 22577, 29681, 50369, 63545, 82697]
    good &= not any(mirror_test(m) for m in spsp)                                 # they never overlap
    good &= not any(strong_test(m) for m in mirror_psp)
    good &= all(prime_check(m)[0] == bool(sieve[m]) for m in range(LIM - 20_000, LIM))
    good &= all(prime_check(m)[0] == bool(sieve[m]) for m in range(0, 20_000))
    good &= all(prime_check(m)[0] == _is_prime(m) for m in spsp + mirror_psp + [561, 1105, 1729, 41041, 46657])
    good &= [mirror_plane(q) for q in (7, 13, 17, 41, 73, 97)] == [-1, 2, 3, 3, 5, 5]
    good &= all(circle_test(m) == bool(sieve[m]) for m in range(5, 50_000, 4))
    good &= all(wilson_test(m) == bool(sieve[m]) for m in range(2, 2_000))
    check("Section 12: the mirror prime check against the sieve", good)

    # Section 13 - the circle and its rectangles
    good = True
    LIM = 50_000
    sieve = bytearray(LIM)
    for q in primes_upto(LIM):
        sieve[q] = 1
    one_rect = []
    for m in range(5, LIM, 4):                       # the circle decides n = 1 mod 4 by itself
        r = circle_rectangles(m)
        prim = [(a, b) for a, b in r if a > b > 0 and gcd(a, b) == 1]
        alone = len(prim) == 1 and len(r) == 1
        good &= alone == bool(sieve[m])
        if alone:
            one_rect.append(m)
    good &= len(one_rect) == sum(sieve[m] for m in range(5, LIM, 4))
    good &= circle_rectangles(5) == [(2, 1)] and circle_rectangles(65) == [(8, 1), (7, 4)]
    good &= circle_rectangles(25) == [(5, 0), (4, 3)] and circle_rectangles(45) == [(6, 3)]
    good &= circle_rectangles(21) == [] and circle_rectangles(1105) == [(33, 4), (32, 9), (31, 12), (24, 23)]
    good &= all(circle_rectangles(m) == [] for m in range(3, 2000, 4))        # n = 3 mod 4: the circle is empty
    good &= principal_form(1)["abc"] == (1, 0, 1) and principal_form(7)["abc"] == (1, 1, 2)
    good &= [principal_form(d)["disc"] for d in CLASS_NUMBER_ONE] == [-4, -8, -3, -7, -11, -19, -43, -67, -163]
    good &= form_points(5, 1) == sorted((sa * a, sb * b) for a, b in [(2, 1), (1, 2)] for sa in (1, -1) for sb in (1, -1))
    good &= len(form_points(11, 2)) == 4 and (3, 1) in form_points(11, 2)     # 11 = 3^2 + 2
    good &= len(form_points(31, 3)) == 12 and len(form_points(23, 7)) == 4
    undecided = 0
    for m in range(165, LIM, 2):
        verdict, _ = rectangle_test(m)
        if verdict is None:
            undecided += 1
        else:
            good &= verdict == bool(sieve[m])
    good &= undecided == 77 and rectangle_test(3167) == (None, 0) and sieve[3167]
    good &= [rectangle_test(m)[1] for m in (1_000_009, 1_000_003, 11, 23, 31, 47)] == [1, 2, 2, 7, 3, 11]
    good &= euler_factor(1_000_009) in (293, 3413) and 293 * 3413 == 1_000_009
    good &= euler_factor(65) == 5 and euler_factor(5) == 0 and euler_factor(1105) in (5, 13, 17, 65, 85, 221)
    check("Section 13: the circle, its rectangles and the factors they give", good)

    # Section 14 - the eight classes mod 24
    good = True
    units24 = [r for r in range(24) if gcd(r, 24) == 1]
    good &= tuple(units24) == CLASSES_MOD_24 and len(units24) == 8
    good &= all(r * r % 24 == 1 for r in units24)          # (Z/24)* is (Z/2)^3: three free bits
    seen = {}
    for q in primes_upto(200_000):
        if q < 5:
            continue
        bits = split_bits(q)
        good &= class_from_bits(bits) == q % 24
        seen.setdefault(bits, set()).add(q % 24)
    good &= len(seen) == 8 and all(len(v) == 1 for v in seen.values())
    good &= {class_from_bits(b) for b in seen} == set(CLASSES_MOD_24)
    good &= split_bits(13) == (True, False, True) and split_bits(23) == (False, False, False)
    good &= sorted(r for r in units24 if r % 6 == 1) == [1, 7, 13, 19]
    good &= sorted(r for r in units24 if r % 6 == 5) == [5, 11, 17, 23]
    good &= [principal_form(d)["disc"] for d in (1, 2, 3)] == [-4, -8, -3]
    check("Section 14: the eight classes mod 24, read off three planes", good)

    # Section 15 - the plane of the eighth roots of unity
    good = True
    for n in range(1, 13):                                  # a lattice turns only by 1/2, 1/3, 1/4 or 1/6
        twocos = 2 * cos(2 * pi / n)
        good &= (abs(twocos - round(twocos)) < 1e-9) == (n in (1, 2, 3, 4, 6))
    zq = complex(sqrt(0.5), sqrt(0.5))
    for a in range(-4, 5):                                  # A^2 - 2B^2 is the product of the four embeddings
        for b in range(-4, 5):
            for c in range(-4, 5):
                for d in range(-4, 5):
                    prod4 = 1
                    for k in (1, 3, 5, 7):
                        w = zq ** k
                        prod4 *= a + b * w + c * w * w + d * w ** 3
                    good &= abs(prod4.real - zeta8_norm(a, b, c, d)) < 1e-4
    good &= zeta8_norm(1, 0, 0, 0) == 1 and zeta8_norm(0, 1, 0, 0) == 1
    good &= zeta8_norm(1, 1, 0, 0) == 2 and zeta8_norm(-4, -4, -2, 1) == 17
    prime_norms = sorted({zeta8_norm(a, b, c, d) for a in range(-4, 5) for b in range(-4, 5)
                          for c in range(-4, 5) for d in range(-4, 5)} & set(primes_upto(400)))
    good &= prime_norms[0] == 2 and all(q % 8 == 1 for q in prime_norms[1:])
    good &= prime_norms[:5] == [2, 17, 41, 73, 89]
    roots8 = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
               (-1, 0, 0, 0), (0, -1, 0, 0), (0, 0, -1, 0), (0, 0, 0, -1)]
    good &= len({zeta8_point(*t) for t in roots8}) == 8          # eight roots of unity: the eighth turn
    good &= all(zeta8_norm(*t) == 1 and abs(abs(zeta8_point(*t)) - 1) < 1e-9 for t in roots8)
    good &= zeta8_norm(0, 1, 0, -1) == 4 and abs(zeta8_point(0, 1, 0, -1) - sqrt(2)) < 1e-9
    good &= zeta8_norm(1, 1, 0, -1) == 1                         # 1 + sqrt 2 is a unit of infinite order,
    good &= abs(zeta8_point(1, 1, 0, -1)) > 2                    # so the units are not just the eight roots
    good &= zeta8_factors(2) == 1
    good &= all(zeta8_factors(q) == (4 if q % 8 == 1 else 2) for q in primes_upto(500) if q > 2)
    dense = sorted({(a + b * sqrt(0.5)) % 1 for a in range(-3, 4) for b in range(-400, 401)})
    good &= max(b - a for a, b in zip(dense, dense[1:])) < 0.003      # Z[zeta8] is dense in the plane
    oct8 = octagonal_set(6.5)
    good &= len(oct8) == 153
    seen8 = set(oct8)
    good &= all((-d, a, b, c) in seen8 for a, b, c, d in oct8)        # an eighth of a turn, exactly
    good &= all((a, -d, -c, -b) in seen8 for a, b, c, d in oct8)      # and the mirror in the real axis
    lim8 = (1 + sqrt(2)) / 2
    edge = min(lim8 - max(abs(w.real), abs(w.imag), abs(w.real + w.imag) / sqrt(2),
                          abs(w.real - w.imag) / sqrt(2))
               for w in (zeta8_star(*t) for t in oct8))
    good &= edge > 1e-6                                               # no point sits on the window's rim
    pts8 = [zeta8_point(*t) for t in oct8]
    good &= abs(min(abs(u - v) for i, u in enumerate(pts8) for v in pts8[i + 1:])
                - 2 * sin(pi / 8)) < 1e-9                             # separated, so not dense
    check("Section 15: the eighth roots of unity, and why no plane has eight units", good)

    # Section 16 - the twelve sectors of the hexagonal plane
    good = all(eisenstein_norm(*u) == 1 for u in EISENSTEIN_UNITS)
    good &= len(set(EISENSTEIN_UNITS)) == 6
    sizes: dict[int, int] = {}
    for a in range(-18, 19):                       # the twelve maps never disagree
        for b in range(-18, 19):
            if (a, b) == (0, 0):
                continue
            orb = eisenstein_orbit(a, b)
            sizes[len(orb)] = sizes.get(len(orb), 0) + 1
            good &= len({eisenstein_prime(*q) for q in orb}) == 1
            good &= all(eisenstein_norm(*q) == eisenstein_norm(a, b) for q in orb)
    good &= sizes == {12: 1188, 6: 180}            # twelve off the mirror lines, six on them
    good &= len(eisenstein_orbit(3, 1)) == 12 and len(eisenstein_orbit(2, 0)) == 6
    mid = sorted(eisenstein_orbit(2, 1))           # the six pieces of the ramified 3
    for r2, each, unit in ((400, 37, 24), (2000, 148, 42), (10000, 611, 78),
                           (40000, 2089, 144)):
        lim = int(sqrt(4 * r2 / 3)) + 2            # a reaches sqrt(4N/3), not sqrt(N)
        per = [0] * 12
        on_unit, on_mid = 0, 0
        for a in range(-lim, lim + 1):
            for b in range(-lim, lim + 1):
                if (a, b) == (0, 0) or eisenstein_norm(a, b) > r2:
                    continue
                if not eisenstein_prime(a, b):
                    continue
                s = eisenstein_sector(a, b)
                if s is not None:
                    per[s] += 1
                    continue
                z = eisenstein_point(a, b)         # on a mirror line: which family?
                t = round((atan2(z.imag, z.real) % (2 * pi)) / (pi / 6)) % 12
                if t % 2 == 0:
                    on_unit += 1                   # 0, 60, 120 degrees, through the units
                else:
                    on_mid += 1                    # 30, 90, 150 degrees, through the midpoints
        good &= per == [each] * 12
        good &= on_unit == unit and on_mid == 6    # the mid-lines never hold more than the six
        inert = sum(1 for q in primes_upto(isqrt(r2)) if q % 3 == 2)
        good &= on_unit == 6 * inert               # a unit times an inert prime, six ways
    good &= len(mid) == 6 and all(eisenstein_norm(*q) == 3 for q in mid)
    good &= eisenstein_prime(2, 1) and eisenstein_norm(2, 1) == 3      # 3 ramifies
    for q in [p for p in primes if 5 <= p <= 500]:
        splits = any(eisenstein_norm(a, b) == q
                     for a in range(-30, 31) for b in range(-30, 31))
        good &= splits == (q % 3 == 1)             # Section 13's d = 3, read as primes
        good &= eisenstein_prime(q, 0) == (q % 3 == 2)
    good &= [eisenstein_sector(3, 1), eisenstein_sector(1, 3)] == [0, 3]
    good &= eisenstein_sector(1, 0) is None and eisenstein_sector(2, 1) is None
    check("Section 16: the hexagonal plane folds into twelve equal sectors", good)

    # Section 17 - counting the form x^2 + xy + y^2
    good = [form_disc(b) for b in (-1, 0, 1, 2, 3)] == [-3, -4, -3, 0, 5]
    good &= abs(ellipse_law(1000, 1) - 2000 * pi / sqrt(3)) < 1e-9
    good &= abs(ellipse_law(1000, 0) - 1000 * pi) < 1e-9
    for b in (0, 1, -1):                           # the law, against an exact count
        for lim, tol in ((1000, 0.006), (20000, 0.002), (200000, 0.0005)):
            good &= abs(ellipse_points(lim, b) / ellipse_law(lim, b) - 1) < tol
    good &= ellipse_points(100, 1) == 366 and ellipse_points(100, 0) == 316
    good &= ellipse_points(400, 1) == ellipse_points(400, -1)   # b and -b, one plane
    reps: dict[int, int] = {}
    reach = isqrt(4 * 4000 // 3) + 2
    for x in range(-reach, reach + 1):             # r(n) against a brute-force count
        for y in range(-reach, reach + 1):
            n = x * x + x * y + y * y
            if 1 <= n <= 4000:
                reps[n] = reps.get(n, 0) + 1
    good &= all(eisenstein_reps(n) == reps.get(n, 0) for n in range(1, 4001))
    good &= all(loeschian(n) == (reps.get(n, 0) > 0) for n in range(1, 4001))
    good &= [eisenstein_reps(n) for n in (1, 3, 7, 13, 49, 91)] == [6, 6, 12, 12, 18, 24]
    mean = sum(eisenstein_reps(n) for n in range(1, 60001)) / 60000
    good &= abs(mean - 2 * pi / sqrt(3)) < 0.002   # the mean of r(n) is the density
    good &= abs(6 * (2 * pi / (6 * sqrt(3))) - 2 * pi / sqrt(3)) < 1e-12   # w * L(1, chi)
    for q in [p for p in primes if p <= 500]:      # primes: 3, or 1 mod 3
        good &= loeschian(q) == (q == 3 or q % 3 == 1)
        good &= eisenstein_reps(q) == (6 if q == 3 else 12 if q % 3 == 1 else 0)
        good &= loeschian(q * q)                   # every square is a norm
    for x in range(-30, 31):                       # the form is the Section 16 norm
        for y in range(-30, 31):
            f = x * x + x * y + y * y
            good &= eisenstein_norm(x, -y) == f
            good &= abs((x + y / 2) ** 2 + 0.75 * y * y - f) < 1e-9
            good &= abs(abs(complex(x, 0) - y * complex(-0.5, sqrt(3) / 2)) ** 2 - f) < 1e-7
    w = complex(-0.5, sqrt(3) / 2)                 # the roots are the cube roots of 1
    good &= abs(w ** 3 - 1) < 1e-12 and abs(w * w + w + 1) < 1e-12
    check("Section 17: counting x^2 + xy + y^2, and the law 2 pi N / sqrt 3", good)

    # Section 18 - one sector, and the sign of the twelve maps
    good = fundamental_place(5, 1) == "inside"
    good &= fundamental_place(2, 0) == "unit line"
    good &= fundamental_place(2, 1) == "mid line"
    good &= fundamental_place(1, 3) is None and fundamental_place(0, 0) is None
    good &= fundamental_place(-5, 1) is None and fundamental_place(5, -1) is None
    for lim, want in ((400, (37, 4, 1, 474)), (2000, (148, 7, 1, 1824)),
                      (10000, (611, 13, 1, 7416)), (40000, (2089, 24, 1, 25218))):
        cen = sector_census(lim)
        good &= cen == want
        inside, unit, mid, total = cen
        good &= 12 * inside + 6 * (unit + mid) == total   # the sector is the plane
        good &= mid == 1                                  # always just 2 + w, norm 3
        # the unit ray holds one inert prime for each q = 2 (mod 3) below sqrt N
        good &= unit == sum(1 for q in primes_upto(isqrt(lim)) if q % 3 == 2)
    reach = isqrt(4 * 20000 // 3) + 2                     # the sign, prime by prime
    seats = {"inside": 0, "unit line": 0, "mid line": 0}
    for a in range(-reach, reach + 1):
        for b in range(-reach, reach + 1):
            n = eisenstein_norm(a, b)
            if (a, b) == (0, 0) or n > 20000 or not eisenstein_prime(a, b):
                continue
            one, both = eisenstein_sign_split(a, b)
            twelve = len(eisenstein_orbit(a, b)) == 12
            good &= (one, both) == ((12, 0) if twelve else (0, 6))
            good &= one + 2 * both == 12                  # twelve maps, always
            root = isqrt(n)                               # inert: the norm is q^2
            good &= (both == 6) == (root * root == n or n == 3)
            seen = [fundamental_place(x, y) for x, y in eisenstein_orbit(a, b)]
            hits = [q for q in seen if q]     # exactly one image in the sector
            good &= len(hits) == 1 and (hits[0] == "inside") == twelve
            place = fundamental_place(a, b)
            if place:
                seats[place] += 1
    good &= seats == {"inside": 1124, "unit line": 18, "mid line": 1}
    check("Section 18: one sector, and the sign that tells split from inert", good)

    # Section 19 - the sign character and the race mod 3
    good = prime_race(100) == (11, 13)
    good &= prime_race(100000) == (4784, 4807)
    good &= [race_bias(n) for n in (400, 2000, 10000, 40000)] == [4, 7, 13, 24]
    good &= race_bias(10 ** 7) == 229
    for n in (400, 2000, 10000, 40000):             # the bias is Section 18's unit ray
        good &= race_bias(n) == sector_census(n)[1]
    good &= abs(race_normal(100) - 0.9210) < 1e-3
    good &= abs(race_normal(100000) - 0.8374) < 1e-3
    lim = 200000                                    # sweep the race, looking for a sign change
    poss = set(primes_upto(lim))
    d = 0
    low = (10 ** 9, 0)
    neg = 0
    acc = wsum = 0.0
    for n in range(2, lim + 1):
        if n in poss and n != 3:
            d += 1 if n % 3 == 2 else -1
        if n < 5:
            continue
        if d < low[0]:
            low = (d, n)
        if d <= 0:
            neg += 1
        acc += (log(n) / sqrt(n)) * d / n
        wsum += 1 / n
    good &= neg == 0 and low == (1, 7)              # never level, let alone behind
    good &= abs(acc / wsum - 1.1911) < 1e-3         # the mean of the scaled race, near 1
    good &= d == 7 and race_bias(lim) == 44         # at the top it is well below its mean
    for n in (10000, 200000, 10 ** 7):              # the bias is of the size sqrt x / log x
        good &= 1.0 < race_bias(n) / (sqrt(n) / log(n)) < 1.4
    for q in primes_upto(20000):                    # the top vertices ARE the inert primes
        if q > 3:
            good &= (q % 6 == 5) == (q % 3 == 2)
    tops = sum(1 for q in primes_upto(200000) if q % 6 == 5)
    good &= tops == 8994 and prime_race(200000)[1] == tops + 1   # the odd one out is 2
    check("Section 19: the sign character is the race mod 3, and its bias", good)

    # Proposition 6
    good = True
    for p in [q for q in primes if 7 <= q <= 300]:
        progs = mod30_progressions(p)
        by_u = {u: off for u, (_, off, _) in zip(SPOKES, progs)}
        good &= all(by_u[u] + by_u[30 - u] == p + 1 for u in SPOKES if 30 - u in by_u)
        for u, (spoke, offset, period) in zip(SPOKES, progs):
            for k in range(4):
                L = period * k + offset
                lo, hi = 30 * (L - 1) + 1, 30 * L
                good &= any(n % 30 == spoke and n % p == 0 for n in range(lo, hi + 1))
    check("Proposition 6 and the mod-30 mirror rule", good)

    if loud:
        print("all checks passed" if ok else "SOME CHECKS FAILED")
    return bool(ok)


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


# --------------------------------------------------------------------------
# command line
# --------------------------------------------------------------------------

def _cmd_levels(a: int, b: int) -> None:
    print(f"{'L':>8} {'base':>12} {'right':>12} {'top':>12} "
          f"{'candidate':>12} {'prime':>6} {'odd idx':>8} {'C':>6}")
    for L in range(a, b + 1):
        c = candidate(L)
        print(f"{L:8d} {3*L:12d} {3*L-2:12d} {3*L-1:12d} {c:12d} "
              f"{'yes' if _is_prime(c) else '':>6} "
              f"{level_to_odd_index(L):8d} {drift(L):6d}")


def _cmd_zigzag(p: int, limit: int) -> None:
    lo, sh = zigzag_steps(p)
    r1, r2 = zigzag_residues(p)
    print(f"zigzag of {p}:  L_p = {level(p)}, steps {lo} and {sh} (sum {lo+sh} = 2p)")
    print(f"  closed form: L = {2*p}m + {r1}  and  L = {2*p}m + {r2}")
    print(f"  odd line   : l = {p}j + {(p-1)//2}   (one progression, step p)")
    levels = list(zigzag_levels(p, limit))
    print(f"  levels     : {', '.join(map(str, levels))}")
    print(f"  holding    : {', '.join(str(candidate(L)) for L in levels)}")
    marks = first_new_marks(p, 3)
    print(f"  first new marks: {marks[0]} = p^2, then {marks[1]} = p x {marks[1]//p}")


def _cmd_window(a: int, count: int, no_list: bool) -> None:
    import time
    b = a + count - 1
    t0 = time.perf_counter()
    levels = window_prime_levels(a, b, no_prime_list=no_list)
    dt = time.perf_counter() - t0
    bound = isqrt(3 * b) + 1
    gens = (len([q for q in range(5, bound + 1) if q % 6 in (1, 5)])
            if no_list else len([p for p in primes_upto(bound) if p >= 5]))
    print(f"levels {a:,} to {b:,}, candidates around {3*a:,}")
    print(f"  {len(levels):,} prime levels in {dt*1000:.0f} ms")
    print(f"  {gens:,} generators up to sqrt(3B) = {bound:,}"
          f"{' (no prime list)' if no_list else ''}")
    print(f"  memory {count:,} bytes, not {3*b:,}")
    head = levels[:10]
    print("  first: " + ", ".join(f"L{L:,} -> {candidate(L):,}" for L in head))


def _cmd_twins(a: int, count: int) -> None:
    import time
    b = a + count - 1
    t0 = time.perf_counter()
    levels = twin_levels(a, b)
    dt = time.perf_counter() - t0
    bound = isqrt(6 * (b // 2) + 1) + 1
    print(f"levels {a:,} to {b:,}, candidates around {3*a:,}")
    print(f"  {len(levels):,} twin pairs in {dt*1000:.0f} ms, "
          f"{len([p for p in primes_upto(bound) if p >= 5]):,} generators")
    print("  each pair sits on levels L and L+1, as (6M-1, 6M+1) with M = L/2")
    for L in levels[:8]:
        print(f"    L{L:,} and L{L+1:,}: {candidate(L):,} and {candidate(L+1):,}"
              f"   M = {L//2:,}")


def _cmd_nextprime(p: int) -> None:
    if not _is_prime(p):
        print(f"{p} is not prime")
        return
    print(f"next prime after {p}:")
    print(f"  from the zigzag (Corollary 7): {next_prime_from_zigzag(p)}"
          f"   needs every prime below {p}, window at {p*p:,}")
    print(f"  from the band [p+1, 2p]      : {next_prime(p)}"
          f"   needs {len(primes_upto(isqrt(2*p)+1))} primes, window of width {p:,}")


def _cmd_gaps(first: int, last: int) -> None:
    """The largest and smallest gap between two levels.  (Corollary 15)"""
    g = gap_limits(first, last)
    print(f"levels {first:,} to {last:,}"
          f"   vertices {candidate(first):,} to {candidate(last):,}\n")
    if g["max_level_gap"] is None:
        print("  no consecutive prime pair starts in that range")
        return
    print(f"  largest gap   d = {g['max_gap']}"
          f"   between {g['max_at_prime']:,} and {g['max_at_prime'] + g['max_gap']:,}")
    print(f"                in vertices, dL = {g['max_level_gap']}"
          f"   from level {g['max_at_level']:,}"
          f"   ({g['max_level_gap'] - 1} composite vertices between)\n")
    print(f"  smallest gap  d = {g['min_gap']}"
          f"   between {g['min_at_prime']:,} and {g['min_at_prime'] + g['min_gap']:,}")
    print(f"                in vertices, dL = {g['min_level_gap']}"
          f"   from level {g['min_at_level']:,}\n")
    at, bound = g["bound_at_max"], g["bound"]
    print(f"  Corollary 15 proves dL <= Lp - 1 for each prime: {at:,} at"
          f" {g['max_at_prime']:,},")
    print(f"  {at / g['max_level_gap']:,.0f} times the gap that occurs there,"
          f" and at most {bound:,} for any pair in this range.")
    print(f"  Corollary 16 (Nagura, Dusart) proves dL <= {g['best_at_max']:,} there,"
          f" {g['best_at_max'] / g['max_level_gap']:,.1f} times the gap.")
    print("  The largest above is a measurement: it bounds nothing beyond"
          f" level {last:,}.")


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print(__doc__)
        return 0
    cmd, args = argv[1], argv[2:]
    try:
        if cmd == "verify":
            return 0 if verify() else 1
        if cmd == "levels":
            _cmd_levels(int(eval(args[0])), int(eval(args[1])))
        elif cmd == "zigzag":
            _cmd_zigzag(int(eval(args[0])), int(eval(args[1])))
        elif cmd == "window":
            _cmd_window(int(eval(args[0])), int(eval(args[1])),
                        "--no-prime-list" in args)
        elif cmd == "twins":
            _cmd_twins(int(eval(args[0])), int(eval(args[1])))
        elif cmd == "nextprime":
            _cmd_nextprime(int(eval(args[0])))
        elif cmd == "gaps":
            _cmd_gaps(int(eval(args[0])), int(eval(args[1])))
        else:
            print(__doc__)
            return 2
    except (IndexError, ValueError) as exc:
        print(f"error: {exc}\n")
        print(__doc__)
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
