# The step pyramid of primes

A geometric view of the 6k ± 1 structure of the primes, with an interactive explorer.

The positive integers are arranged on a step pyramid of nested triangles, three numbers to a level, so that level `L` holds `3L − 2`, `3L − 1` and `3L`. The multiples of 3 fill one corner. Every prime above 3 lands on one of the other two corners, alternating between them from level to level.

## What is here

| Path | What it is |
| --- | --- |
| [`The step pyramid of primes (revised draft).pdf`](The%20step%20pyramid%20of%20primes%20%28revised%20draft%29.pdf) | The paper, 98 pages |
| [`The step pyramid of primes (revised draft).docx`](The%20step%20pyramid%20of%20primes%20%28revised%20draft%29.docx) | The same paper as a Word file |
| [`explorer/index.html`](explorer/index.html) | The interactive explorer, one self-contained file |
| [`explorer/spiral.html`](explorer/spiral.html) | The Ulam spiral explorer for Section 9, also self-contained |
| [`explorer/fold.html`](explorer/fold.html) | One sector of the hexagonal plane, folded across its edge twelve times (Sections 16 and 18) |
| [`pyramid.py`](pyramid.py) | Reference implementation of every result, with a self-test |

The explorers need no build step and no network. Open `explorer/index.html`, `explorer/spiral.html` or `explorer/fold.html` in any browser.

## The code

`pyramid.py` implements every numbered result in the paper and checks them. No dependencies, Python 3.9 or later.

```
python pyramid.py verify              check the paper's claims
python pyramid.py levels 1 20         the pyramid, levels 1 to 20
python pyramid.py zigzag 5 60         the zigzag of 5 up to level 60
python pyramid.py window 10**9 20000  sieve a window of 20,000 levels
python pyramid.py twins 1 200         twin pairs among levels 1 to 200
python pyramid.py nextprime 9973      the next prime, two ways
python pyramid.py gaps 10**4 10**5    the largest gap between two levels
```

As a library:

```python
from pyramid import window_prime_levels, zigzag_levels, candidate

window_prime_levels(10**9, 10**9 + 19999)          # 2,778 prime levels
window_prime_levels(10**9, 10**9 + 19999, True)    # same, with no prime list
list(zigzag_levels(5, 60))                         # 2, 9, 12, 19, 22, 29, ...
twin_levels(10**12, 10**12 + 39999)                # 192 twin pairs, 126 ms
twin_by_forms(200_000)                             # same twins, no modular arithmetic
diagonal(11), diagonal_is_new(11)                  # 20, False: 119 = 7 x 17
twin_square_window(1)                              # 25, 35, 49 evenly spaced
twin_coordinates(1)                                # the same pair in level, odd index and M
square_window(7, 11)                               # any two primes: evenly spaced only at gap 2
window_interior_strikes(7, 11)                     # [9, 15]: 55 and 91, so not clean
gap_residues(4)                                    # (1, 5): a cousin pair can be nothing else
next_candidate_multiple(23)                        # 575 = 23 x 25, not 23 x 29
column_period(7, 9)                                # p, 2p, 3p - and 9 is not a candidate
candidate(9)                                       # 25
vertex_gap(23, 29)                                 # d 6, level gap 2, one composite vertex between
gap_limits(10_000, 100_000)                        # max dL 29 at p = 155,921; proved 51,973 there, 99,999 in range
vertex_gap_bounds(2_010_733)                       # Bertrand 670,244, Nagura 134,049, Dusart 127
factorial_run(10)                                  # 10!+2 .. 10!+10 composite, so dL = 7 there
covering_run(19)                                   # waves of 5..19 alone cover runs of at most 10
triangle_angles(5)                                 # 54, 60, 66 degrees: the equilateral triangle tilted 30/5
triangle_tilt(35)                                  # -1/210 = 6 x (-1/30) x (1/42): tilts multiply
chains_through(35)                                 # [5, 7, 35]: a composite is where chains cross
tilt_factors(5005)                                 # 4 primes: tilt 1/30030 = 6^3 x their tilts, 15 chains, 7 splits
mean_split(5, 7)                                   # (6, 30, 42): Rhind's 2/35 = 1/30 + 1/42, the tilts of 5 and 7
ulam_number(20, -20)                               # 1681 = 41^2, where the ray of Euler's 4m^2 + 2m + 41 begins
diagonal_polynomial(0, 0, 1, 1)                    # (-2, 1, 0): the ray up-right from 1 carries 4n^2 - 2n + 1
strike_classes(-2, 1, 7)                           # [5, 6]: 7 strikes that ray twice, mirrored (5 + 6 = -b/4 = 4 mod 7)
spiral_constant(2, 41)                             # 6.65: no prime below 41 strikes Euler's ray, so it is bright
diagonal_field(2, 41)                              # k = 163: 4f = (4n + 1)^2 + 163, a norm in Q(sqrt(-163))
strike_sieve(1, 0, 1, 10**6)                       # the 54,110 n <= 10^6 with n^2 + 1 prime: the Gaussian primes n + i
gaussian_candidate(2, 1)                           # True: even + i*odd; only +-1 +- i break the parity rule
gaussian_orbit(2, 1)                               # its 8 copies, flip 1 + 2i included: all prime together
gaussian_rectangles(13)                            # +-3 +- 2i (odd + i*even) and its quarter turn +-2 +- 3i
mirror_squares(17, 10)                             # 9.5, 16.5, 6.5, 26.5 squares to the four mirror lines
line_fit(gaussian_orbit(17, 10), 0.3)              # 1556.0 = 4 * 389, the same at every angle
mirror_match("x", 0)                               # 100.0: the imaginary axis is an exact mirror line
mirror_match("x", 5)                               # 58.6: x = 5 is a partial mirror, keeping the multiples of 5
mirror_match("x", 3)                               # 38.3: no better than chance
gaussian_exponent(13)                              # (1.2825, 0.5880): 3 + 2i = e^(1/2 ln 13 + 0.588 i)
angle_decomposition(239)                           # [(2, 1, 1), (13, 4, -1)]: arctan(1/239) = th2 - 4 th13 mod pi/2
arctan_formula([(4, 5), (-1, 239)])                # True: Machin's formula, checked exactly
odd_factorial_quotient(7)                          # 105.0 = 7!/(2^3 * 3!) = 7!! = 7 * 5 * 3 * 1
factorial_formula(7)                               # 1.3229 = sqrt(7)/2, as for every x
wilson_root(13)                                    # 5 = 6! mod 13, and 5^2 + 1 = 26 = 2 * 13
gaussian_gcd((13, 0), (5, 1))                      # [(13, 0), (5, 1), (-2, -3)]: ends on the circle sqrt(13)
mirror_plane(13)                                   # 2: 13 stays prime in Z[sqrt 2]
mirror_test(7)                                     # True: (2 + i)^7 = 2 - i (mod 7), the mirror image
prime_check(2047)                                  # (False, 'fails the mirror: ...'): 2047 = 23 * 89 fools the strong test
prime_check(1000003)                               # (True, 'probable prime: 6k +- 1, strong base 2, and the mirror in Z[sqrt(-1)]')
circle_rectangles(65)                              # [(8, 1), (7, 4)]: two rectangles, so 65 is composite
circle_rectangles(5)                               # [(2, 1)]: one rectangle, coprime corners, so 5 is prime
rectangle_test(11)                                 # (True, 2): no points on the circle, one on x^2 + 2y^2
euler_factor(1000009)                              # 3413, from its two rectangles; 293 * 3413 = 1000009
split_bits(13)                                     # (True, False, True): splits on x^2+y^2 and x^2+xy+y^2
class_from_bits(split_bits(13))                    # 13: three planes name the class mod 24
zeta8_norm(-4, -4, -2, 1)                          # 17 = A^2 - 2B^2, the norm in Z[zeta8]
zeta8_factors(17), zeta8_factors(7)                # (4, 2): p = 1 mod 8 splits into four primes
len(octagonal_set(6.5))                            # 153 points, carried onto itself by an eighth turn
eisenstein_prime(3, 1), eisenstein_prime(2, 0)     # (True, True): norm 7 splits, 2 stays whole
len(eisenstein_orbit(3, 1))                        # 12 copies, one in each sector of the hexagonal plane
eisenstein_sector(11, 3), eisenstein_sector(2, 1)  # (0, None): None means it sits on a mirror line
form_disc(1), form_disc(0)                         # (-3, -4): x^2+xy+y^2 and x^2+y^2 in one family
eisenstein_reps(91)                                # 24 ways, = 6 * (divisors 1 mod 3 less those 2 mod 3)
loeschian(10), loeschian(100)                      # (False, True): 2 mod 3 primes need an even power
ellipse_points(10000) / ellipse_law(10000)         # 1.0005: the count is the ellipse's area, 2 pi N / sqrt 3
eisenstein_sign_split(11, 3)                       # (12, 0): twelve images, six rotations and six reflections
eisenstein_sign_split(5, 0)                        # (0, 6): on a mirror line the two signs collapse
fundamental_place(5, 1), fundamental_place(2, 1)   # ('inside', 'mid line'): the one sector, in integers
sector_census(400)                                 # (37, 4, 1, 474), and 12*37 + 6*5 = 474
prime_race(100)                                    # (11, 13): primes 1 mod 3, then 2 mod 3
race_bias(10**7), race_bias(400) == sector_census(400)[1]   # (229, True): the bias is the unit ray
round(race_normal(100000), 3)                      # 0.837: the race scaled to mean 1
```

`verify` checks Theorem 1 and its converse, Propositions 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19 and 20, and Corollaries 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18 and 19, the half squares to the mirror lines, the line fits and Propositions 21 and 22 of Section 10, the factorial formula and Wilson's root of Section 11, the mirror prime check of Section 12, the partial mirror lines, the circle test of Section 13, the eight classes mod 24 of Section 14, the eighth roots of unity of Section 15 the twelve sectors of Section 16, the counting laws of Section 17, the sign of Section 18 and the race of Section 19 — forty-eight checks in a few seconds.

## The paper in short

The pyramid makes one classical fact visible at a glance: apart from 2 and 3, a prime never sits on the base corner or on the even corner of a level. That is exactly the statement that every prime `p > 3` satisfies `p ≡ ±1 (mod 6)`.

This is a **filter, not a primality test**. Up to 1,000,000 there are 333,332 candidate positions and only 78,496 of them hold primes — 23.5%. The revised draft replaces the original paper's claim of a constant-cost primality test with that smaller, correct claim, and adds measured results:

- **Composite zigzags.** The multiples of a prime `p` trace their own path across the candidate vertices, with level steps alternating between two fixed sizes `2p − 2Lₚ + 1` and `2Lₚ − 1` that sum to `2p`. Collecting the zigzags of all primes reproduces the sieve of Eratosthenes.
- **Rotation of every multiple.** Including the multiples that miss the candidate vertices, the multiples of `p` cycle through the three corners, climbing exactly `p` levels per turn.
- **Height.** The chance that level `L` holds a prime is about `3 / ln(3L)`, and the count of prime levels below height `H` tracks `li(3H) − li(5)` closely. Treating the zigzags as independent overshoots by `2e^(−γ) ≈ 1.123`, which is Mertens' third theorem.
- **Twins and cousins.** Two consecutive prime levels are twin primes when the first level is even and cousin primes when it is odd. Up to 10,000,000 there are 58,979 of the first and 58,621 of the second. A twin needs two adjacent levels clear, which costs four residues mod 2p; parity halves them, leaving M ≢ ±⌊Lₚ/2⌋ (mod p) — the prime's own index decides which twins it destroys. The same rule drops out of three bilinear forms with no modular arithmetic, the twin analogue of Sundaram's sieve; p's row meets the diagonal at (p²−1)/6, below which it adds nothing new, and at which its strike is new exactly when p²−2 is prime. A twin pair shares one index t against two moduli, so its two squares and their product fall at M = 6t²−2t, 6t², 6t²+2t — evenly spaced by 2t, with the window between them sieved by the smaller primes alone.
- **Waves.** Level `L` lies on the zigzag of `p` exactly when `cos(π(2L − 1) / 2p)` returns to its value at `Lₚ`, which gives the closed-form level progressions `L = 2pm + Lₚ` and `L = 2pm + (2p + 1 − Lₚ)`.
- **The odd line.** Dropping the base vertices leaves the odd numbers, and there each prime's zigzag is a single arithmetic progression `ℓ = ℓₚ + pj` of step `p`. The pyramid's two branches of period `2p` are what survives deleting every third term, the multiples of `3p`. This is the setting of Sundaram's sieve.
- **Sieving a window.** Corollary 5 gives the first level of each prime's zigzag inside a band in closed form, `L = A + ((r − A) mod 2p)`, so any window can be sieved on its own without touching a level beneath it. A 200,000-level window costs 0.009 s at height 10⁶ and 0.083 s at 10¹¹. The prime list can be dropped altogether by running every odd `q ≡ ±1 (mod 6)` up to `√(3B)` as a generator, which gives the identical answer for a factor of about `ln(3B)/6` more work — so a band can be filtered from its two endpoints alone.
- **The mod-30 wheel.** The same construction on 2 × 3 × 5 gives levels of 30 numbers with 8 candidate spokes, raising the prime share among candidates to 29.4%.

Every numerical claim in the paper was checked against an exact sieve; the ranges and counts are stated with the results.

## The explorer

A single HTML file with no dependencies. It draws any range of levels, and lets you

- test any number against both the original rule and the corrected one,
- trace the zigzag of any prime, with or without the multiples that miss the candidate vertices,
- mark the twin and cousin pairs and the base vertex each one straddles,
- compare the prime levels in view against the `3 / ln(3L)` prediction,
- recompute the statistics up to 1,000,000,
- sieve any window of up to 200,000 levels starting as high as 10¹², using the closed-form entry point, with or without a prime list,
- walk the window between the two squares of a twin pair, where the squares and their product
  sit evenly spaced by 2t and everything else is left to smaller primes, and read the same
  window in all three coordinates — twin axis, level and odd index — side by side,
- widen the pair to any two primes p < q and watch the even spacing, the clean interior and the
  odd-line steps all break as soon as the gap exceeds 2,
- count gaps along the spine instead of subtracting them: the candidate vertices
  5, 7, 11, 13, 17, 19, 23, 25, 29, ... one to a level and knowing nothing of primes,
  with each prime gap drawn as a run of composite vertices and the whole distribution
  of vertex gaps charted beside it, and ask for the largest and smallest vertex gap
  across any range of levels, beside the bounds Corollaries 15 and 16 actually prove,
- and switch to the mod-30 ring of 8 spokes.

`explorer/fold.html` animates Proposition 32: it takes the 30-degree sector of the
hexagonal plane and folds it across its own leading edge, twelve times. Each fold is a
mirror, two folds make a 60-degree rotation, and the twelfth brings the sector home the
right way up. At every landing the page counts how many of the folded primes sit on
primes that were already there; the answer is always all of them.

`explorer/spiral.html` does the same for Ulam's spiral (Section 9). It lets you

- click any cell and pick a direction to follow its diagonal, and read its quadratic
  `4n² + bn + c`, its discriminant, the field `Q(√−k)` it is a norm in, and whether that
  field factors uniquely,
- mark the classes a small prime strikes on the ray and check that they add up to `−b/4`,
- compare the primes in 4,000 cells of the ray with the Bateman–Horn prediction,
- light the Gaussian primes in the plane and see that, apart from `±1 ± i`, each is
  even + i·odd or odd + i·even (Proposition 20), with the split of `x² + y²` and its
  strike classes on `n² + 1`,
- draw the mirror lines and the eight copies `±x ± yi`, `±y ± xi` of any point, and see that a
  prime's flip `y + xi` is prime, swaps the parity, and strikes `n² + 1` in the mirrored class
  (Corollary 19),
- draw the two rectangles of any point, `±a ± bi` with odd + i·even corners and its quarter
  turn `±b ± ai` with even + i·odd corners, on the circle of radius `√p`, and show one parity
  class at a time to see that a quarter turn of either gives the other (Corollary 19(iv)),
- read how many grid squares a point is from each mirror line: always a whole number and a half,
  odd to both diagonals and even to one axis and odd to the other,
- draw the partial mirror lines at multiples of 5, which keep the multiples of 5 but not the primes,
- type a number into the box to be shown where it sits, with every one of its points ringed on the
  grid: a prime `p ≡ 1 (mod 4)` at the eight corners of its one rectangle and its quarter turn, a prime
  `p ≡ 3 (mod 4)` whole on the axes, and a composite with more rectangles than one, or with a common
  factor in its corners, which gives a factor of it (Section 13),
- read any point's exponential form `e^(½ ln N + iθ)`, its circle and its angle (Section 10),
- for a prime norm p ≡ 1 (mod 4), read Wilson's factorial `((p − 1)/2)! mod p` and where Euclid's algorithm
  takes it on the circle (Section 11),
- and run the forward sieve on `n² + 1` and five of the diagonals up to `n = 1,000,000`.

## How to cite

If you use this work, in a paper, a talk, a blog post or software, please cite the author:

> Soltan, Shaimaa (2026). *The step pyramid of primes: a geometric view of the 6k ± 1 structure.* Revised draft. https://github.com/shaimaasultan/The-step-pyramid-of-primes

BibTeX:

```bibtex
@misc{soltan2026steppyramid,
  author       = {Soltan, Shaimaa},
  title        = {The step pyramid of primes: a geometric view of the $6k \pm 1$ structure},
  year         = {2026},
  note         = {Revised draft},
  howpublished = {\url{https://github.com/shaimaasultan/The-step-pyramid-of-primes}}
}
```

GitHub also reads [`CITATION.cff`](CITATION.cff), so the **Cite this repository** button in the sidebar gives the same citation in APA and BibTeX.

## License

**Attribution is required.** Both licenses below oblige anyone who uses this work to credit Shaimaa Soltan as its author.

| What | License |
| --- | --- |
| The paper, its figures, the README and the rest of the text | [CC BY 4.0](LICENSE) |
| The code: `pyramid.py` and everything in `explorer/` | [MIT](LICENSE-CODE) |
| The copyright and attribution notice for both | [NOTICE](NOTICE) |

Under **CC BY 4.0** you may share and adapt the paper for any purpose, including commercially, so long as you give appropriate credit, link to the license, and say whether you changed anything. Under the **MIT License** you may do as you like with the code provided the copyright notice travels with it. Creative Commons advises against applying its licenses to software, which is why the code carries a software license instead.

Copyright © 2026 Shaimaa Soltan.

## Status

The revised draft is a working paper, not a published one. Corrections are welcome.
