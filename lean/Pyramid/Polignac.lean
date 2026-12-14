/-
# The step pyramid of primes — the Polignac side

Companion formalization to "The step pyramid of primes", Section 7.

## What this file claims, and what it does not

De Polignac's conjecture (1849) is **open**.  Not one value of `d` is
settled, the twin case `d = 2` included.  This file does not prove it,
and no argument in the paper bears on it.

The paper's results are *conditional*: given two primes `p < q`, they
pin down where `p²`, `pq` and `q²` sit in each of the pyramid's three
coordinates, and show the window between the squares is clean exactly
when `q = p + 2`.  Every such statement takes the pair as a hypothesis.
Polignac asserts that pairs **exist**, infinitely often, for every even
gap.  Structure is not existence, and the distance between them is the
whole of the open problem.

So `Polignac` below is a `def ... : Prop` — a statement, never a
theorem.  Everything proved here is what the pyramid actually supplies.
The `#print axioms` commands at the foot of the file are the check:
each proved result rests on Lean's own axioms and not on `sorryAx`,
while `Polignac` is never discharged at all.
-/

import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand

namespace Pyramid

/-! ## 1. The candidate vertex (Theorem 1) -/

/-- Every prime above 3 is `±1 (mod 6)`: it sits on a candidate vertex
of the pyramid.  This is a filter, not a primality test — 25 and 35
satisfy it too. -/
theorem prime_mod_six {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ (2 ∣ p) := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have h3' : ¬ (3 ∣ p) := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  omega

/-! ## 2. The three coordinates -/

/-- The pyramid level of `n`, namely `⌈n/3⌉`. -/
def level (n : ℕ) : ℕ := (n + 2) / 3

/-- The position of `n` on the odd line. -/
def oddIndex (n : ℕ) : ℕ := (n - 1) / 2

/-- The twin-axis position of `n`, for `n ≡ ±1 (mod 6)`.
    One formula serves both residues. -/
def twinAxis (n : ℕ) : ℕ := (n + 1) / 6

/-- A prime `≡ 5 (mod 6)` is the top vertex of an even level. -/
theorem level_eq_of_mod_six_five (t : ℕ) : level (6 * t + 5) = 2 * t + 2 := by
  unfold level; omega

/-- A prime `≡ 1 (mod 6)` is the right vertex of an odd level. -/
theorem level_eq_of_mod_six_one (t : ℕ) : level (6 * t + 1) = 2 * t + 1 := by
  unfold level; omega

/-! ## 3. Corollary 12 — the gap fixes the pair's residues

This is the one result in the paper that speaks directly to prime gaps.
It constrains the *form* a pair must take.  It produces no pair. -/

/-- **Corollary 12.**  For primes `p < q` above 3 with `q = p + d`:
the gap is even, and its residue mod 6 forces the pair's residues. -/
theorem gap_residues {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 < p) (hq3 : 3 < q) (hd : q = p + d) :
    d % 2 = 0 ∧
    (d % 6 = 2 → p % 6 = 5 ∧ q % 6 = 1) ∧
    (d % 6 = 4 → p % 6 = 1 ∧ q % 6 = 5) ∧
    (d % 6 = 0 → p % 6 = q % 6) := by
  have hpm := prime_mod_six hp hp3
  have hqm := prime_mod_six hq hq3
  omega

/-- A twin pair is always `(6t - 1, 6t + 1)`: the gap decides this, it is
not a choice of notation. -/
theorem twin_form {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) (hp3 : 3 < p) :
    p % 6 = 5 ∧ (p + 2) % 6 = 1 := by
  have h := gap_residues hp hq hp3 (by omega) (rfl : p + 2 = p + 2)
  exact h.2.1 (by norm_num)

/-- A cousin pair is always `(6t + 1, 6t + 5)`. -/
theorem cousin_form {p : ℕ} (hp : p.Prime) (hq : (p + 4).Prime) (hp3 : 3 < p) :
    p % 6 = 1 ∧ (p + 4) % 6 = 5 := by
  have h := gap_residues hp hq hp3 (by omega) (rfl : p + 4 = p + 4)
  exact h.2.2.1 (by norm_num)

/-! ## 4. Proposition 15 — where a twin pair sits -/

/-- **Proposition 15(i), (ii).**  The twin pair at index `t` occupies
levels `2t` and `2t + 1`, and odd indices `3t - 1` and `3t`. -/
theorem twin_coordinates (t : ℕ) (ht : 1 ≤ t) :
    level (6 * t - 1) = 2 * t ∧ level (6 * t + 1) = 2 * t + 1 ∧
    oddIndex (6 * t - 1) = 3 * t - 1 ∧ oddIndex (6 * t + 1) = 3 * t := by
  unfold level oddIndex
  refine ⟨by omega, by omega, by omega, by omega⟩

/-! ## 5. Proposition 14 — the twin square window

Over `ℤ`, so that `6t - 1` needs no side condition. -/

/-- **Proposition 14.**  The two squares of a twin pair and their product
land at twin-axis positions `6t² - 2t`, `6t²` and `6t² + 2t`. -/
theorem twin_window_positions (t : ℤ) :
    (6 * t - 1) ^ 2 = 6 * (6 * t ^ 2 - 2 * t) + 1 ∧
    (6 * t - 1) * (6 * t + 1) = 6 * (6 * t ^ 2) - 1 ∧
    (6 * t + 1) ^ 2 = 6 * (6 * t ^ 2 + 2 * t) + 1 := by
  refine ⟨by ring, by ring, by ring⟩

/-- **Proposition 14(iii).**  Those three are evenly spaced, step `2t`. -/
theorem twin_window_evenly_spaced (t : ℤ) :
    6 * t ^ 2 - (6 * t ^ 2 - 2 * t) = 2 * t ∧
    6 * t ^ 2 + 2 * t - 6 * t ^ 2 = 2 * t := by
  refine ⟨by ring, by ring⟩

/-! ## 6. Proposition 16 and Corollary 11 — any two prime squares

`e` is the half-gap: `q = p + 2e`.  The gap between primes above 3 is
always even (`gap_residues`), so `e` is the natural parameter, and a
twin pair is `e = 1`. -/

/-- **Proposition 16(i).**  With half-gap `e` and twin-axis span `m`, the
spans on the twin axis, in levels and on the odd line are `m`, `2m`, `3m`
— the ratio `1 : 2 : 3`, for every pair. -/
theorem span_ratio (p q e m : ℤ) (hq : q = p + 2 * e) (hm : 3 * m = e * (p + q)) :
    q ^ 2 - p ^ 2 = 6 * m := by
  subst hq; linear_combination (-2 : ℤ) * hm

/-- Twelve times the amount by which `pq` sits below the midpoint of the
two squares on the twin axis, where `c = 1` when `p ≡ q (mod 6)` and
`c = -1` when they differ.  Writing `d = q - p`, this is `d² - 2(1 - c)`:
that is `d²` for matching residues and `d² - 4` for opposite ones. -/
theorem offset_formula (p q c : ℤ) :
    (p ^ 2 - 1) + (q ^ 2 - 1) - 2 * (p * q - c) = (q - p) ^ 2 - 2 * (1 - c) := by
  ring

/-- **Corollary 11.**  The three products are evenly spaced exactly when
the gap is 2 — that is, exactly for a twin pair.  Matching residues
(`c = 1`) can never give even spacing; opposite residues (`c = -1`) do so
only at `d = 2`. -/
theorem evenly_spaced_iff_gap_two {d c : ℤ} (hd : 0 < d) (hc : c = 1 ∨ c = -1) :
    d ^ 2 - 2 * (1 - c) = 0 ↔ (c = -1 ∧ d = 2) := by
  rcases hc with rfl | rfl
  · constructor
    · intro h
      exact absurd h (by nlinarith)
    · rintro ⟨h, -⟩
      norm_num at h
  · constructor
    · intro h
      have hz : (d - 2) * (d + 2) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hz with h1 | h2
      · exact ⟨rfl, by linarith⟩
      · exact absurd h2 (by linarith)
    · rintro ⟨-, rfl⟩
      norm_num

/-! ## 7. Corollary 13 — where p's next mark falls

Corollary 6 names two landmarks in p's column, `p²` and `pq`, without
saying what separates them.  The step is uniform on the odd line and in
no other coordinate. -/

/-- **Corollary 13(i).**  On the odd line the marks of `p` from `p²`
onward form one progression of common difference exactly `p`.  This is
the textbook "start at `p²`, step by `p`" — true here and nowhere else
in the pyramid. -/
theorem oddIndex_mark (p j : ℕ) (hp : p % 2 = 1) :
    oddIndex (p * (p + 2 * j)) = oddIndex (p * p) + p * j := by
  have hsq : p * p % 2 = 1 := by simp [Nat.mul_mod, hp]
  have hrw : p * (p + 2 * j) = p * p + 2 * (p * j) := by ring
  unfold oddIndex
  rw [hrw]
  omega

/-- **Corollary 13(ii).**  `p² + p` is never a candidate, for any odd
`p`: it is `p(p + 1)`, and `p + 1` is even.  So among the numbers the
step is `2p`, not `p`. -/
theorem sq_add_self_not_candidate (p : ℕ) (hp : p % 2 = 1) :
    (p * p + p) % 6 ≠ 1 ∧ (p * p + p) % 6 ≠ 5 := by
  have hsq : p * p % 2 = 1 := by simp [Nat.mul_mod, hp]
  omega

/-- **Corollary 13(iii).**  The first candidate multiple of `p` above
`p²` is `p² + 2p` when `p ≡ 5 (mod 6)`, and `p² + 4p` when `p ≡ 1`,
because then `p + 2 ≡ 3` and `p(p + 2)` is a base vertex.  Corollary 12
deciding the case once again. -/
theorem next_candidate_multiple (p : ℕ) (h : p % 6 = 1 ∨ p % 6 = 5) :
    p * p % 6 = 1 ∧
    (p % 6 = 5 → (p * p + 2 * p) % 6 = 5) ∧
    (p % 6 = 1 → (p * p + 2 * p) % 6 = 3 ∧ (p * p + 4 * p) % 6 = 5) := by
  have hsq : p * p % 6 = 1 := by rcases h with h | h <;> simp [Nat.mul_mod, h]
  refine ⟨hsq, ?_, ?_⟩ <;> omega

/-- **Corollary 14.**  The period of `p`'s column, in all three
coordinates at once: `p`, `2p`, `3p` — the ratio `1 : 2 : 3` again.

No hypothesis at all: `m` need not be prime, need not be a candidate,
need not be coprime to 6.  The reason is that the three coordinates are
floor divisions by 6, 3 and 2, and adding `6p` to the numerator moves
each by an exact multiple of its own divisor.  That is why *any*
quantity read in all three comes out in the ratio `1 : 2 : 3` — the
window spans of Proposition 16(i) and the twin spans of Proposition 15
are the same phenomenon.

Corollary 13(iv) follows: of any six consecutive cofactors exactly two
are coprime to 6, so each period carries two marks and the two gaps
between them sum to the period.  Those gaps are Theorem 2's long and
short steps. -/
theorem column_period (p m : ℕ) :
    twinAxis (p * (m + 6)) = twinAxis (p * m) + p ∧
    level (p * (m + 6)) = level (p * m) + 2 * p := by
  have hrw : p * (m + 6) = p * m + 6 * p := by ring
  unfold twinAxis level
  rw [hrw]
  omega

/-- The odd line completes the ratio with period `3p`.  Unlike the other
two this needs `pm > 0`, and only because `ℓ n = (n - 1)/2` truncates in
`ℕ`: at `pm = 0` the left side is `3p - 1`.  An artefact of the natural
numbers, not of the arithmetic — over `ℤ` the three read alike. -/
theorem column_period_oddLine (p m : ℕ) (hp : 0 < p) (hm : 0 < m) :
    oddIndex (p * (m + 6)) = oddIndex (p * m) + 3 * p := by
  have hpos : 0 < p * m := Nat.mul_pos hp hm
  have hrw : p * (m + 6) = p * m + 6 * p := by ring
  unfold oddIndex
  rw [hrw]
  omega

/-! ## 8. Proposition 17 — the vertex gap

`vertex L` is the pyramid's spine: one candidate to a level, in order,
defined with no appeal to primality.  25 sits in it as comfortably as
23.  Against it a prime gap is a count rather than a distance. -/

/-- The candidate vertex of level `L`, with `e L` written out. -/
def vertex (L : ℕ) : ℕ := 3 * L - 1 - L % 2

/-- **Proposition 17(i).**  `vertex L` is a candidate and lives at level `L`. -/
theorem vertex_candidate (L : ℕ) (hL : 1 ≤ L) :
    (vertex L % 6 = 1 ∨ vertex L % 6 = 5) ∧ level (vertex L) = L := by
  unfold vertex level
  omega

/-- The defining identity, free of truncated subtraction:
`V(L) + (L mod 2) + 1 = 3L`. -/
theorem vertex_add_parity (L : ℕ) (hL : 1 ≤ L) :
    vertex L + L % 2 + 1 = 3 * L := by
  unfold vertex; omega

/-- **Proposition 17(ii).**  `d = 3ΔL - ((L_q mod 2) - (Lₚ mod 2))`,
written without subtracting in `ℕ`. -/
theorem vertex_gap (Lp Lq : ℕ) (hp : 1 ≤ Lp) (hq : Lp ≤ Lq) :
    vertex Lq - vertex Lp + Lq % 2 = 3 * (Lq - Lp) + Lp % 2 := by
  unfold vertex; omega

/-- **Proposition 17(iii).**  `ΔL` is the nearest integer to `d/3`:
the two never differ by more than 1, and `d/3` is never a half. -/
theorem level_gap_nearest (Lp Lq : ℕ) (hp : 1 ≤ Lp) (hq : Lp ≤ Lq) :
    3 * (Lq - Lp) ≤ vertex Lq - vertex Lp + 1 ∧
    vertex Lq - vertex Lp ≤ 3 * (Lq - Lp) + 1 := by
  unfold vertex; omega

/-- **Proposition 17(iv).**  `d mod 3` fixes both level parities.
Corollary 12 in another dress, since `L` is even exactly when the
vertex is `5 (mod 6)`. -/
theorem vertex_gap_parities (Lp Lq : ℕ) (hp : 1 ≤ Lp) (hq : Lp ≤ Lq) :
    ((vertex Lq - vertex Lp) % 3 = 0 → Lp % 2 = Lq % 2) ∧
    ((vertex Lq - vertex Lp) % 3 = 1 → Lp % 2 = 1 ∧ Lq % 2 = 0) ∧
    ((vertex Lq - vertex Lp) % 3 = 2 → Lp % 2 = 0 ∧ Lq % 2 = 1) := by
  unfold vertex; omega

/-- **Corollary 15.**  Bertrand's postulate bounds the vertex gap:
`ΔL ≤ Lₚ - 1`, here as `level q + 1 ≤ 2 * level p`, which says the same
without subtracting in `ℕ`.

The Bertrand step is mathlib's `Nat.exists_prime_lt_and_le_two_mul`,
so this is closed, not assumed.  Note it gives `r ≤ 2p` rather than
`r < 2p`, and at `q = 2p` the bound is false — so the proof first rules
that out, which is easy since `2p` is even.

The bound is tight as an inequality about levels (`q = 2p - 1` attains
it for every `p`) and hopelessly loose about primes: it permits
`ΔL = 670,244` at level 670,245 where the largest ever seen below
`p = 3,000,000` is 49. -/
theorem vertex_gap_le_level (p q : ℕ) (hp : p.Prime) (h3 : 3 < p) (hq : q.Prime)
    (hpq : p < q) (hnext : ∀ r, p < r → r < q → ¬ r.Prime) :
    level q + 1 ≤ 2 * level p := by
  obtain ⟨r, hr, hpr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul p (by omega)
  have hqr : q ≤ r := by
    by_contra hc
    exact hnext r hpr (by omega) hr
  have hq2 : q < 2 * p := by
    rcases lt_or_eq_of_le (le_trans hqr hr2) with h | h
    · exact h
    · exfalso
      have hd : (2 : ℕ) ∣ q := ⟨p, h⟩
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd
      omega
  have hpm := prime_mod_six hp h3
  unfold level
  omega

/-- The same bound written as a vertex gap. -/
theorem vertex_gap_le (p q : ℕ) (hp : p.Prime) (h3 : 3 < p) (hq : q.Prime)
    (hpq : p < q) (hnext : ∀ r, p < r → r < q → ¬ r.Prime) :
    level q - level p ≤ level p - 1 := by
  have h := vertex_gap_le_level p q hp h3 hq hpq hnext
  omega

/-! ## 10. The `gaps` command, as a computable function

`python pyramid.py gaps <first> <last>` reports the largest and smallest
vertex gap over a range of levels, and the explorer does the same from a
browser.  Here the same scan is a Lean function, so the kernel checks the
numbers all three produce.

This section proves nothing.  The bound that IS proved is
`vertex_gap_le_level` above; everything here is computation, and a `#guard`
is only as good as the definition it runs on. -/

/-- Primality by trial division to √n.  Computable, and small enough that
`#guard` evaluates it in the kernel without `native_decide`. -/
def isPrimeB (n : ℕ) : Bool :=
  if n < 2 then false
  else ((List.range (n.sqrt + 1)).drop 2).all (fun d => n % d != 0)

/-- The scan behind the `gaps` command.  `prev` is the level of the last
prime vertex seen; `hi` and `lo` are the largest and smallest ΔL among pairs
that START at or below `last`, with `lo = 0` meaning none seen yet.

A pair counts when it starts in range, so the walk must continue past `last`
to close the final one — the step `pyramid.py` originally got wrong, which
is why `gapLimits 999 1001` is among the guards below.

Returns `none` when the fuel runs out, so a scan that stopped early cannot
be mistaken for an answer. -/
def scanGaps : ℕ → ℕ → ℕ → Option ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _, _, _, _ => none
  | fuel + 1, L, last, prev, hi, lo =>
      if isPrimeB (vertex L) then
        match prev with
        | none =>
            if last < L then some (0, 0)
            else scanGaps fuel (L + 1) last (some L) hi lo
        | some p =>
            let d := L - p
            let hi' := max hi d
            let lo' := if lo = 0 then d else min lo d
            if last < L then some (hi', lo')
            else scanGaps fuel (L + 1) last (some L) hi' lo'
      else
        if last < L && prev.isNone then some (0, 0)
        else scanGaps fuel (L + 1) last prev hi lo

/-- `(largest ΔL, smallest ΔL)` over the consecutive prime pairs that start
at a level in `first .. last`; `(0, 0)` when no such pair exists. -/
def gapLimits (first last : ℕ) : Option (ℕ × ℕ) :=
  scanGaps (2 * last + 128) first last none 0 0

/-! ## 11. The conjecture itself — stated, never proved -/

/-- **De Polignac's conjecture (1849).**  Every even number occurs as the
gap between consecutive primes, infinitely often. -/
def Polignac : Prop :=
  ∀ d : ℕ, 0 < d → 2 ∣ d → ∀ N : ℕ, ∃ p q : ℕ,
    N < p ∧ p.Prime ∧ q.Prime ∧ q = p + d ∧
    ∀ r : ℕ, p < r → r < q → ¬ r.Prime

/-- The twin prime conjecture. -/
def TwinPrimes : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime

/-- Twin primes is the `d = 2` case of Polignac.  This direction *is*
provable — it is the easy one, and it is the only link between the two
that anyone has. -/
theorem twinPrimes_of_polignac : Polignac → TwinPrimes := by
  intro h N
  obtain ⟨p, q, hN, hp, hq, hqd, -⟩ := h 2 (by norm_num) ⟨1, rfl⟩ N
  subst hqd
  exact ⟨p, hN, hp, hq⟩

/-
## Where the gap is

Everything above is proved.  `Polignac` is not, and nothing above brings
it closer.  To see why, read `gap_residues` again: its conclusion is a
statement *about* `p` and `q`, and both are hypotheses.  Discharging
those hypotheses — producing a prime pair at a given even gap, above
every bound — is precisely what no one can do.

The pyramid tells you what a pair must look like.  It does not tell you
that one is there.
-/

/-! ## 10. The definitions agree with the paper's worked numbers

`#guard` is checked by the kernel at compile time: a wrong value fails
the build.  These are the `t = 1` row of the table in Section 7 — the
twin pair (5, 7), its squares and their product. -/

#guard level 25 = 9
#guard level 35 = 12
#guard level 49 = 17

#guard oddIndex 25 = 12
#guard oddIndex 35 = 17
#guard oddIndex 49 = 24

#guard twinAxis 25 = 4
#guard twinAxis 35 = 6
#guard twinAxis 49 = 8

-- the spans: 4, 8 and 12, in ratio 1 : 2 : 3
#guard twinAxis 49 - twinAxis 25 = 4
#guard level 49 - level 25 = 8
#guard oddIndex 49 - oddIndex 25 = 12

-- Corollary 13, on p = 5, 7 and 23
#guard (5*5 + 5) % 6 = 0                        -- 30 = 5 x 6, never a candidate
#guard (5*5 + 2*5) % 6 = 5                      -- 35 = 5 x 7
#guard (7*7 + 2*7) % 6 = 3                      -- 63 = 7 x 9, a base vertex
#guard (7*7 + 4*7) % 6 = 5                      -- 77 = 7 x 11
#guard 23*23 + 2*23 = 575                       -- 23 x 25, which 5 struck long before

#guard oddIndex (5*7) = oddIndex (5*5) + 5      -- odd line: step exactly p
#guard twinAxis (5*11) = twinAxis (5*5) + 5     -- twin axis: period p
#guard level (5*11) = level (5*5) + 10          -- levels: period 2p
#guard oddIndex (5*11) = oddIndex (5*5) + 15    -- odd line: period 3p

-- Corollary 14 needs no hypothesis: m = 9 is not a candidate (9 = 3 mod 6)
#guard twinAxis (7*15) = twinAxis (7*9) + 7
#guard level (7*15) = level (7*9) + 14
#guard oddIndex (7*15) = oddIndex (7*9) + 21

-- Proposition 17: the spine, and gaps counted along it
#guard vertex 2 = 5
#guard vertex 3 = 7
#guard vertex 10 = 29
#guard vertex 9 = 25                            -- composite, and in the sequence all the same
#guard level (vertex 1000) = 1000
#guard List.map vertex [2,3,4,5,6,7] = [5,7,11,13,17,19]

-- 23 and 29 are consecutive primes: levels 8 and 10, one composite vertex between
#guard vertex 8 = 23
#guard vertex 10 = 29
#guard vertex 9 = 25

-- Corollary 15 is not vacuous: its hypotheses are satisfiable at (5, 7)
example : level 7 + 1 ≤ 2 * level 5 :=
  vertex_gap_le_level 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro r h1 h2; have : r = 6 := by omega
        subst this; decide)

-- Corollary 15 is tight as an inequality about levels: q = 2p - 1 attains it
#guard level 9 + 1 = 2 * level 5                -- p = 5
#guard level 13 + 1 = 2 * level 7               -- p = 7
#guard level 21 + 1 = 2 * level 11              -- p = 11

-- the gaps command: the same numbers pyramid.py and the explorer report
#guard isPrimeB 97 = true
#guard isPrimeB 91 = false
#guard isPrimeB 2 = true
#guard isPrimeB 1 = false
#guard gapLimits 2 100 = some (5, 1)          -- d = 14 at 113
#guard gapLimits 3 9 = some (2, 1)            -- 23 to 29 straddles the top
#guard gapLimits 999 1001 = some (3, 1)       -- 3001 to 3011, the regression
#guard gapLimits 250 780 = some (11, 1)       -- d = 34 at 1,327
#guard gapLimits 7 19 = some (2, 1)
#guard gapLimits 31 32 = some (0, 0)          -- 91 and 95: no pair at all

-- and the pair itself, through Corollary 12
example : (5 : ℕ) % 6 = 5 ∧ (5 + 2 : ℕ) % 6 = 1 :=
  twin_form (by norm_num) (by norm_num) (by norm_num)

example : (7 : ℕ) % 6 = 1 ∧ (7 + 4 : ℕ) % 6 = 5 :=
  cousin_form (by norm_num) (by norm_num) (by norm_num)

#print axioms prime_mod_six
#print axioms gap_residues
#print axioms twin_form
#print axioms cousin_form
#print axioms twin_coordinates
#print axioms twin_window_positions
#print axioms twin_window_evenly_spaced
#print axioms span_ratio
#print axioms offset_formula
#print axioms evenly_spaced_iff_gap_two
#print axioms oddIndex_mark
#print axioms sq_add_self_not_candidate
#print axioms next_candidate_multiple
#print axioms column_period
#print axioms column_period_oddLine
#print axioms vertex_candidate
#print axioms vertex_add_parity
#print axioms vertex_gap
#print axioms level_gap_nearest
#print axioms vertex_gap_parities
#print axioms vertex_gap_le_level
#print axioms vertex_gap_le
#print axioms twinPrimes_of_polignac

end Pyramid
