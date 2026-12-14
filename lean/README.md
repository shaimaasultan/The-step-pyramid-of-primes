# Polignac, formalized against the pyramid

`Pyramid/Polignac.lean` states de Polignac's conjecture in Lean 4 and
proves what the paper actually gives toward it.

## The point of the file

De Polignac's conjecture is open. The paper proves nothing about it, and
neither does this file. What the file does is make that boundary
*machine-checkable* rather than a claim in prose:

- `Polignac` is a `def ... : Prop`. It is stated and never proved.
- Everything else is a real theorem with a real proof. There is no
  `sorry` anywhere in the file.
- The `#print axioms` block at the foot prints the axioms each result
  rests on. If any proof were a hole, `sorryAx` would appear there.

So the compiler enforces the division: structure on one side, existence
on the other.

## What is proved

| Lean name | Paper |
|---|---|
| `prime_mod_six` | Theorem 1 — every prime above 3 is on a candidate vertex |
| `level_eq_of_mod_six_five`, `level_eq_of_mod_six_one` | the two vertex kinds |
| `gap_residues` | **Corollary 12** — the gap mod 6 forces the pair's residues |
| `twin_form`, `cousin_form` | twins are `(6t-1, 6t+1)`, cousins `(6t+1, 6t+5)` |
| `twin_coordinates` | Proposition 15(i), (ii) |
| `twin_window_positions`, `twin_window_evenly_spaced` | Proposition 14 |
| `span_ratio` | Proposition 16(i) — the ratio 1 : 2 : 3 |
| `offset_formula`, `evenly_spaced_iff_gap_two` | Proposition 16(iv), Corollary 11 |
| `oddIndex_mark`, `sq_add_self_not_candidate` | **Corollary 13**(i), (ii) — step `p` on the odd line, `2p` among the numbers |
| `next_candidate_multiple` | Corollary 13(iii) — `p²+2p` or `p²+4p` by residue |
| `column_period` | **Corollary 14**(i), (ii) — periods `p` and `2p`; no hypothesis on `m` at all |
| `column_period_oddLine` | Corollary 14(iii) — period `3p`; needs `pm > 0`, an `ℕ`-truncation artefact |
| `vertex`, `vertex_candidate`, `vertex_add_parity` | **Proposition 17**(i) — the spine `V(L) = 3L - 1 - (L mod 2)` |
| `vertex_gap`, `level_gap_nearest`, `vertex_gap_parities` | Proposition 17(ii)–(iv) — `ΔL` is the nearest integer to `d/3` |
| `vertex_gap_le_level`, `vertex_gap_le` | **Corollary 15** — `ΔL ≤ Lₚ - 1`, via mathlib's Bertrand |
| `isPrimeB`, `scanGaps`, `gapLimits` | the `gaps` command as a computable scan — checked, not proved |
| `twinPrimes_of_polignac` | twins is the `d = 2` case |

The three periods of Corollary 14 are `p`, `2p`, `3p` — the same
`1 : 2 : 3` as `span_ratio`, and for the same reason: `twinAxis`,
`level` and `oddIndex` are floor divisions by 6, 3 and 2, so every
quantity read in all three arrives in that ratio.

Corollary 15 is closed, not assumed: the Bertrand step is mathlib's
`Nat.exists_prime_lt_and_le_two_mul`, so the axiom report stays at
Lean's own three. That theorem gives `r ≤ 2p` rather than `r < 2p`,
and the bound is false at `q = 2p`, so the proof rules that out first.

Corollaries 16 and 17 are **not** formalized. They rest on Nagura, Dusart,
Baker–Harman–Pintz, Ford–Green–Konyagin–Maynard–Tao and Polymath, none of
which is in mathlib, so the paper cites them and `pyramid.py verify` checks
them numerically. Only Corollary 15's Bertrand step is machine-checked here.
Proposition 18 is a finite computation over one period of the waves of
5 to r (74 million levels at r = 23), done in `pyramid.py`, not in Lean.

`vertex` is the one place a reader can see the shape of the whole thing:
it is defined with no primality at all, runs 5, 7, 11, 13, 17, 19, 23,
**25**, 29, ... one to a level, and a prime gap is a run of composite
entries along it. Polignac asks whether runs of every length recur
forever; twins, whether runs of length zero do.

`gap_residues` is the one that speaks to gaps directly, and reading it
shows the gap in the argument: its conclusion is about `p` and `q`, and
both are hypotheses. Discharging them — producing a prime pair at a
given even gap, above every bound — is the open problem.

## Status: verified

Builds clean against mathlib, Lean `v4.37.0-rc2`. **0 occurrences of
`sorry`.** The axiom report for all 23 results is

    [propext, Classical.choice, Quot.sound]

Lean's own three axioms, and no `sorryAx`.

Two negative tests confirm the checks actually bite:

- asserting the answer `pyramid.py` used to give for levels 999 to 1001
  (`gapLimits 999 1001 = some (1, 1)`, before the straddling-pair fix)
  fails the build, and so does starving `gapLimits` of fuel — a scan
  that stops early returns `none` rather than a plausible number
- changing one `#guard` to a wrong value (`level 25 = 10`) fails the
  build with `did not evaluate to true`;
- adding `theorem bogus : Polignac := by sorry` is immediately reported
  as `declaration uses sorry`, and its axioms print as
  `[propext, sorryAx]`.

So the absence of `sorryAx` from the 23 real results is meaningful,
not an artefact of nothing being checked.

## Building

Needs the Lean toolchain (`elan`) and mathlib:

    cd lean
    lake exe cache get
    lake build

`lake exe cache get` fetches prebuilt mathlib; without it the build
compiles mathlib from source, which takes hours.

The 49 `#guard` lines pin the definitions to the paper's own
worked numbers: the `t = 1` row of the Section 7 table, where the pair
(5, 7) gives 25, 35, 49 at twin-axis 4, 6, 8, levels 9, 12, 17 and odd
indices 12, 17, 24 — spans 4, 8, 12 in ratio 1 : 2 : 3. They agree with
`pyramid.py`.
