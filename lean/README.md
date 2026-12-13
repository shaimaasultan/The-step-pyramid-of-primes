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
| `twinPrimes_of_polignac` | twins is the `d = 2` case |

`gap_residues` is the one that speaks to gaps directly, and reading it
shows the gap in the argument: its conclusion is about `p` and `q`, and
both are hypotheses. Discharging them — producing a prime pair at a
given even gap, above every bound — is the open problem.

## Building

Needs the Lean toolchain (`elan`) and mathlib:

    cd lean
    lake exe cache get
    lake build

`lake exe cache get` fetches prebuilt mathlib; without it the build
compiles mathlib from source, which takes hours.
