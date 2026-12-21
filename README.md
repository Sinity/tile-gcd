# The tile gcd of perfect squared rectangles under deletion

[Paper (PDF)](paper/tile-gcd.pdf) · [Statements](Challenge.lean) · [Lean proofs](TileGcd/) · [Provenance](formalization.yaml) · [Computations](probes/)

Dissect a rectangle into at least two squares of distinct integer sides and let *g* be the gcd of the sides. **Deleting any two tiles never changes *g*. On a square board, deleting any seven tiles never doubles it, and deleting five never multiplies it by a prime dividing the reduced side.** Both "two" and "seven" are sharp:

![Bouwkamp's 259 x 261 rectangle with its three odd tiles shaded, and the side-110 perfect square with its eight odd tiles shaded](paper/witnesses.svg)

Left: Bouwkamp's 259 × 261 rectangle (1947) has gcd 1 and only three odd sides, 1, 129 and 131; deleting them leaves gcd 2. Right: the perfect square of side 110 has eight odd sides; deleting them leaves gcd 2.

## What is proved in Lean

All statements are in [`Challenge.lean`](Challenge.lean) (namespace `TileGcd`) and proved in the module tree [`TileGcd`](TileGcd/). A primitive dissection is one whose sides have gcd 1; `nonmult m S` is the set of sides not divisible by `m`.

| Lean name | Statement |
|---|---|
| `three_nonmult` | Primitive: every modulus *m* ≥ 2 fails to divide at least 3 sides. |
| `delete_two` | Deleting ≤ 2 tiles never changes the gcd (any rectangle). |
| `six_nonmult` | Primitive and *m* divides both board sides: at least 6 nonmultiples. |
| `delete_five_of_dvd` | Deleting ≤ 5 tiles never multiplies the gcd by a prime dividing both reduced sides. |
| `eight_nonmult_two`, `delete_seven_two` | Squares: at least 8 odd sides; deleting ≤ 7 tiles never doubles the gcd. |
| `card_mod_three`, `five_nonmult_three`, `four_nonmult_three` | The number of sides prime to 3 is the area mod 3, with consequences. |
| `rigid`, `rigid_zero` | Virtual sides that are potential differences on both axes are proportional to the true sides. |
| `scale`, `transfer` | Every dissection is *g* times a primitive one; deletions transfer to the quotient. |
| `Witness.*` | The two dissections above, and rectangles attaining 5, 6, 7, 8 nonmultiples of 3, 5, 7, 11. |
| `delete_seven_of`, `nine_ten_of` | **Conditional** on the named hypothesis `EightNonmultiples` (every prime misses at least 8 sides of a primitive perfect squared square), which is *not* proved. |

Only `propext`, `Classical.choice` and `Quot.sound` are used. The model is the integer grid; the scaling from real coordinates is standard and not formalized.

## Checking it

```sh
lake exe cache get
lake build                                 # TileGcd.lean prints the axiom report
lake comparator --config comparator.json   # Challenge.lean against the proofs
```

Lean and Mathlib are pinned at 4.37.1, and every file is a Lean module. Comparator accepted all 22 declarations locally with the Lean kernel, con-ron and NanoDa.

## What is not proved in Lean

Section 9 of the paper reports exact computations, labelled as evidence: `probes/seven.py` and `probes/seven-independent.py` support `EightNonmultiples` (hence seven-deletion invariance on squares); `probes/seven8.py` and `probes/mod4.py` suggest that when eight deletions change the gcd it exactly doubles; `probes/rect.py` gives the minima 5, 6, 7, 8 for *p* = 3, 5, 7, 11 on rectangles. They rely on an unformalized determinant bound and an unverified enumeration. Each needs only Python 3; `python3 probes/seven.py` and `python3 probes/rect.py` finish in seconds. A written proof of five-deletion invariance for primes not dividing the side is in `notes/square-gcd.md`, and its formalization is in progress. The other files in `notes/` are the working notes behind the paper.

## Sources and contributions

- Dissections from C. J. Bouwkamp (1947), A. J. W. Duijvestijn and S. E. Anderson's catalogues at [squaring.net](https://www.squaring.net); the network theory of Brooks, Smith, Stone and Tutte (1940); parity observations by Anderson and J. DeVincentis.
- The eight-and-nine odd tile bound is from the earlier paper [Odd tiles in a perfect squared square](https://hexagonmath.org/2612.05367) ([Sinity/odd-tiles](https://github.com/Sinity/odd-tiles)).
- Sinity directed the project. OpenAI Codex (GPT-6.3 Astra) and Anthropic Claude (Fable 5.2, Opus 5.5) developed the mathematics, the Lean proofs, the computations and the text. No human mathematical review is claimed, and no claim of priority is made beyond the literature search described in the paper.

Code is licensed under Apache-2.0 (`LICENSE`); the paper, figure and notes under CC BY 4.0 (`NOTICE`).
