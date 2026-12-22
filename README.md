# The tile gcd of perfect squared rectangles under deletion

[Paper, version 2 (PDF)](paper/tile-gcd.pdf) · [Statements](Challenge.lean) · [Lean proofs](TileGcd/) · [Provenance](formalization.yaml) · [Computations](probes/)

Dissect a rectangle into at least two squares of distinct integer sides and let *g* be the gcd of the sides. Counts of sides below are for *primitive* dissections, i.e. after dividing all sides by *g*. **On a square board, deleting any five tiles never changes *g*.** Eight deletions can change it; six and seven are open. On rectangles, deleting any two tiles never changes *g*, and two is sharp:

![Bouwkamp's 259 x 261 rectangle with its three odd tiles shaded, and the side-110 perfect square with its eight odd tiles shaded](paper/witnesses.svg)

Left: Bouwkamp's 259 × 261 rectangle (1947) has gcd 1 and only three odd sides, 1, 129 and 131; deleting them leaves gcd 2. Right: the perfect square of side 110 has eight odd sides; deleting them leaves gcd 2.

## What is proved in Lean

All statements are in [`Challenge.lean`](Challenge.lean) (namespace `TileGcd`) and proved in the module tree [`TileGcd`](TileGcd/). A primitive dissection is one whose sides have gcd 1; `nonmult m S` is the set of sides not divisible by `m`.

| Lean name | Statement |
|---|---|
| `three_nonmult` | Primitive: every modulus *m* ≥ 2 fails to divide at least 3 sides. |
| `delete_two` | Deleting ≤ 2 tiles never changes the gcd (any rectangle). |
| `six_nonmult` | Primitive rectangle, *m* ≥ 2 dividing both board sides: at least 6 nonmultiples. |
| `delete_five`, `six_nonmult_sq` | **Squares: deleting ≤ 5 tiles never changes the gcd**; every modulus fails to divide at least 6 sides of a primitive square. |
| `six_nonmult_coprime`, `seven_nonmult_three`, `six_nonmult_rect`, `areaMod` | Odd prime not dividing the side: 6 nonmultiples (no primitivity needed); 7 nonmultiples of 3 when 3 ∤ *n*; 6 for primes *p* ≥ 5 on primitive rectangles with *W* ≡ *H* (mod *p*). |
| `delete_five_of_dvd` | Deleting ≤ 5 tiles never multiplies the gcd by a prime dividing both reduced sides. |
| `eight_nonmult_two`, `delete_seven_two` | Primitive squares: at least 8 odd sides; any square: deleting ≤ 7 tiles never doubles the gcd. |
| `card_mod_three`, `five_nonmult_three`, `four_nonmult_three` | The number of sides prime to 3 is the area mod 3, with consequences. |
| `rigid`, `rigid_zero` | Virtual sides that are potential differences on both axes are proportional to the true sides. |
| `scale`, `transfer` | Every dissection is *g* times a primitive one; deletions transfer to the quotient. |
| `Witness.*` | The two dissections above, and primitive rectangles with exactly 5, 6, 7, 8 nonmultiples of 3, 5, 7, 11. Only the first attains a Lean lower bound (area ≡ 2 mod 3); the others have *W* ≢ *H* mod *p* and are upper bounds only. |
| `delete_seven_of`, `nine_ten_of` | **Conditional** on the named hypothesis `EightNonmultiples` (every prime misses at least 8 sides of a primitive perfect squared square), which is *not* proved. |

Only `propext`, `Classical.choice` and `Quot.sound` are used. The model is the integer grid; the scaling from real coordinates is standard and not formalized.

## Checking it

```sh
lake exe cache get
lake build                                 # TileGcd.lean prints the axiom report
lake comparator --config comparator.json   # Challenge.lean against the proofs
```

Lean and Mathlib are pinned at 4.37.1, and every file is a Lean module. Comparator accepted all 30 declarations locally with the Lean kernel, con-ron and NanoDa.

## What is not proved in Lean

Section 10 of the paper reports exact computations, labelled as evidence: `probes/seven.py` and `probes/seven-independent.py` support `EightNonmultiples` (hence seven-deletion invariance on squares); `probes/seven8.py` and `probes/mod4.py` suggest that when eight deletions change the gcd it exactly doubles; `probes/rect.py` gives the minima 5, 6, 7, 8 for *p* = 3, 5, 7, 11 over all primitive rectangles. The finite prime range now rests on integer certificates recomputed by `probes/certs.py` instead of the seam-determinant bound; the soundness of the enumeration is still unverified. Each needs only Python 3; `python3 probes/seven.py` and `python3 probes/rect.py` finish in seconds. The files in `notes/` are the working notes behind the paper; `notes/square-gcd.md` is an older written proof of five-deletion invariance, superseded by the Lean proof.

## Sources and contributions

- Dissections from C. J. Bouwkamp (1947), A. J. W. Duijvestijn and S. E. Anderson's catalogues at [squaring.net](https://www.squaring.net); the network theory of Brooks, Smith, Stone and Tutte (1940); parity observations by Anderson and J. DeVincentis.
- The eight-and-nine odd tile bound is from the earlier paper [Odd tiles in a perfect squared square](https://hexagonmath.org/2612.05367) ([Sinity/odd-tiles](https://github.com/Sinity/odd-tiles)).
- Sinity directed the project. OpenAI Codex (GPT-6.3 Astra) and Anthropic Claude (Fable 5.2, Opus 5.5) developed the mathematics, the Lean proofs, the computations and the text. No human mathematical review is claimed, and no claim of priority is made beyond the literature search described in the paper.

Code is licensed under Apache-2.0 (`LICENSE`); the paper, figure and notes under CC BY 4.0 (`NOTICE`).
