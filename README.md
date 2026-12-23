# The tile gcd of perfect squared squares under deletion

[Paper, version 5 (PDF)](paper/tile-gcd.pdf) · [Statements](Challenge.lean) · [Lean proofs](TileGcd/) · [Provenance](formalization.yaml) · [Computations](probes/)

Dissect a square into at least two squares of distinct integer sides, and let *g* be the gcd of the sides. **Deleting any seven tiles never changes *g*.** Eight deletions can, so seven is best possible.

![The side-110 perfect squared square with its eight odd tiles in green, and the side-316 square with its ten tiles not divisible by three in green](paper/witnesses.svg)

The numbers are side lengths. Left: Duijvestijn's square 110A of side 110 has gcd 1 and exactly eight odd sides; deleting them leaves gcd 2. Right: the square of side 316 has gcd 1 and exactly ten sides not divisible by 3; deleting them leaves gcd 3.

The reason is a bound for each prime. In a *primitive* perfect squared square (sides with gcd 1), every odd prime fails to divide at least **nine** sides, and at least eight sides are odd. For the prime 3 the exact minimum is nine if 3 divides the side of the board and ten otherwise.

Published at [Hexagon 2612.05700](https://hexagonmath.org/2612.05700) · [Diderot](https://projectdiderot.com/papers/95f589af-1a24-44a4-a80a-fd0239b32595) · [Palomar registry entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000020&version=2). New in version 5: the step from real to integer sides is proved in Lean, large primes have more nonmultiples, and at least five sides of a primitive rectangle are not divisible by 3.

## What is proved in Lean

All statements are in [`Challenge.lean`](Challenge.lean) (namespace `TileGcd`, 41 theorems, and four definitions) and proved in the module tree [`TileGcd`](TileGcd/). `nonmult m S` is the set of sides not divisible by `m`.

| Lean name | Statement |
|---|---|
| `delete_seven` | **Squares: deleting ≤ 7 tiles never changes the gcd.** |
| `nine_nonmult_odd`, `eight_nonmult_two`, `eight_nonmult_modulus` | Primitive squares: at least 9 nonmultiples of every odd prime, 8 odd sides, 8 nonmultiples of every modulus *m* ≥ 2. |
| `delete_eight`, `delete_eight_two_pow` | Squares: deleting ≤ 8 tiles can multiply the gcd only by a power of two, at most 64. |
| `nine_ten` | Primitive squares of side *n*: at least 9 nonmultiples of 3 if 3 ∣ *n*, at least 10 otherwise. |
| `nine_nonmult_of_dvd`, `nine_nonmult_of_not_dvd` | The two cases of the bound nine. The first holds for primitive rectangles with both sides divisible by the odd prime; the second needs no primitivity. |
| `potential`, `level_law`, `class_law` | The balance of signed sides along one axis, on which the proof rests. |
| `exists_rect` | For a dissection of a rectangle with real sides, one factor turns the sides of the rectangle and of all tiles into integers, and the tiles of these sides have a dissection with integer corners. |
| `scale`, `transfer` | Every dissection is *g* times a primitive one; deletions transfer to the quotient. |
| `three_nonmult`, `delete_two` | Rectangles: at least 3 nonmultiples of every modulus (primitive), and deleting ≤ 2 tiles never changes the gcd. |
| `six_nonmult`, `six_nonmult_rect`, `five_nonmult_of_three`, `card_mod_three` | Primitive rectangles: at least 6 nonmultiples if *m* divides both sides, or if *p* ≥ 5 is prime and *W* ≡ *H* mod *p*; at least 5 nonmultiples of 3. For any rectangle, the number of sides not divisible by 3 is congruent to *WH* modulo 3. |
| `Repeated.prime_lt_two_pow`, `Repeated.delete_factor_le` | Squares, equal tiles allowed: if a prime *p* divides the side of the board or of some tile but not all tiles, and *k* sides are not divisible by *p*, then *p* < 2^*k*. Deleting *d* tiles, but not all, multiplies the gcd by at most the binomial coefficient of *d* over ⌊*d*/2⌋. |
| `Repeated.modulus_bound`, `Repeated.prime_le`, `Repeated.prime_lt_sq`, `Repeated.prime_lt_four_pow` | The corresponding bounds for rectangles. |
| `Witness.*` | Explicit dissections: squares of side 110, 1026 and 316 where 8, 9 and 10 deletions change the gcd; Bouwkamp's 259 × 261 rectangle, where 3 do; a 195 × 141 rectangle attaining nine for the prime 3; and rectangles with 5, 6, 7, 8 nonmultiples of 3, 5, 7, 11. |

Only the axioms `propext`, `Classical.choice` and `Quot.sound` are used, with no `native_decide`. The other theorems use integer sides and corners; `exists_rect` shows that this is no restriction for tiles of different sizes. The six catalogue squares in Section 8 of the paper are checked in [`TileGcd/Catalogue.lean`](TileGcd/Catalogue.lean).

## The idea

Look at one axis. The heights at which tiles begin or end are the vertices of a graph, and each tile not divisible by *p* is an edge from its lower to its upper height. If *p* does not divide the side of the board, the board is one more edge, counted negatively. At every height the signed sides balance modulo *p*. Over all heights in one residue class they balance exactly, because a multiple of *p* starts and ends in the same class. All edges have different lengths. A finite search, evaluated by the Lean kernel and proved sound for all odd primes at once, shows that no such graph has eight or fewer tiles. Section 5 of the paper does the case of four edges by hand.

## Checking it

```sh
lake exe cache get
lake build TileGcd.Zero && lake build TileGcd.One   # two long kernel computations, one at a time
lake build                                 # everything; TileGcd.lean prints the axiom report
lake comparator --config comparator.json   # Challenge.lean against the proofs
```

Lean and Mathlib are pinned at 4.37.1, and every file is a Lean module. Comparator accepted all 41 statements locally, with the Lean kernel and NanoDa. A third kernel, con-ron, ran out of memory at 12 GiB here on version 4 and decided nothing. The two long computations take about 4 and 9 minutes and stay below 4 GiB.

## What is not proved

- Whether eight deletions can multiply the gcd by 4 or more. `probes/seven8.py` with `probes/mod4.py`, and a scan of 47,404 catalogued squares (`probes/catalogue.py`), suggest not.
- The exact minimum for primes *p* ≥ 5. Nine is a lower bound; the catalogues give upper bounds from 13 up.
- The exact minima for rectangles beyond *p* = 2 and 3. `probes/rect.py` indicates 6, 7, 8 for *p* = 5, 7, 11.

These scripts are exact computations but not formal proofs, and no theorem depends on them. `probes/levels.py` is a separate Python version of the search in the proof. The files in `notes/` are older working notes.

## Related projects

- [One square of each size](https://github.com/Sinity/one-square-of-each-size): one square of each side 1, 2, 3, … tiles a quarter-plane and a half-plane.
- [More tilings by different squares](https://github.com/Sinity/more-square-tilings): unbounded regions, prescribed multiplicities, surfaces, and the squares 1, …, *n* in a small square.
- [The small squares cannot stay together](https://github.com/Sinity/connected-squares): in no tiling of the plane by different squares are the squares 1, …, *n* connected for all *n* ≤ 25 at once.
- [Every triangle twice](https://github.com/Sinity/triangle-tilings): the plane tiled by equilateral triangles of sides 1, 2, 3, …, each side exactly twice.
- [Consecutive squares in disjoint rectangles](https://github.com/Sinity/consecutive-squares): for every large *n* the squares 1, …, *n* can be split into at least two groups, each of at least two squares that tile a rectangle.
- [Odd tiles in a perfect squared square](https://github.com/Sinity/odd-tiles): if the sides have gcd 1, at least eight tiles are odd, and at least nine if the side of the square is odd.

## Sources and contributions

- Dissections from C. J. Bouwkamp (1947), A. J. W. Duijvestijn and S. E. Anderson's catalogues at [squaring.net](https://www.squaring.net); the network theory of Brooks, Smith, Stone and Tutte (1940); parity observations by Anderson and J. DeVincentis.
- The eight-and-nine odd tile bound is from the earlier paper [Odd tiles in a perfect squared square](https://hexagonmath.org/2612.05367) ([Sinity/odd-tiles](https://github.com/Sinity/odd-tiles)).
- Sinity directed the project. OpenAI Codex (GPT-6.3 Astra) and Anthropic Claude (Fable 5.2, Opus 5.5, Opus 5.6) developed the mathematics, the Lean proofs, the computations and the text. No human mathematical review is claimed, and no claim of priority is made beyond the literature search described in the paper.

The whole repository, including the paper, is licensed under Apache-2.0 (`LICENSE`). The paper is also available under CC BY 4.0 (`NOTICE`).
