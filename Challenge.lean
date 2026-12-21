module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# The gcd of a perfect squared rectangle under deletion of tiles

A *perfect squared rectangle* is a rectangle dissected into at least two
squares of pairwise distinct sizes. After scaling, all coordinates are
integers, and we work in that grid model: `Rect W H S x y` says that the
squares whose sides form the finite set `S` of positive integers, with lower
left corners `(x i, y i)`, lie in the `W × H` board, have pairwise disjoint
interiors and total area `W * H`. Indexing tiles by their sides enforces
distinctness. A *perfect squared square* is the case `W = H`.

The question is how far the greatest common divisor of the tile sides,
`S.gcd id`, is determined by a few tiles. The theorems below say:

* in a primitive dissection (gcd one) every modulus `m ≥ 2` fails to divide at
  least three sides, so deleting any two tiles never changes the gcd, and
  Bouwkamp's 259 × 261 rectangle shows both bounds are sharp;
* if `m` divides both reduced board sides, at least six sides are not
  multiples of `m`; consequently deleting five tiles cannot multiply the gcd by
  a prime dividing both reduced board sides;
* on a square board, deleting at most five tiles never changes the gcd, because
  every prime fails to divide at least six sides of a primitive perfect squared
  square;
* on a square board, deleting at most seven tiles never doubles the gcd, and
  the perfect square of side 110 shows that eight deletions can;
* the number of sides prime to three is the area modulo three;
* virtual sides that are potential differences on both axes are proportional
  to the true sides;
* seven-deletion invariance on square boards follows from the explicitly
  named hypothesis `EightNonmultiples`, which is **not** proved here.
-/

namespace TileGcd
open Finset

/-- A nontrivial dissection of the `W × H` board into squares of distinct
positive integer sides. The sides form the finite set `S`; the square of side
`i` has lower left corner `(x i, y i)`. The squares lie in the board, any two
are separated along one axis (disjoint interiors), and their areas sum to the
area of the board, so they cover it. -/
structure Rect (W H : ℕ) (S : Finset ℕ) (x y : ℕ → ℕ) : Prop where
  posW : 0 < W
  posH : 0 < H
  nontrivial : 2 ≤ S.card
  fits : ∀ i ∈ S, 0 < i ∧ x i + i ≤ W ∧ y i + i ≤ H
  apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    x i + i ≤ x j ∨ x j + j ≤ x i ∨ y i + i ≤ y j ∨ y j + j ≤ y i
  area : (∑ i ∈ S, i ^ 2) = W * H

variable {W H : ℕ} {S : Finset ℕ} {x y : ℕ → ℕ}

/-- The tile sides that are not multiples of `m`. -/
def nonmult (m : ℕ) (S : Finset ℕ) : Finset ℕ := S.filter fun i => ¬ m ∣ i

/-! ## Reduction to primitive dissections -/

/-- Every dissection is `g` times a primitive one, where `g` is the gcd of the
sides; in particular both board sides are multiples of `g`. -/
theorem scale (h : Rect W H S x y) :
    ∃ (W' H' : ℕ) (S' : Finset ℕ) (x' y' : ℕ → ℕ), Rect W' H' S' x' y' ∧ S'.gcd id = 1 ∧
      W = S.gcd id * W' ∧ H = S.gcd id * H' ∧ S = S'.image (S.gcd id * ·) := by
  sorry

/-- Deleting a set `D` of sides corresponds to deleting at most `|D|` tiles of
the primitive quotient, and the gcd of the remaining sides scales accordingly. -/
theorem transfer (h : Rect W H S x y) (D : Finset ℕ) :
    ∃ (W' H' : ℕ) (S' D' : Finset ℕ) (x' y' : ℕ → ℕ), Rect W' H' S' x' y' ∧
      S'.gcd id = 1 ∧ W = S.gcd id * W' ∧ H = S.gcd id * H' ∧ D' ⊆ S' ∧
      D'.card ≤ D.card ∧ (S \ D).gcd id = S.gcd id * (S' \ D').gcd id := by
  sorry

/-! ## Rectangles -/

/-- In a primitive perfect squared rectangle, every modulus `m ≥ 2` (prime or
not) fails to divide at least three sides. -/
theorem three_nonmult (h : Rect W H S x y) (hg : S.gcd id = 1) {m : ℕ} (hm : 2 ≤ m) :
    3 ≤ (nonmult m S).card := by
  sorry

/-- Deleting at most two tiles from a perfect squared rectangle never changes
the gcd of the sides. -/
theorem delete_two (h : Rect W H S x y) {D : Finset ℕ} (hc : D.card ≤ 2) :
    (S \ D).gcd id = S.gcd id := by
  sorry

/-- If `m ≥ 2` divides both sides of a primitive perfect squared rectangle, at
least six sides are not multiples of `m`. -/
theorem six_nonmult (h : Rect W H S x y) (hg : S.gcd id = 1) {m : ℕ} (hm : 2 ≤ m)
    (hW : m ∣ W) (hH : m ∣ H) : 6 ≤ (nonmult m S).card := by
  sorry

/-- Deleting at most five tiles cannot multiply the gcd by a prime `p` that
divides both reduced board sides `W / gcd` and `H / gcd`. -/
theorem delete_five_of_dvd (h : Rect W H S x y) {D : Finset ℕ} (hc : D.card ≤ 5)
    {p : ℕ} (pp : p.Prime) (hW : p * S.gcd id ∣ W) (hH : p * S.gcd id ∣ H) :
    ¬ p * S.gcd id ∣ (S \ D).gcd id := by
  sorry

/-- The number of sides not divisible by three is congruent to the area modulo
three. -/
theorem card_mod_three (h : Rect W H S x y) : (nonmult 3 S).card % 3 = W * H % 3 := by
  sorry

/-- A primitive perfect squared rectangle of area `2 mod 3` has at least five
sides not divisible by three. -/
theorem five_nonmult_three (h : Rect W H S x y) (hg : S.gcd id = 1)
    (hWH : W * H % 3 = 2) : 5 ≤ (nonmult 3 S).card := by
  sorry

/-- Modulo `m`, the squared sides of the nonmultiples of `m` sum to the area. -/
theorem areaMod (h : Rect W H S x y) (m : ℕ) :
    ∑ i ∈ nonmult m S, (i : ZMod m) ^ 2 = (W : ZMod m) * (H : ZMod m) := by
  sorry

/-- Let `p` be an odd prime and let the board sides be congruent and nonzero
modulo `p`. If some side not divisible by `p` is not congruent to the board
side `H`, at least six sides are not multiples of `p`. -/
theorem six_nonmult_of_residue {p : ℕ} [Fact p.Prime] (h : Rect W H S x y) (hp2 : p ≠ 2)
    (hWH : (W : ZMod p) = (H : ZMod p)) (hH0 : (H : ZMod p) ≠ 0)
    (hN : ∃ i ∈ nonmult p S, (i : ZMod p) ≠ (H : ZMod p)) : 6 ≤ (nonmult p S).card := by
  sorry

/-- A primitive perfect squared rectangle whose sides are congruent modulo a
prime `p ≥ 5` has at least six sides not divisible by `p`. -/
theorem six_nonmult_rect {p : ℕ} (h : Rect W H S x y) (hg : S.gcd id = 1) (pp : p.Prime)
    (hp5 : 5 ≤ p) (hWH : W % p = H % p) : 6 ≤ (nonmult p S).card := by
  sorry

/-- Rigidity. Let every tile carry a virtual side `z i` that is a difference of
a potential `ξ` across its horizontal extent and of a potential `η` across its
vertical extent. Then `z` is proportional to the true sides. -/
theorem rigid (h : Rect W H S x y) (ξ η z : ℕ → ℤ)
    (hx : ∀ i ∈ S, z i = ξ (x i + i) - ξ (x i))
    (hy : ∀ i ∈ S, z i = η (y i + i) - η (y i)) :
    ∀ i ∈ S, (W : ℤ) * z i = (ξ W - ξ 0) * i := by
  sorry

/-- A compatible virtual side vector that vanishes on one tile vanishes on all. -/
theorem rigid_zero (h : Rect W H S x y) (ξ η z : ℕ → ℤ)
    (hx : ∀ i ∈ S, z i = ξ (x i + i) - ξ (x i))
    (hy : ∀ i ∈ S, z i = η (y i + i) - η (y i))
    {j : ℕ} (hj : j ∈ S) (hz : z j = 0) : ∀ i ∈ S, z i = 0 := by
  sorry

/-! ## Squares -/

/-- A primitive perfect squared square has at least eight odd sides. -/
theorem eight_nonmult_two {n : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1) :
    8 ≤ (nonmult 2 S).card := by
  sorry

/-- Deleting at most seven tiles from a perfect squared square never doubles
the gcd of the sides. -/
theorem delete_seven_two {n : ℕ} (h : Rect n n S x y) {D : Finset ℕ} (hc : D.card ≤ 7) :
    ¬ 2 * S.gcd id ∣ (S \ D).gcd id := by
  sorry

/-- A primitive perfect squared square whose side is prime to three has at least
four sides not divisible by three, and their number is `1 mod 3`. -/
theorem four_nonmult_three {n : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1)
    (hn : ¬ 3 ∣ n) : 4 ≤ (nonmult 3 S).card ∧ (nonmult 3 S).card % 3 = 1 := by
  sorry

/-- In a primitive perfect squared square, every prime fails to divide at
least six sides. -/
theorem six_nonmult_sq {n p : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1) (pp : p.Prime) :
    6 ≤ (nonmult p S).card := by
  sorry

/-- The same bound for every modulus `m ≥ 2`, prime or not. -/
theorem six_nonmult_sq_modulus {n m : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1)
    (hm : 2 ≤ m) : 6 ≤ (nonmult m S).card := by
  sorry

/-- On a square board of side `n`, an odd prime `p` not dividing `n` fails to
divide at least six sides. Primitivity is not needed. -/
theorem six_nonmult_coprime {n p : ℕ} (h : Rect n n S x y) (pp : p.Prime) (hp2 : p ≠ 2)
    (hn : ¬ p ∣ n) : 6 ≤ (nonmult p S).card := by
  sorry

/-- **Five-deletion invariance.** Deleting at most five tiles from a perfect
squared square never changes the gcd of the sides. -/
theorem delete_five {n : ℕ} (h : Rect n n S x y) {D : Finset ℕ} (hc : D.card ≤ 5) :
    (S \ D).gcd id = S.gcd id := by
  sorry

/-- A primitive perfect squared square whose side is prime to three has at least
seven sides not divisible by three. -/
theorem seven_nonmult_three {n : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1)
    (hn : ¬ 3 ∣ n) : 7 ≤ (nonmult 3 S).card := by
  sorry

/-! ## Conditional theorems -/

/-- **Hypothesis, not proved here.** In every primitive perfect squared square,
every prime fails to divide at least eight sides. The case `p = 2` is
`eight_nonmult_two`; odd primes are supported only by computation. -/
def EightNonmultiples : Prop :=
  ∀ (p n : ℕ) (S : Finset ℕ) (x y : ℕ → ℕ), p.Prime → Rect n n S x y → S.gcd id = 1 →
    8 ≤ (nonmult p S).card

/-- **Conditional on `EightNonmultiples`.** Deleting at most seven tiles from a
perfect squared square never changes the gcd. -/
theorem delete_seven_of (hyp : EightNonmultiples) {n : ℕ} (h : Rect n n S x y)
    {D : Finset ℕ} (hc : D.card ≤ 7) : (S \ D).gcd id = S.gcd id := by
  sorry

/-- **Conditional on `EightNonmultiples`.** In a primitive perfect squared
square, at least nine sides are not multiples of three if `3 ∣ n`, and at least
ten otherwise. -/
theorem nine_ten_of (hyp : EightNonmultiples) {n : ℕ} (h : Rect n n S x y)
    (hg : S.gcd id = 1) : 9 + (if 3 ∣ n then 0 else 1) ≤ (nonmult 3 S).card := by
  sorry

end TileGcd

/-! ## Witnesses: explicit dissections attaining the bounds -/

namespace TileGcd.Witness
open Finset TileGcd

/-- Bouwkamp's 259 × 261 rectangle of order 13 has exactly three odd sides, so
`three_nonmult` is sharp. -/
theorem sharp_two : ∃ (W H : ℕ) (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect W H S x y ∧ S.gcd id = 1 ∧ (nonmult 2 S).card = 3 := by
  sorry

/-- Deleting three tiles can change the gcd of a perfect squared rectangle, so
`delete_two` is sharp. -/
theorem three_deletions_change : ∃ (W H : ℕ) (S D : Finset ℕ) (x y : ℕ → ℕ),
    Rect W H S x y ∧ D ⊆ S ∧ D.card = 3 ∧ S.gcd id = 1 ∧ (S \ D).gcd id = 2 := by
  sorry

/-- Deleting eight tiles can change the gcd of a perfect squared square: the
eight odd tiles of the side-110 square of order 22. So `delete_seven_two` is
sharp. -/
theorem eight_deletions_change : ∃ (S D : Finset ℕ) (x y : ℕ → ℕ),
    Rect 110 110 S x y ∧ D ⊆ S ∧ D.card = 8 ∧ S.gcd id = 1 ∧ (S \ D).gcd id = 2 := by
  sorry

/-- A primitive rectangle (781 × 680, order 15) with exactly five sides not
divisible by three; `five_nonmult_three` is sharp. -/
theorem witness_three : ∃ (W H : ℕ) (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect W H S x y ∧ S.gcd id = 1 ∧ (nonmult 3 S).card = 5 := by
  sorry

/-- A primitive rectangle (54117 × 82078, order 25) with exactly six sides not
divisible by five. -/
theorem witness_five : ∃ (W H : ℕ) (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect W H S x y ∧ S.gcd id = 1 ∧ (nonmult 5 S).card = 6 := by
  sorry

/-- Moroń's 33 × 32 rectangle has exactly seven sides not divisible by seven. -/
theorem witness_seven : ∃ (W H : ℕ) (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect W H S x y ∧ S.gcd id = 1 ∧ (nonmult 7 S).card = 7 := by
  sorry

/-- The 69 × 61 rectangle of order nine has exactly eight sides not divisible by
eleven. -/
theorem witness_eleven : ∃ (W H : ℕ) (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect W H S x y ∧ S.gcd id = 1 ∧ (nonmult 11 S).card = 8 := by
  sorry

end TileGcd.Witness
