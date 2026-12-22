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

The question is how many tiles must be deleted before the greatest common
divisor of the remaining sides, `S.gcd id`, can change. The main results:

* deleting at most seven tiles from a perfect squared square never changes the
  gcd, and a square of side 110 shows that eight deletions can;
* in a primitive perfect squared square (gcd one) every odd prime fails to
  divide at least nine sides, so eight deletions can multiply the gcd only by a
  power of two;
* for the prime three the exact minimum is nine if three divides the side of the
  board and ten otherwise;
* on rectangles, deleting two tiles never changes the gcd and three can.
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
      D'.card ≤ D.card ∧ (S \ D).gcd id = S.gcd id * (S' \ D').gcd id ∧
      S = S'.image (S.gcd id * ·) := by
  sorry

/-! ## One axis: the balance of signed sides -/

/-- For every function of the height, its increments along the tiles, weighted
by the sides, add up to the width times its increment along the board. -/
theorem potential {R : Type*} [CommRing R] (h : Rect W H S x y) (φ : ℕ → R) :
    ∑ i ∈ S, (i : R) * (φ (y i + i) - φ (y i)) = (W : R) * (φ H - φ 0) := by
  sorry

/-- Law at a level. Modulo `m`, the signed sides of the nonmultiples of `m` that
end at the height `v` balance: a tile counts `+i` if its top is at `v` and `-i`
if its bottom is. Only the board itself contributes on the right. -/
theorem level_law (h : Rect W H S x y) (m v : ℕ) :
    ∑ i ∈ nonmult m S, (i : ZMod m) *
        ((if y i + i = v then 1 else 0) - (if y i = v then 1 else 0)) =
      (W : ZMod m) * ((if H = v then 1 else 0) - (if 0 = v then 1 else 0)) := by
  sorry

/-- Law at a residue class. Over all heights in one residue class modulo `m`,
the signed sides of the nonmultiples of `m` balance exactly, in the integers. -/
theorem class_law (h : Rect W H S x y) (m : ℕ) (ρ : ZMod m) :
    ∑ i ∈ nonmult m S, (i : ℤ) *
        ((if ((y i + i : ℕ) : ZMod m) = ρ then 1 else 0) - (if (y i : ZMod m) = ρ then 1 else 0)) =
      (W : ℤ) * ((if (H : ZMod m) = ρ then 1 else 0) - (if (0 : ZMod m) = ρ then 1 else 0)) := by
  sorry

/-! ## Squares -/

/-- If an odd prime divides both sides of a primitive perfect squared
rectangle, it fails to divide at least nine of the sides of the tiles. -/
theorem nine_nonmult_of_dvd (h : Rect W H S x y) (hg : S.gcd id = 1) {p : ℕ} (pp : p.Prime)
    (hp2 : p ≠ 2) (hW : p ∣ W) (hH : p ∣ H) : 9 ≤ (nonmult p S).card := by
  sorry

/-- On a square board whose side is not divisible by the odd prime `p`, at
least nine sides are not divisible by `p`. No primitivity is needed. -/
theorem nine_nonmult_of_not_dvd {n : ℕ} (h : Rect n n S x y) {p : ℕ} (pp : p.Prime)
    (hp2 : p ≠ 2) (hn : ¬ p ∣ n) : 9 ≤ (nonmult p S).card := by
  sorry

/-- In a primitive perfect squared square every odd prime fails to divide at
least nine sides. -/
theorem nine_nonmult_odd {n : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1) {p : ℕ}
    (pp : p.Prime) (hp2 : p ≠ 2) : 9 ≤ (nonmult p S).card := by
  sorry

/-- A primitive perfect squared square has at least eight odd sides. -/
theorem eight_nonmult_two {n : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1) :
    8 ≤ (nonmult 2 S).card := by
  sorry

/-- In a primitive perfect squared square every modulus `m ≥ 2`, prime or not,
fails to divide at least eight sides. -/
theorem eight_nonmult_modulus {n : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1) {m : ℕ}
    (hm : 2 ≤ m) : 8 ≤ (nonmult m S).card := by
  sorry

/-- **Seven deletions.** Deleting at most seven tiles from a perfect squared
square never changes the gcd of the sides. -/
theorem delete_seven {n : ℕ} (h : Rect n n S x y) {D : Finset ℕ} (hc : D.card ≤ 7) :
    (S \ D).gcd id = S.gcd id := by
  sorry

/-- Deleting at most eight tiles can multiply the gcd only by a power of two:
no odd prime can enter. -/
theorem delete_eight {n : ℕ} (h : Rect n n S x y) {D : Finset ℕ} (hc : D.card ≤ 8)
    {p : ℕ} (pp : p.Prime) (hp2 : p ≠ 2) : ¬ p * S.gcd id ∣ (S \ D).gcd id := by
  sorry

/-- In a primitive perfect squared square of side `n`, at least nine sides are
not divisible by three if `3 ∣ n`, and at least ten otherwise. -/
theorem nine_ten {n : ℕ} (h : Rect n n S x y) (hg : S.gcd id = 1) :
    9 + (if 3 ∣ n then 0 else 1) ≤ (nonmult 3 S).card := by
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

/-- A primitive perfect squared rectangle whose sides are congruent modulo a
prime `p ≥ 5` has at least six sides not divisible by `p`. -/
theorem six_nonmult_rect {p : ℕ} (h : Rect W H S x y) (hg : S.gcd id = 1) (pp : p.Prime)
    (hp5 : 5 ≤ p) (hWH : W % p = H % p) : 6 ≤ (nonmult p S).card := by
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

end TileGcd

/-! ## Witnesses: explicit dissections -/

namespace TileGcd.Witness
open Finset TileGcd

/-- Eight deletions can change the gcd of a perfect squared square. In
Duijvestijn's square 110A, of side 110 and order 22, exactly the eight listed
sides are odd, and deleting them leaves gcd two. So `delete_seven` is sharp. -/
theorem eight_deletions_change : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect 110 110 S x y ∧ S.card = 22 ∧ S.gcd id = 1 ∧
      nonmult 2 S = {3, 7, 13, 15, 17, 21, 23, 27} ∧ (nonmult 2 S).card = 8 ∧
      (S \ nonmult 2 S).gcd id = 2 := by
  sorry

/-- Nine deletions can triple the gcd: a square of order 29 whose side is
divisible by three, with exactly the nine listed sides not divisible by three. -/
theorem nine_deletions_change : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect 1026 1026 S x y ∧ S.card = 29 ∧ S.gcd id = 1 ∧
      nonmult 3 S = {1, 4, 5, 14, 19, 52, 56, 70, 71} ∧ (nonmult 3 S).card = 9 ∧
      (S \ nonmult 3 S).gcd id = 3 := by
  sorry

/-- Ten deletions can triple the gcd: a square of order 24 whose side is not
divisible by three, with exactly the ten listed sides not divisible by three. -/
theorem ten_deletions_change : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect 316 316 S x y ∧ S.card = 24 ∧ S.gcd id = 1 ∧
      nonmult 3 S = {10, 13, 14, 23, 37, 52, 55, 65, 79, 172} ∧ (nonmult 3 S).card = 10 ∧
      (S \ nonmult 3 S).gcd id = 3 := by
  sorry

/-- A primitive 195 × 141 rectangle of order 13; three divides both sides of the
board, and exactly nine tiles have sides not divisible by three. So
`nine_nonmult_of_dvd` is sharp for `p = 3`. -/
theorem nine_rect : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect 195 141 S x y ∧ S.card = 13 ∧ S.gcd id = 1 ∧
      nonmult 3 S = {1, 4, 5, 14, 19, 52, 56, 70, 71} ∧ (nonmult 3 S).card = 9 := by
  sorry

/-- Bouwkamp's 259 × 261 rectangle of order 13 has exactly three odd sides, so
`three_nonmult` is sharp for `m = 2`. -/
theorem sharp_two : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect 259 261 S x y ∧ S.card = 13 ∧ S.gcd id = 1 ∧
      nonmult 2 S = {1, 129, 131} ∧ (nonmult 2 S).card = 3 := by
  sorry

/-- Deleting the three odd tiles of Bouwkamp's 259 × 261 rectangle leaves gcd
two, so `delete_two` is sharp. -/
theorem three_deletions_change : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect 259 261 S x y ∧ S.card = 13 ∧ S.gcd id = 1 ∧
      nonmult 2 S = {1, 129, 131} ∧ (nonmult 2 S).card = 3 ∧
      (S \ nonmult 2 S).gcd id = 2 := by
  sorry

/-- A primitive 781 × 680 rectangle of order 15 with exactly five sides not
divisible by three; `five_nonmult_three` is sharp. -/
theorem witness_three : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect 781 680 S x y ∧ S.card = 15 ∧ S.gcd id = 1 ∧ (nonmult 3 S).card = 5 := by
  sorry

/-- A primitive 54117 × 82078 rectangle of order 25 with exactly six sides not
divisible by five. -/
theorem witness_five : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect 54117 82078 S x y ∧ S.card = 25 ∧ S.gcd id = 1 ∧ (nonmult 5 S).card = 6 := by
  sorry

/-- Moroń's 33 × 32 rectangle of order nine has exactly seven sides not divisible
by seven. -/
theorem witness_seven : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect 33 32 S x y ∧ S.card = 9 ∧ S.gcd id = 1 ∧ (nonmult 7 S).card = 7 := by
  sorry

/-- The 69 × 61 rectangle of order nine has exactly eight sides not divisible by
eleven. -/
theorem witness_eleven : ∃ (S : Finset ℕ) (x y : ℕ → ℕ),
    Rect 69 61 S x y ∧ S.card = 9 ∧ S.gcd id = 1 ∧ (nonmult 11 S).card = 8 := by
  sorry

end TileGcd.Witness
