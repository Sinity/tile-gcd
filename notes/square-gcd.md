# Five deletions preserve the tile gcd of a perfect squared square

*Working note, kept with the repository for context. Scripts named here are in `probes/`. Only the statements listed in the README as Lean-verified are kernel-checked.*

**Theorem.** Tile a square by at least two squares of distinct positive integer side lengths. Delete any set of at most five side lengths from the inventory. The gcd of the remaining lengths is the gcd of the whole inventory.

In particular, for a primitive tiling (gcd one) and **every** prime p, at least six lengths are nonmultiples of p. Taking p=2 and using area modulo four gives at least eight odd tiles if the board side is even, and at least nine if it is odd. Both bounds are attained, as detailed in parity.md. This applies to both simple and compound perfect squares. Equal board dimensions matter. For general rectangles even three deletions can change the gcd, as in the [1947 example of Bouwkamp](https://dwc.knaw.nl/DL/publications/PU00018294.pdf#page=2).

## Proof

Divide by the original gcd. Generic horizontal and vertical sections show that all board and tile coordinates in this normalization are integers. If deletion increases the gcd, some prime p divides every retained size. There are therefore k tiles with sizes nonzero modulo p, with 1≤k≤5. Call these the exceptional tiles. Let L be the board side and r its residue modulo p. Lower-case letters a, b, etc. denote sides of the corresponding tiles A,B, etc.

At a generic position on the x-axis, record the set of exceptional tiles met by the corresponding vertical cut. Call this an x-section. Use the analogous convention for y. Ignore interval endpoints throughout. Each section has sum of sizes congruent to r. In particular, no two sections, even on different axes, can differ by adding just one tile. Two tiles that overlap in x-projection cannot overlap in y-projection. Thus any x-section and any y-section share at most one member.

### Case 1. The board side is divisible by p

No section can be a singleton. The largest exceptional tile A must meet at least two other exceptional projections in x, because one shorter interval cannot cover its projection. The same is true in y, requiring four different other tiles. Thus k=5. Call the two x-neighbors B,C and the two y-neighbors D,E.

Each of B,C covers a portion of A in x missed by the other. There are therefore sections AB and AC. Likewise there are sections AD and AE. In particular, B,C,D,E all have the same nonzero residue, the negative of the side of A. Also B,C cannot overlap each other in x, since that would give a triple ABC within A. Here we use that three open intervals that meet pairwise have a common point.

If p=2, five odd tiles contradict the parity of the area. Otherwise every x-section containing D lacks A and contains at most three tiles (at most one of B,C). The equal nonzero residues force exactly three, so E is always present. Similarly D is present whenever E is. Their x-projections are identical, contradicting distinct lengths.

### Case 2. The board side is nonzero modulo p

Every section is nonempty. Let S be the sum of the exceptional sides. The integral of the section cardinality on each axis is S. If S=L then both axes are partitioned into singletons. Each tile appearing alone in a y-section starts at an x-coordinate divisible by p, since all the tiles to its left along that cut have lengths divisible by p. This contradicts the start of the second x-interval. A sole exceptional tile would itself span the board and is impossible. Hence S>L.

The maximum cardinalities on the two axes are each at least two and sum to at most k+1≤6. There are two possibilities.

#### Some axis has maximum two

Suppose it is y. Let T be the set of tiles appearing in pairs on that axis. These tiles cannot appear alone on either axis, so their residues differ from r. Each exceptional tile outside T does appear alone and has residue r. Whenever a member of T occurs in y it is paired with another member. Hence the longest member meets at least two others in y, so |T|≥3.

If |T|=3, write C for the longest and A,B for the others. C meets both in y, so A and B cannot overlap there, as three pairwise intersecting intervals would have a common point. The y-interval of C is therefore exactly partitioned by the intervals of A and B. In particular their side lengths satisfy c=a+b.

In x, C can meet neither A nor B. It cannot occur alone, or paired with a single outsider of residue r. Thus two outsiders must exist, and both must accompany C. This gives c≡−r modulo p. If any x-section contained A without B, it could only contain A and zero, one or two outsiders. Zero and one are impossible, and two would force a≡−r≡c, so b≡0. Thus A always occurs with B in x, and conversely. They have equal lengths, a contradiction.

If |T|=4, there is at most one outsider. Every x-section containing the longest member of T also contains another member of T, since a singleton or a pair with a residue-r outsider is impossible. At least two such other members are required to cover its x-projection. Two more were required in y. This exceeds |T|.

If |T|=5, every y-section has size two, so S=2L. No x-section can be a singleton, and hence they all have size two as well. A constant double cover of [0,L] by intervals splits into two consecutive partitions. Indeed start the two intervals at zero, and at each interior endpoint match finishing intervals to starting intervals. No single tile spans the board. Thus the two partitions use two and three tiles. The pair summing to L is unique, since another such pair would either repeat a size or leave zero length for the fifth tile. So the same pair partitions both axes.

These two squares now occupy opposite corners with side lengths u,v satisfying u+v=L. The other three exceptional tiles lie in the two remaining u × v gaps. Every section must meet one of the three, so both gaps contain such tiles. In the gap containing just one exceptional tile, this tile must span both projections of the gap, forcing u=v. This too is impossible.

#### Both axes have maximum three

Every x-triple and y-triple intersect in exactly one tile, since there are only five exceptional tiles and they share at most one. On at least one axis all triples are identical. Indeed if two different x-triples occur, their distinct complementary pairs must both lie in every y-triple, fixing that triple. Rotate so there is only one x-triple ABC and fix a y-triple CDE.

We first show that there are no pairs on either axis. Any pair must join one of A,B to one of D,E, since the other possibilities are subsets of existing triples. A y-pair would force an x-pair, as its member from D,E can neither occur alone nor belong to an x-triple. Thus if a pair exists, relabel to give an x-pair AD.

The x-interval of D must be covered by A and B, since D cannot occur alone or in an x-triple. The intervals of A and B have a common interior, and D cannot meet this intersection. By connectedness D can meet only one of A,B in x, so it is contained in A. Thus d<a. But A already meets B,C,D in x, so in y it can meet only E, which must cover it since A cannot occur alone. Thus a<e. Now E meets A,C,D in y, so B alone must cover E in x, giving e<b. Finally B meets A,C,E in x, so D must cover B in y, giving b<d. This is contradictory.

With pairs excluded, every section has size one or three. On each axis the positions giving triples have total length t=(S−L)/2>0. In x this is the common intersection of A,B,C. At most one of the three intervals extends to the left of the intersection, since otherwise a pair would occur just outside. Likewise at most one extends to the right. By distinctness one tile has size exactly t and the other two extend in opposite directions. Both D and E belong to every y-triple and therefore have sizes at least t, hence strictly greater than t.

Each of the four tiles larger than t occurs alone in some y-section. Its left coordinate is therefore divisible by p. But in x the intervals of D and E and the union of the three intervals of A,B,C partition [0,L] into three consecutive blocks. All start at multiples of p, since the leftmost interval of the triple belongs to a tile larger than t. At least one of D,E is not the final block, so both its endpoints are multiples of p, a contradiction.

All cases are excluded. This proves the theorem.
