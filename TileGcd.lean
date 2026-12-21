module

public import TileGcd.Basic
public import TileGcd.Small
public import TileGcd.Rigid
public import TileGcd.Six
public import TileGcd.Deletion
public import TileGcd.Mod3
public import TileGcd.Five
public import TileGcd.Witness

@[expose] public section

/-! Axiom audit of the main statements. -/

#print axioms TileGcd.scale
#print axioms TileGcd.rigid
#print axioms TileGcd.rigid_zero
#print axioms TileGcd.three_nonmult
#print axioms TileGcd.five_nonmult
#print axioms TileGcd.six_nonmult
#print axioms TileGcd.delete_two
#print axioms TileGcd.delete_seven_two
#print axioms TileGcd.delete_seven_of
#print axioms TileGcd.delete_five_of_dvd
#print axioms TileGcd.card_mod_three
#print axioms TileGcd.five_nonmult_three
#print axioms TileGcd.four_nonmult_three
#print axioms TileGcd.nine_ten_of
#print axioms TileGcd.eight_nonmult_two
#print axioms TileGcd.Witness.sharp_two
#print axioms TileGcd.Witness.witness_three
#print axioms TileGcd.Witness.witness_five
#print axioms TileGcd.Witness.witness_seven
#print axioms TileGcd.Witness.witness_eleven
#print axioms TileGcd.Witness.three_deletions_change
#print axioms TileGcd.Witness.eight_deletions_change
#print axioms TileGcd.delete_five
#print axioms TileGcd.six_nonmult_sq
#print axioms TileGcd.six_nonmult_sq_modulus
#print axioms TileGcd.six_nonmult_coprime
#print axioms TileGcd.seven_nonmult_three
#print axioms TileGcd.six_nonmult_of_residue
#print axioms TileGcd.six_nonmult_rect
#print axioms TileGcd.areaMod
