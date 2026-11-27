import TarskiGeometry.CongruenceAxioms

open CongruenceAxioms

/-
SST Theorem 2.1: (Reflexivity of congruence). ab ≡ ab
-/
theorem cong_rfl {P: Type u} [CongruenceAxioms P] (a b : P) : cong a b  a b := by
  apply cong_euclidean b a  a b  a b
  constructor
  · exact cong_reversed b a
  · exact cong_reversed b a


/-
SST Theorem 2.2: (Symmetry of congruence).  ab ≡ cd → cd ≡ ab
-/
theorem cong_symm {P: Type u} [CongruenceAxioms P] (a b c d : P): cong a b  c d → cong c d  a b := by
  intro h
  apply cong_euclidean a b  c d  a b
  constructor
  · exact h
  · exact cong_rfl a b

/-
SST Theorem 2.3: (Transitivity of congruence). ab ≡ cd ∧ cd ≡ ef → ab ≡ ef
-/
theorem cong_trans {P: Type u} [CongruenceAxioms P] (a b c d e f : P): cong a b  c d ∧ cong c d  e f → cong a b  e f := by
  intro h
  apply cong_euclidean c d  a b  e f
  constructor
  · apply cong_symm
    exact h.left
  · exact h.right

/-
SST Theorem 2.4: ab ≡ cd → ba ≡ cd
-/
theorem cong_comm_left  {P: Type u} [CongruenceAxioms P] (a b c d: P): cong a b  c d → cong b a  c d := by
  intro h
  apply cong_trans b a  a b  c d
  constructor
  · exact cong_reversed b a
  · exact h

/-
SST Theorem 2.5: ab ≡ cd → ab ≡ dc
-/
theorem cong_comm_right  {P: Type u} [CongruenceAxioms P] (a b c d: P): cong a b  c d → cong a b  d c  := by
  intro h
  apply cong_trans a b  c d  d c
  constructor
  · exact h
  · exact cong_reversed c d
