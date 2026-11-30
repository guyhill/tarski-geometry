import Mathlib.Basic.ExistsUnique
import TarskiGeometry.Axioms

open Axioms

/-
SST Theorem 2.1: (Reflexivity of congruence)
ab ≡ ab
-/
theorem cong_rfl {P: Type u} [Axioms P] (a b : P) : cong a b  a b := by
  apply cong_euclidean b a  a b  a b
  constructor
  · exact cong_reversed b a
  · exact cong_reversed b a


/-
SST Theorem 2.2: (Symmetry of congruence)
ab ≡ cd → cd ≡ ab
-/
theorem cong_symm {P: Type u} [Axioms P] (a b c d : P): cong a b  c d → cong c d  a b := by
  intro h
  apply cong_euclidean a b  c d  a b
  constructor
  · exact h
  · exact cong_rfl a b

/-
SST Theorem 2.3: (Transitivity of congruence)
ab ≡ cd ∧ cd ≡ ef → ab ≡ ef
-/
theorem cong_trans {P: Type u} [Axioms P] (a b c d e f : P): cong a b  c d ∧ cong c d  e f → cong a b  e f := by
  intro h
  apply cong_euclidean c d  a b  e f
  constructor
  · apply cong_symm
    exact h.left
  · exact h.right

/-
SST Theorem 2.4:
ab ≡ cd → ba ≡ cd
-/
theorem cong_comm_left  {P: Type u} [Axioms P] (a b c d: P): cong a b  c d → cong b a  c d := by
  intro h
  apply cong_trans b a  a b  c d
  constructor
  · exact cong_reversed b a
  · exact h

/-
SST Theorem 2.5:
ab ≡ cd → ab ≡ dc
-/
theorem cong_comm_right  {P: Type u} [Axioms P] (a b c d: P): cong a b  c d → cong a b  d c  := by
  intro h
  apply cong_trans a b  c d  d c
  constructor
  · exact h
  · exact cong_reversed c d

/-
Extra theorem:
ab ≡ cd → ba ≡ dc

This one is not in SST but added here for convenience. It follows trivially from combining
cong_comm_left and cong_comm_right
-/
theorem cong_comm_leftright {P: Type u} [Axioms P] (a b c d: P): cong a b  c d → cong b a  d c := by
  intro h
  apply cong_comm_left a b  d c
  apply cong_comm_right a b  c d
  exact h

/-
SST Theorem 2.8: (Congruence of null segments): aa ≡ bb
-/
theorem null_segments {P: Type u} [Axioms P] (a b : P) : cong a a  b b := by
  have h : ∃ x, btwn b a x ∧ cong a x  b b := segment_cons a b b b
  obtain ⟨x, hx⟩ := h
  obtain ⟨h1, h2⟩ := hx
  have h3 : cong a x  b b → a = x := cong_ident a x b
  have h4 : a = x := h3 h2
  rw [← h4] at h2
  exact h2

/-
SST Theorem 2.11: (Combining adjacent, collinear segments):
Babc ∧ Ba'b'c' ∧ ab ≡ a'b' ∧ bc ≡ b'c' → ac ≡ a'c'
-/
theorem combine_segments {P: Type u} [Axioms P] (a b c a' b' c' : P) :
  btwn a b c ∧ btwn a' b' c' ∧ cong a b  a' b' ∧ cong b c  b' c' → cong a c  a' c' := by
  rintro ⟨h1, h2, h3, h4⟩
  by_cases hx: a = b
  · have hx': a' = b' := by
      apply cong_ident a' b' a
      apply cong_symm
      rw [← hx] at h3
      exact h3
    rw [hx, hx']
    exact h4
  · apply cong_comm_leftright c a  c' a'
    apply five_segment a b c a  a' b' c' a'
    repeat' constructor
    · exact hx
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    . exact null_segments a a'
    · apply cong_comm_leftright a b  a' b'
      exact h3

/-
SST Theorem 2.12: (segment construction is unique):
q ≠ a → ∃!x (Bqax ∧ ax ≡ bc)
-/
theorem segment_cons_unique {P: Type u} [Axioms P] (a b c q : P) :
  q ≠ a → ∃! x : P, btwn q a x ∧ cong a x  b c := by
  intro h
  obtain ⟨x, hx⟩ := segment_cons a b c q
  refine ⟨x, hx, ?_⟩
  intro x' hx'

  have h1 : cong a x' a x := by
    apply cong_euclidean b c a x' a x
    constructor
    · apply cong_symm a x' b c
      exact hx'.right
    · apply cong_symm a x b c
      exact hx.right

  have h2 : cong q x' q x := by
    apply combine_segments q a x' q a x
    repeat' constructor
    · exact hx'.left
    · exact hx.left
    · exact cong_rfl q a
    · exact h1

  apply cong_ident x' x x
  apply cong_comm_left
  apply five_segment q a x x' q a x x
  repeat' constructor
  · exact h
  · exact hx.left
  · exact hx.left
  · exact cong_rfl q a
  · exact cong_rfl a x
  · exact h2
  · exact h1
