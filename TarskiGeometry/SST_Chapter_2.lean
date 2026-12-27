import Mathlib.Basic.ExistsUnique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

import TarskiGeometry.Notation
import TarskiGeometry.Axioms

open Axioms
variable {P: Type u} [Axioms P]

/-
SST Theorem 2.1: (Reflexivity of congruence)
ab ≡ ab
-/
theorem cong_rfl (a b : P) :
  (a, b) ≡ (a, b) := by

  exact cong_euclidean ⟨cong_reversed b a, cong_reversed b a⟩

/-
SST Theorem 2.2: (Symmetry of congruence)
ab ≡ cd → cd ≡ ab
-/
theorem cong_symm {a b c d : P}:
  (a, b) ≡ (c, d) → (c, d) ≡ (a, b) := by

  intro h
  exact cong_euclidean ⟨h, cong_rfl a b⟩

/-
SST Theorem 2.3: (Transitivity of congruence)
ab ≡ cd ∧ cd ≡ ef → ab ≡ ef
-/
theorem cong_trans {a b c d e f : P}:
  (a, b) ≡ (c, d) ∧ (c, d) ≡ (e, f) → (a, b) ≡ (e, f) := by

  rintro ⟨h1, h2⟩
  exact cong_euclidean ⟨cong_symm h1, h2⟩

/-
SST Theorem 2.4:
ab ≡ cd → ba ≡ cd
-/
theorem cong_comm_left {a b c d: P}:
  (a, b) ≡ (c, d) → (b, a) ≡ (c, d) := by

  intro h
  exact cong_trans ⟨cong_reversed b a, h⟩

/-
SST Theorem 2.5:
ab ≡ cd → ab ≡ dc
-/
theorem cong_comm_right {a b c d: P}:
  (a, b) ≡ (c, d) → (a, b) ≡ (d, c)  := by

  intro h
  exact cong_trans ⟨h, cong_reversed c d⟩

/-
Extra theorem:
ab ≡ cd → ba ≡ dc

This one is not in SST but added here for convenience. It follows trivially from combining
cong_comm_left and cong_comm_right
-/
theorem cong_comm_leftright {a b c d: P}:
  (a, b) ≡ (c, d) → (b, a) ≡ (d, c) := by

  intro h
  exact cong_comm_left (cong_comm_right h)

/- SST Theorem 2.7 (congruence between line segments is an equivalence relation)
We prove each of the properties of an equivalence relation separately.

SST Theorem 2.7(i): Congruence between line segments is reflexive
-/
theorem cong_seg_rfl (a : LineSegment P):
  a ≡ a := by

  rcases a with ⟨a1, a2⟩
  exact cong_rfl a1 a2

/-
SST Theorem 2.7(ii): Congruence between line segments is symmetric
-/
theorem cong_seg_symm {a b : LineSegment P}:
  a ≡ b → b ≡ a := by

  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  exact cong_symm

/-
SST Theorem 2.7(iii): Congruence between line segments is transitive
-/
theorem cong_seg_trans {a b c : LineSegment P}:
  a ≡ b ∧ b ≡ c → a ≡ c := by

  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  rcases c with ⟨c1, c2⟩
  exact cong_trans

/-
SST Theorem 2.8: (Congruence of null segments):
aa ≡ bb
-/
theorem null_segments (a b : P) :
  (a, a) ≡ (b, b) := by

  obtain ⟨x, ⟨h1, h2⟩⟩ := segment_cons a b b b
  have h4 : a = x := cong_ident h2
  rw [← h4] at h2
  exact h2

/-
SST Theorem 2.10: (Five-segment axiom in terms of OFS)
OFS (a  b  c  d ) ∧ a ≠ b → cd ≡ c'd'
    (a' b' c' d')
-/
theorem OFS_five_segment {a b c d a' b' c' d' : P} :
  OFS a b c d a' b' c' d' ∧ a ≠ b → (c, d) ≡ (c', d') := by

  intro h
  exact five_segment (And.symm h)

/-
SST Theorem 2.11: (Combining two segments into a longer segment)
Babc ∧ Ba'b'c' ∧ ab ≡ a'b' ∧ bc ≡ b'c' → ac ≡ a'c'
-/
theorem combine_segments {a b c a' b' c' : P} :
  btwn a b c ∧ btwn a' b' c' ∧ (a, b) ≡ (a', b') ∧ (b, c) ≡ (b', c') → (a, c) ≡ (a', c') := by

  rintro ⟨h1, h2, h3, h4⟩
  have h5 : OFS a b c a a' b' c' a' :=
    ⟨h1, h2, h3, h4, null_segments a a', cong_comm_leftright h3⟩
  by_cases h6: a = b
  · have h6': a' = b' := by
      rw [h6] at h3
      exact cong_ident (cong_symm h3)
    rw[h6, h6']
    exact h4
  · apply cong_comm_leftright
    exact OFS_five_segment ⟨h5, h6⟩

/-
SST Theorem 2.12: (segment construction is unique):
q ≠ a → ∃!x (Bqax ∧ ax ≡ bc)
-/
theorem segment_cons_unique (a b c q : P) :
  q ≠ a → ∃! x : P, btwn q a x ∧ (a, x) ≡ (b, c) := by
  intro h
  obtain ⟨x, hx⟩ := segment_cons a b c q
  refine ⟨x, hx, ?_⟩
  intro x' hx'

  have h1 : (a, x') ≡ (a, x) := cong_euclidean ⟨cong_symm hx'.right, cong_symm hx.right⟩
  have h2 : (q, x') ≡ (q, x) := combine_segments ⟨hx'.left, hx.left, cong_rfl q a, h1⟩
  exact cong_ident (cong_comm_left (five_segment ⟨h, hx.left, hx.left, cong_rfl q a, cong_rfl a x, h2, h1⟩))
