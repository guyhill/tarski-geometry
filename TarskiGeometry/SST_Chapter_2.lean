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
SST definition 2.6: (definition of line segments as pairs of points)

TODO: They are ordered pairs of points now; they are defined as unordered pairs in the book
-/
def Seg (P : Type u) : Type u := P × P

def cong_seg {P : Type u} [Axioms P] (lhs rhs : Seg P) : Prop :=
  cong lhs.1 lhs.2 rhs.1 rhs.2

/-
SST 1.1: (notation of congruence)

We only introduce it here, as Lean does not appear to have a syntax for introducing a
4-way relation as an infix operator (meaning we cannot express ab ≡ cd in Lean without
first defining a line segment as containing two points a and b)
-/
infix:50 " ≡ " => cong_seg

/- SST Theorem 2.7 (congruence between line segments is an equivalence relation)
We prove each of the properties of an equivalence relation separately.

SST Theorem 2.7(i): Congruence between line segments is reflexive
-/
theorem cong_seg_rfl {P : Type u} [Axioms P] (a : Seg P): a ≡ a := by
  rcases a with ⟨a1, a2⟩
  exact cong_rfl a1 a2

/-
SST Theorem 2.7(ii): Congruence between line segments is symmetric
-/
theorem cong_seg_symm {P : Type u} [Axioms P] (a b : Seg P): a ≡ b → b ≡ a := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  exact cong_symm a1 a2  b1 b2

/-
SST Theorem 2.7(iii): Congruence between line segments is transitive
-/
theorem cong_seg_trans {P: Type u} [Axioms P] (a b c : Seg P): a ≡ b ∧ b ≡ c → a ≡ c := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  rcases c with ⟨c1, c2⟩
  exact cong_trans a1 a2  b1 b2  c1 c2

/-
SST Theorem 2.8: (Congruence of null segments):
aa ≡ bb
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
SST Definition 2.10: (Outer five-segment configuration)
OFS (a  b  c  d ) : ↔ Babc ∧ Ba'b'c' ∧ ab ≡ a'b' ∧ bc ≡ b'c' ∧ ad ≡ a'd' ∧ bd ≡ b'd'
    (a' b' c' d')

Note 1: SST calls this AFS for Äussere Fünf-Strecken Konfiguration, but we will be using the
English abbreviation exclusively.
-/
def OFS {P: Type u}[Axioms P] (a b c d  a' b' c' d' : P) :=
  btwn a b c ∧ btwn a' b' c' ∧ cong a b  a' b' ∧ cong b c  b' c' ∧ cong a d  a' d' ∧ cong b d  b' d'

/-
SST Theorem 2.10: (Five-segment axiom in terms of AFS)
OFS (a  b  c  d ) ∧ a ≠ b → cd ≡ c'd'
    (a' b' c' d')
-/
theorem OFS_five_segment {P: Type u} [Axioms P] (a b c d a' b' c' d' : P) :
  OFS a b c d a' b' c' d' ∧ a ≠ b → cong c d  c' d' := by

  rintro ⟨h1, h2⟩
  apply five_segment a b c d a' b' c' d'
  constructor
  · exact h2
  · change OFS a b c d a' b' c' d'
    exact h1

/-
SST Theorem 2.11: (Combining two segments into a longer segment)
Babc ∧ Ba'b'c' ∧ ab ≡ a'b' ∧ bc ≡ b'c' → ac ≡ a'c'
-/
theorem combine_segments {P: Type u} [Axioms P] (a b c a' b' c' : P) :
  btwn a b c ∧ btwn a' b' c' ∧ cong a b  a' b' ∧ cong b c  b' c' → cong a c  a' c' := by

  rintro ⟨h1, h2, h3, h4⟩
  have h5 : OFS a b c a a' b' c' a' := by
    unfold OFS
    exact ⟨h1, h2, h3, h4, null_segments a a', cong_comm_leftright a b a' b' h3⟩
  by_cases h6: a = b
  · have h6': a' = b' := by
      apply cong_ident a' b' a
      apply cong_symm
      rw(occs := .pos [2]) [h6]
      exact h3
    rw[h6, h6']
    exact h4
  · apply cong_comm_leftright
    apply OFS_five_segment a b c a  a' b' c' a'
    exact ⟨h5, h6⟩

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
