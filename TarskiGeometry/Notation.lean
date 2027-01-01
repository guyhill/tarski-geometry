import Mathlib.Data.Set.Basic

/-
SST 1.1 (Primitive relations)

Tarski's axioms involve two primitive relations between points:

Congruence     Dabcd
Betweenness    Babc

Informally, congruence means that line segments ab and cd have the same length, while
betweenness means that b is on line segment ac. Both relations are allowed to be degenerate.
Hence, we also speak of the "line segment" aa; we also say that a and b themselves are
"between" a and b, and a point b can be "between" points a and a.

Note that, contrary to most other texts on geometry, points are denoted by lowercase letters.
-/
class Relations(P: Type u) where
  cong: P → P → P → P → Prop
  btwn: P → P → P → Prop

open Relations
/-
SST 1.1 (Infix notation for congruence)
Although congruence is a four-way relation, it is customary to write it using infix notation:

ab ≡ cd,

by which we mean the same as Dabcd. Now, Lean does not appear to permit infix notation
with multiple operands in front of the operator, so we must define it as a binary
congruence operation on pairs of points. We use a type class here, as we will also
be defining congruence of other collections of points later on.

With this notation we can write congruence in the code as

(a, b) ≡ (c, d),

which is as close to the original notation as we are going to get in Lean.


SST Definition 2.6 (definition of line segments)
This notation also allows us to write

l ≡ m,

where l and m are line segments. However, contrary to the books, we define
line segments here as ordered pairs of points rather than unordered ones.

TODO: define congruence of unordered pairs separately.
-/
class CongBinary (Points: Type u) where
  cong_binary : Points → Points → Prop

infix:50 " ≡ " => CongBinary.cong_binary

abbrev LineSegment (P : Type u) : Type u := P × P

def cong_linesegments {P: Type u} [Relations P] (a b : LineSegment P): Prop :=
  Relations.cong a.1 a.2 b.1 b.2

instance {P: Type u} [Relations P]: CongBinary (LineSegment P) where
  cong_binary := cong_linesegments

/-
SST Definition 4.4 (Congruence of polygons with n vertices)

(a₁...aₙ) ≡ (b₁...bₙ): ↔ ∀ i, j ∈ ℕ, 1 ≤ i < j ≤ n, aᵢaⱼ ≡ bᵢbⱼ
-/
abbrev Polygon (P: Type u) (n : Nat) : Type u := Vector P n
abbrev Points (P: Type u) (n : Nat) : Type u := Vector P n

def cong_polygons{P: Type u} [Relations P] {n : Nat} (a b : Polygon P n): Prop :=
  ∀ i j : Fin n, i < j → (a[i], a[j]) ≡ (b[i], b[j])

instance{P: Type u} [Relations P] {n : Nat} : CongBinary (Polygon P n) where
  cong_binary := cong_polygons

/-
Theorem: for line segments both congruence notations are equivalent
-/
theorem cong_polygons_consistent{P: Type u} [Relations P] {a b c d : P}:
  #v[a, b] ≡ #v[c, d] ↔ (a, b) ≡ (c, d) := by

  constructor
  · intro h
    exact h 0 1 (by omega)
  · intro h1 i j h2
    have h3 : i = 0 := by omega
    have h4 : j = 1 := by omega
    rw [h3, h4]
    exact h1

/-
SST Definition 3.8 (generalized betweenness of n ≥ 3 points)

Bₙa₁a₂...aₙ : ↔ ∧ (1 ≤ i < j < k ≤ n) Baᵢaⱼaₖ

Implemented as

Bₙa₁a₂...aₙ : ↔ ∀ i, j, k ∈ ℕ (1 ≤ i < j < k ≤ n → BaᵢBaⱼBaₖ)

because Lean does not (according to ChatGPT) have a standard syntax for the general conjunction
∧ (1 ≤ i < j < k ≤ n), and I didn't want to go to the hassle of defining my own.
-/
def btwn_gen {P : Type u}[Relations P](n : Int) (a : Int → P) : Prop :=
  ∀ i j k: Int, (1 ≤ i ∧ i < j ∧ j < k ∧ k ≤ n) → btwn (a i) (a j) (a k)

/-
SST Definition 4.10 (definition of collinearity)
Col abc :↔ Babc ∨ Bbca ∨ Bcab
-/
def Col {P: Type u} [Relations P] (a b c : P): Prop :=
  btwn a b c ∨ btwn b c a ∨ btwn c a b

/-
SST Definition 2.10: (Outer five-segment configuration)
OFS (a  b  c  d ) : ↔ Babc ∧ Ba'b'c' ∧ ab ≡ a'b' ∧ bc ≡ b'c' ∧ ad ≡ a'd' ∧ bd ≡ b'd'
    (a' b' c' d')

Note: SST calls this AFS for Äussere Fünf-Strecken Konfiguration, but we will be using the
English abbreviation exclusively.
-/
def OFS {P: Type u}[Relations P] (a b c d  a' b' c' d' : P): Prop :=
  btwn a b c ∧ btwn a' b' c' ∧ (a, b) ≡ (a', b') ∧ (b, c) ≡ (b', c') ∧ (a, d) ≡ (a', d') ∧ (b, d) ≡ (b', d')

/-
SST Definition 4.1: (Inner five-segment configuration)
IFS (a  b  c  d ) : ↔ Babc ∧ Ba'b'c' ∧ ac ≡ a'c' ∧ bc ≡ b'c' ∧ ad ≡ a'd' ∧ cd ≡ c'd'
    (a' b' c' d')
-/
def IFS {P: Type u}[Relations P] (a b c d  a' b' c' d' : P) :=
  btwn a b c ∧ btwn a' b' c' ∧ (a, c) ≡ (a', c') ∧ (b, c) ≡ (b', c') ∧ (a, d) ≡ (a', d') ∧ (c, d) ≡ (c', d')

/-
SST Definition 4.15 (Five segment configuration)
FS (a  b  c  d ) :↔ Col a b c ∧ (abc) ≡ (a'b'c') ∧ ad ≡ a'd' ∧ bd ≡ b'd'
   (a' b' c' d')
-/
def FS {P: Type u}[Relations P] (a b c d  a' b' c' d' : P) :=
  Col a b c ∧ #v[a, b, c] ≡ #v[a', b', c'] ∧ (a, d) ≡ (a', d') ∧ (b, d) ≡ (b', d')

/-
SST Definition 5.4 (ordering of line segments)

ab ≤ cd :↔ ∃y [Bcyd ∧ ab ≡ cy]
ab ≥ cd :↔ cd ≤ ab
-/
def le_inner {P: Type u}[Relations P] (a b c d : P) : Prop :=
  ∃y : P, btwn c y d ∧ (a, b) ≡ (c, y)

def le_line_segment_inner {P: Type u}[Relations P] (a b : LineSegment P) : Prop :=
  le_inner a.1 a.2 b.1 b.2

instance {P: Type u} [Relations P]: LE (LineSegment P) where
  le := le_line_segment_inner

/-
SST Definition 6.1 (same side relation)
a ≅p b : ↔ a ≠ p ∧ b ≠ p ∧ [Bpab ∨ Bpba]
-/
def same_side {P: Type u} [Relations P] (p a b : P) : Prop :=
  a ≠ p ∧ b ≠ p ∧ (btwn p a b ∨ btwn p b a)

/-
SST Definition 6.8a (rays as sets of points)
H(pa) := {x | x ≅p a}

In the code we will use Ray rather than H (which stands for "Halbgerade" or half line)
-/
def Ray {P: Type u} [Relations P] (p a : P) : Set P :=
  {x | same_side p x a}

/-
SST Definition 6.8b (criterion for when a set is a ray)
Hl K :↔ ∃p ∃a [a ≠ p ∧ K = H(pa)]

In the code we will use "is", followed by the name of the definition of the type of
set in question, for this type of criterion.
-/
def isRay {P: Type u} [Relations P] (S : Set P) : Prop :=
  ∃ p a : P, a ≠ p ∧ S = Ray p a

/-
SST Definition 6.14a (lines as sets of points)
L(pq) := {x | Col pqx}   (for p ≠ q)

In the code we will use Line rather than L.

TODO: Note that currently, Line is defined for p = q as well. This does not really break
anything, except that Line p p is the entire space, as ∀x Col ppx. Should we change
the definition in such a way that p = q results in error?
-/
def Line {P: Type u} [Relations P] (p q : P) : Set P :=
  {x | Col p q x}

/-
SST Definition 6.14b (criterion for when a set is a line)
Ln A :↔ ∃p ∃q [p ≠ q ∧ A = L(pq)]
-/
def isLine {P: Type u} [Relations P] (S : Set P) : Prop :=
  ∃ p q : P, p ≠ q ∧ S = Line p q

/-
SST Definition 6.22 (intersection point between two lines)
AB Is x : ↔ Ln A ∧ Ln B ∧ A ≠ B ∧ x ∈ A ∧ x ∈ B
-/
def isIntersection {P: Type u} [Relations P] (A B : Set P) (x : P) : Prop :=
  isLine A ∧ isLine B ∧ A ≠ B ∧ x ∈ A ∧ x ∈ B

/-
SST Definition 6.27 (collinearity of n points)
Col a₁...aₙ: ↔ ∃ A [Ln A ∧ (∀ i : ℕ, aᵢ ∈ A)]
-/
def Col_n {P: Type u} {n : Nat} [Relations P] (a : Points P n) : Prop :=
  ∃ A : Set P, isLine A ∧ (∀ i : Fin n, a[i] ∈ A)
