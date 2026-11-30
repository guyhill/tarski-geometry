class Axioms(P : Type u) where
/-
I. Relations

Tarski's axioms involve two relations between points:

Congruence     ab ≡ cd
Betweenness    Babc

Informally, congruence means that line segments ab and cd have the same length,
while betweenness means that b is on line segment ac (possibly coinciding with a and / or c).

Note that, contrary to most other texts on geometry, points are denoted by lowercase letters.
-/

  cong: P → P → P → P → Prop

  btwn: P → P → P → Prop

/-
II. Congruence axioms

A1: ab ≡ ba                               Sometimes called reflexivity of congruence, but that is a slight
                                          misnomer, as true reflexivity of congruence reads ab ≡ ab
A2: ab ≡ pq ∧ ab ≡ rs → pq ≡ rs           This has the same structure as Euclid's common notion 1:
                                          things which are equal to the same thing are also equal to one another.
                                          It is also related to, but different from transitivity
A3: ab ≡ cc → a = b                       The identity axiom for segment congruence

Note: we will follow the convention of SST that any universal quantifiers (∀) of variables used in an axiom
are left out in comments such as this one. So, e.g., A1 should be read as ∀a ∀b (ab ≡ ba). Of course, we
will include all quantifiers in the code.
-/

  cong_reversed: ∀ a b : P, cong a b  b a

  cong_euclidean: ∀ a b  p q  r s : P, (cong a b  p q ∧ cong a b  r s) → cong p q  r s

  cong_ident: ∀ a b c : P, cong a b  c c → a = b

/-
III. Betweenness axiom

A6: Baba → a = b                          Identity of betweenness
-/

  btwn_ident: ∀ a b : P, btwn a b a → a = b

/-
IV. Geometric relations

A4: ∃x (Bqax ∧ ax ≡ bc)                   Axiom of segment construction. Informally it states that
                                          there exists a point x that is the same distance from a as
                                          b is from c, in the direction given by q.
A5: a ≠ b ∧ Babc ∧ Ba'b'c'                Five segment axiom. Informally it states that if two triangles
    ∧ ab ≡ a'b' ∧ bc ≡ b'c'               abd and a'b'd' are congruent, then points c, c' on ab and a'b'
    ∧ ad ≡ a'd' ∧ bd ≡ b'd'               that are at the same distance from b and b', respectively, are
    → cd ≡ c'd'                           also at the same distance from d.
A7: Bapc ∧ Bbqc → ∃x (Bpxb ∧ Bqxa)        Pasch's axiom. Informally it states that if line bp
                                          intersects line qc externally (i.e., the intersection point
                                          is on the line but not between q and c) and line ac internally
                                          (i.e., the intersection point is between a and c), then it
                                          must also intersect line qa internally. In other words: if bp
                                          intersects one side of triangle acq, it must also intersect a
                                          different side of that triangle.
                                          One can also interpret the axiom in terms of the line aq intersecting
                                          the triangle bpc, as the axiom stays the same when you swap bp with aq.
-/

  segment_cons: ∀ a b c q : P, ∃ x : P, btwn q a x ∧ cong a x  b c

  five_segment: ∀ a b c d a' b' c' d' : P,
    a ≠ b ∧ btwn a b c ∧ btwn a' b' c' ∧ cong a b  a' b' ∧ cong b c  b' c' ∧ cong a d  a' d' ∧ cong b d  b' d'
    → cong c d  c' d'

  pasch: ∀ a b c p q : P, btwn a p c ∧ btwn b q c → ∃ x, btwn p x b ∧ btwn q x a

/-
V. Dimensions

A8: ∃a ∃b ∃c (¬Babc ∧ ¬Bbca ∧ ¬Bcab)      Axiom of lower dimension. Informally the axiom posits that at least 3
                                          different points exist that are not on the same line, and hence that
                                          there are at least 2 dimensions. However, note that
                                          the axiom itself does not guarantee that a, b and c are different.
A9: p ≠ q ∧ ap ≡ aq ∧ bp ≡ bq ∧ cp ≡ cq   Axiom of upper dimension. Informally this axiom states that
    → Babc ∨ Bbca ∨ Bcab                  all points that are equidistant to p and q form a line.
                                          This is true in 2 dimensions, but not in 3 dimensions or more.
-/

  lower_dimension: ∃ a b c : P, ¬(btwn a b c) ∧ ¬(btwn b c a) ∧ ¬(btwn c a b)

  upper_dimension: ∀ p q a b c: P, p ≠ q ∧ cong a p  a q ∧ cong b p  b q ∧ cong c p  c q
    → btwn a b c ∨ btwn b c a ∨ btwn c a b

/-
V. Euclidean axiom

A10: Badt ∧ Bbdc ∧ a ≠ d                  I have no intuition for this one. I have been told it is equivalent to
     → ∃x ∃y (Babx ∧ Bacy ∧ Bxty)         the parallel axiom
-/

  euclid: ∀ a b c d t : P,
    btwn a d t ∧ btwn b d c ∧ a ≠ d → ∃ x y : P, btwn a b x ∧ btwn a c y ∧ btwn x t y
