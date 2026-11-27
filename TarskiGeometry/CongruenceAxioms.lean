/-
This establishes the congruence relation as a relation between four points:

ab ≡ cd

later on we will also define (as SST does) a congruence relation between tuples
of points. When we do so, we will redefine the congruence of 4 points as the
congruence of two line segments, where each line segment is a tuple of two points

To aid in readability, we will use additional whitespace between the 2nd and 3rd
point to make clear that congruence is really a relation between two groups of points.
-/
class Congruence(P: Type u) where
  cong: P → P → P → P → Prop

/-
This establishes the three Tarski axioms about congruence:

A1: ab ≡ ba                         sometimes called reflexivity of congruence, but that is a slight
                                    misnomer, as true reflexivity of congruence reads ab ≡ ab
A2: ab ≡ pq ∧ ab ≡ rs → pq ≡ rs     this has the same structure as Euclid's common notion 1:
                                    things which are equal to the same thing are also equal to one another.
                                    It is also related to, but different from transitivity
A3: ab ≡ cc → a = b                 the identity axiom for segment congruence

Note: we will follow the convention of SST that any universal quantifiers (∀) of variables used in an axiom
are left out in comments such as this one. So, e.g., A1 should be read as ∀a ∀b (ab ≡ ba). Of course, we
will include all quantifiers in the code.
-/
class CongruenceAxioms(P: Type u) extends Congruence P where
  cong_reversed: ∀ a b : P, cong a b  b a
  cong_euclidean: ∀ a b  p q  r s : P, (cong a b  p q ∧ cong a b  r s) → cong p q  r s
  cong_ident: ∀ a b c : P, cong a b  c c → a = b

namespace CongruenceAxioms
export Congruence (cong)
end CongruenceAxioms
