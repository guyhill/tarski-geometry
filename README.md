# Proving the Pythagorean theorem from Tarski's geometry axioms in Lean 4

In this project I aim to prove Pythagoras' theorem: 

a^2 + b^2 = c^2, where a, b are the legs of a right angled triangle, and c is the hypotenuse

in Lean 4. My main goal with this is to teach myself Lean, and I wanted to build something that is a bit more complex than the usual tutorial stuff for that. Of course there's many different existent proofs of the Pythagorean theorem, so the value added in validating the theorem in Lean is marginal at best.

The first choice to make is which geometry axioms to use. The classical choice would have been to use Euclid's axioms, but unfortunately they are lacking somewhat in rigour. For instance, some much-needed axioms, such as some version of the axiom of Pasch and an axiom laying out the continuity of space, are missing. Without some additional axioms to fill up the holes, even proving the first theorem in Euclid's elements (constructing an equilateral triangle) becomes impossible, as it relies crucially on two circles actually intersecting each other, for which Euclid does not give any justification whatsoever.

While many mathematicians have sought to plug the holes in Euclid's axioms, the axioms that speak most cleanly to me are Tarski's, and it is these that I am going to use here. Tarski starts out with just one type of primitive object, the point, and two relations between points. One relation being the congruence of groups of 4 points, the other being the concept of betweenness, formulated as a relation between 3 points.

Informally, congruence of 4 points a, b, c and d, denoted as ab ≡ cd, means that the line segment from a to b has the same length as the line segment from c to d. Meanwhile, betweenness of 3 points a, b and c, denoted as B abc, means that b is on the line segment from a to c.

In all there's 10 axioms and 1 axiom scheme:
- Three axioms with the basic properties of congruence;
- Two axioms with the basic properties of betweenness;
- Two axioms that establish the existence of points and congruence relations;
- Two axioms that define the number of dimensions of the system. One of them provides a lower boundary, the other provides an upper boundary. While axioms for any number of dimensions exist, we will use the ones for two dimensions;
- One axiom that establishes that geometry is Euclidean (i.e., not curved). We will not deal with non-Euclidean geometry here;
- One axiom scheme that establishes continuity. This one comes in two versions: the full version depends on set theory, while the restricted version only considers sets of points that can be described with first order logic. I have yet to encounter this axiom in my own reading of SST, so I don't know yet which version is required to prove Pythagoras.

From these humble beginnings, all of geometry can be derived. It's by no means a trivial task, and I will be using the book Matamathematische Methoden in der Geometrie by Wolfram Schwabhäuser, Wanda Smielew and Alfred Tarski from 1983 as a guide. We will frequently refer to this book as SST in the code, after the initials of the authors. As an illustration of the size of this project: the formulation of Tarski's axioms starts on page 10 of the book, whereas the Pythagorean Theorem is Theorem 15.8 on page 162.
