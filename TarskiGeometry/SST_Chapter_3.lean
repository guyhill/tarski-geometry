import Mathlib.Tactic.Contrapose
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Basic

import TarskiGeometry.Axioms
import TarskiGeometry.SST_Chapter_2

open Axioms

/-
SST Theorem 3.1 (betweenness when the right side is degenerate)
Babb
-/
theorem btwn_degen_right {P : Type u}[Axioms P] (a b : P) : btwn a b b := by
  obtain ⟨x, hx⟩ := segment_cons b b b a

  have h1 : b = x := by
    apply cong_ident b x b
    exact hx.right

  rw(occs := .pos [2])[h1]
  exact hx.left

/-
SST Theorem 3.2 (symmetry of betweenness)
Babc → Bcba
-/
theorem btwn_reverse {P: Type u}[Axioms P] (a b c : P) : btwn a b c → btwn c b a := by
  intro h
  have h1 := pasch a b c b c
  have h2 : btwn a b c ∧ btwn b c c := by
    constructor
    · exact h
    · exact btwn_degen_right b c
  have h3 := h1 h2
  obtain ⟨x, hx⟩ := h3
  have h4 : b = x := btwn_ident b x  hx.left
  rw[h4]
  exact hx.right


/-
SST Theorem 3.3 (betweenness when the left side is degenerate)
Baab
-/
theorem btwn_degen_left {P: Type u}[Axioms P] (a b : P) : btwn a a b := by
  apply btwn_reverse
  exact btwn_degen_right b a

/-
SST Theorem 3.4
Babc ∧ Bbac → a = b
-/
theorem btwn_point_ident {P : Type u}[Axioms P] (a b c : P) : btwn a b c ∧ btwn b a c → a = b := by
  intro h
  obtain ⟨x, hx⟩ := pasch a b c b a  h
  have h1 := btwn_ident a x hx.right
  have h2 := btwn_ident b x hx.left
  rw[← h2] at h1
  exact h1

/-
SST Theorem 3.5(i)
Babd ∧ Bbcd → Babc
-/
theorem btwn_fourpoints_1a {P : Type u}[Axioms P] (a b c d : P) : btwn a b d ∧ btwn b c d → btwn a b c := by
  intro h
  obtain ⟨x, hx⟩ := pasch a b d b c  h
  have h1 := btwn_ident b x hx.left
  rw[h1]
  apply btwn_reverse
  exact hx.right

/-
SST Theorem 3.6(i)
Babc ∧ Bacd → Bbcd
-/
theorem btwn_fourpoints_2a {P : Type u}[Axioms P] (a b c d : P) : btwn a b c ∧ btwn a c d → btwn b c d := by
  rintro ⟨ha, hb⟩
  have h1 := btwn_reverse a b c ha
  have h2 := btwn_reverse a c d hb
  have h3 := And.intro h2 h1
  have h4 := btwn_fourpoints_1a d c b a h3
  apply btwn_reverse
  exact h4

/-
SST Theorem 3.7(i)
Babc ∧ Bbcd ∧ b ≠ c → Bacd
-/
theorem btwn_fourpoints_3a {P : Type u}[Axioms P] (a b c d : P) : btwn a b c ∧ btwn b c d ∧ b ≠ c → btwn a c d := by
  rintro ⟨ha, hb, hc⟩
  obtain ⟨y, hy⟩ := segment_cons c c d a
  have h1 : btwn b c y := by
    apply btwn_fourpoints_2a a b c y
    constructor
    · exact ha
    · exact hy.left

  have h2: y = d := by
    -- Fully spelled out here. Hopefully it's enough documentation for when I need a uniqueness proof again
    -- This took me a considerable amount of time to figure out.
    have h_1 : btwn b c y ∧ cong c y c d := And.intro h1 hy.right
    have h_2 : btwn b c d ∧ cong c d c d := And.intro hb (cong_rfl c d)
    have h_3 : ∃! x, btwn b c x ∧ cong c x c d := segment_cons_unique c c d b hc
    exact h_3.unique h_1 h_2

  rw[<- h2]
  exact hy.left

/- SST Theorem 3.5(ii)
Babd ∧ Bbcd →  Bacd
-/
theorem btwn_fourpoints_1b {P : Type u}[Axioms P] (a b c d : P) : btwn a b d ∧ btwn b c d → btwn a c d := by
  intro h
  by_cases h1 : b = c
  · rw[← h1]
    exact h.left
  · have h2 := btwn_fourpoints_1a a b c d  h
    have h3 := And.intro h2 (And.intro h.right h1)
    have h4 := btwn_fourpoints_3a a b c d h3
    exact h4

/-
SST Theorem 3.6(ii)
Babc ∧ Bacd → Babd
-/
theorem btwn_fourpoints_2b {P : Type u}[Axioms P] (a b c d : P) : btwn a b c ∧ btwn a c d → btwn a b d := by
  rintro ⟨ha, hb⟩
  have h1 := btwn_reverse a b c ha
  have h2 := btwn_reverse a c d hb
  have h3 := And.intro h2 h1
  have h4 := btwn_fourpoints_1b d c b a h3
  apply btwn_reverse
  exact h4

/-
SST Theorem 3.7(ii)
Babc ∧ Bbcd ∧ b ≠ c → Babd
-/
theorem btwn_fourpoints_3b {P : Type u}[Axioms P] (a b c d : P) : btwn a b c ∧ btwn b c d ∧ b ≠ c → btwn a b d := by
  rintro ⟨ha, hb, hc⟩
  have h1 := btwn_reverse a b c ha
  have h2 := btwn_reverse b c d hb
  have h3 := And.intro h2 (And.intro h1 (Ne.symm hc))
  have h4 := btwn_fourpoints_3a d c b a h3
  apply btwn_reverse
  exact h4

/-
SST Definition 3.8 (generalized betweenness of n ≥ 3 points)

Bₙa₁a₂...aₙ : ↔ ∧ (1 ≤ i < j < k ≤ n) Baᵢaⱼaₖ

Implemented as

Bₙa₁a₂...aₙ : ↔ ∀ i, j, k ∈ ℕ (1 ≤ i < j < k ≤ n → BaᵢBaⱼBaₖ)

because Lean does not (according to ChatGPT) have a standard syntax for the general conjunction
∧ (1 ≤ i < j < k ≤ n), and I didn't want to go to the hassle of defining my own.
-/
def btwn_gen {P : Type u}[Axioms P](n : Int) (a : Int → P) : Prop :=
  ∀ i j k: Int, (1 ≤ i ∧ i < j ∧ j < k ∧ k ≤ n) → btwn (a i) (a j) (a k)

/-
SST Theorem 3.9:
Bₙa₁a₂...aₙ → Bₙaₙaₙ₋₁...a₁

Personal note: proving this in Lean turned out to be very hard. This is way more advanced than other theorems
I have been doing up to now. While the proof itself is entirely straightforward, and the informal statement
of this theorem is even more so ("if points A, B, C, ..., Z are all on a line in that order, then so are points
Z, Y, X, ..., A") it took a very long time for me to find out how to

a) define a proper representation of the n-tuple (a_i) in Lean,
b) reason over an expression that is inside a function definition,
c) apply intro in order to introduce both the ∀ variables and the statement itself
d) wrangle Fin into doing what I wanted,
e) use "simp only" in cases where rw fails, and the reason why, and
f) properly apply an iff statement, in this case Fin.rev_lt_rev.

And without the (at times very dubious) help of ChatGPT I would not have managed it, as Lean's documentation
isn't nearly as accessible as I would want. Please note I only used ChatGPT as a tutor, to answer my questions
and find stuff in the Lean documentation. While it did generate code snippets as examples, I did not use any
of those directly in the code. All code you see here is mine.
-/
def reverse (n : Int) (i : Int) : Int :=
  (n + 1) - i

lemma reverse_invol(n : Int) :
  (reverse n) ∘ (reverse n) = id := by
  funext i
  unfold reverse
  simp

theorem btwn_gen_reverse {P: Type u}[Axioms P](n : Int) (a: Int → P):
  n ≥ 3 ∧ btwn_gen n a → btwn_gen n (a ∘ (reverse n)) := by

  rintro ⟨h1, h2⟩
  unfold btwn_gen at h2
  unfold btwn_gen
  intro i j k h3
  apply btwn_reverse
  simp only [Function.comp_apply]  -- use simp only here (simplify, only using the specified rule) instead of rw
                                   -- as rw only applies Function.comp_apply to the first instance of ∘ in the goal.
                                   -- Apparently, rw in this case first instantiates Function.comp_apply and then
                                   -- applies that instantiation to the goal, rather than apply Function.comp_apply
                                   -- to all instances. Reference documentation only mentions that this "may" happen
                                   -- without specifying when exactly it happens. One wonders why it happens at all,
                                   -- as this puts an additional mental burden on the user of rw.
  apply h2 (reverse n k) (reverse n j) (reverse n i)
  unfold reverse
  omega

/-
SST Theorem 3.10 (generalised betweenness for subsets of points)
If 1 ≤ l₁ < l₂ < ... < lₛ ≤ n, then Bₙa₁...aₙ → Bₛaₗ₁aₗ₂...aₗₛ

I've modeled lᵢ as a function from Int to Int, similar to how aᵢ is modeled as a function from Int to P.
Then aₗᵢ = (a ∘ l) i. Proof technique is very similar to the proof of btwn_gen_reverse
-/
theorem btwn_gen_subset {P : Type u}[Axioms P](n : Int) (a : Int → P) (s : Int) (l : Int → Int):
  3 ≤ s ∧ s ≤ n ∧ (∀ i j : Int, 1 ≤ i ∧ i < j ∧ j ≤ s ↔ 1 ≤ l i ∧ l i < l j ∧ l j ≤ n)
    → (btwn_gen n a → btwn_gen s (a ∘ l)) := by

  rintro ⟨h1, h2, h3⟩
  intro h4
  unfold btwn_gen at h4
  unfold btwn_gen
  intro i j k h5
  simp only [Function.comp_apply]
  apply h4 (l i) (l j)

  have h6 : 1 ≤ i ∧ i < j ∧ j ≤ s := by omega
  have h7 : 1 ≤ j ∧ j < k ∧ k ≤ s := by omega
  have h8 := (h3 i j).mp h6
  have h9 := (h3 j k).mp h7
  omega

/-
SST Theorem 3.11 (generalized betweenness when adding an internal point)
Bₙa₁...aₙ ∧ Baₗpaₗ₊₁ → Bₙ₊₁a₁...aₗpaₗ₊₁...aₙ    (1 ≤ l < n)

I implemented this theorem slightly differently. Rather than starting with a sequence of points a₁...aₙ and
adding a point p, I end with a sequence of points a₁...aₙ and remove the point at position l in the premise.
This means that I implemented the theorem as follows:

Bₙ₋₁a₁...aₗ₋₁aₗ₊₁...aₙ ∧ Baₗ₋₁aₗaₗ₊₁ → Bₙa₁...aₙ    (1 < l < n)

I defined the helper function remove() such that (a ∘ remove) = the sequence a, with aₗ removed.

The proof is almost completely trivial, but very tedious. The reason
the proof is so long is that you have to distinguish 7 cases, based on where the point l is with respect
to the points i < j < k in the definition of Bₙ:

1. l < i
2. l = i
3. i < l < j
4. l = j
5. j < l < k
6. l = k
7. l > k

In case l ≠ i, j, k, the proof follows immediately from the premise on Bₙ₋₁; in case l = i, j, or k,
two applications of the btwn_fourpoints_* theorems are used to combine both premises.

Note that cases 5, 6 and 7 follow from cases 1, 2 and 3, and the fact that Bₙ is invariant under reversing the order
of the points. This makes proving these cases a bit easier.
-/
def remove (l : Int) (i : Int) : Int :=
  if i < l then i
  else i + 1

lemma btwn_gen_remove_jln {P : Type u}[Axioms P](n: Int) (a : Int → P) (l : Int):
  ∀ i j k : Int, 1 ≤ i ∧ i < j ∧ j < k ∧ k ≤ n ∧ j < l ∧ l ≤ n ∧ l ≠ k →
    btwn_gen (n-1) (a ∘ (remove l)) → btwn (a i) (a j) (a k) := by

  rintro i j k ⟨hi, hij, hjk, hkn, hjl, hln, hlneqk⟩
  intro h1
  unfold btwn_gen at h1
  have hil : i < l := by omega
  have hjl : j < l := by omega
  by_cases hlk : l < k
  · have hkl : ¬ k - 1 < l := by omega
    have h2 : 1 ≤ i ∧ i < j ∧ j < k - 1 ∧ k - 1 ≤ n - 1 := by omega
    have h3 := h1 i j (k - 1) h2
    simp only [Function.comp_apply] at h3
    unfold remove at h3
    simp [hil, hjl, hkl] at h3
    exact h3
  · have hkl: k < l := by omega
    have h2 : 1 ≤ i ∧ i < j ∧ j < k ∧ k ≤ n - 1 := by omega
    have h3 := h1 i j k h2
    simp only [Function.comp_apply] at h3
    unfold remove at h3
    simp [hil, hjl, hkl] at h3
    exact h3

lemma reverse_remove_reverse (n l : Int) :
  reverse n ∘ remove (reverse n l) = remove l ∘ reverse (n - 1) := by

    funext x
    simp only [Function.comp_apply]
    unfold reverse
    unfold remove
    omega

lemma btwn_gen_remove_1lj {P : Type u}[Axioms P](n: Int) (a : Int → P) (l : Int):
  ∀ i j k : Int, 1 ≤ i ∧ i < j ∧ j < k ∧ k ≤ n ∧ 1 ≤ l ∧ l < j ∧ l ≠ i →
    btwn_gen (n-1) (a ∘ (remove l)) → btwn (a i) (a j) (a k) := by

  rintro i j k ⟨hi, hil, hlj, hjk, hkn⟩
  intro h1
  apply btwn_reverse
  change btwn ((a ∘ id) k) ((a ∘ id) j) ((a ∘ id) i)
  rw[← reverse_invol n]
  apply btwn_gen_remove_jln n (a ∘ (reverse n)) (reverse n l) (reverse n k) (reverse n j) (reverse n i)
  next =>
    unfold reverse
    omega
  next =>
    simp only[Function.comp_assoc]
    rw[reverse_remove_reverse n l]
    apply btwn_gen_reverse (n - 1) (a ∘ remove l)
    exact ⟨by omega, h1⟩

lemma btwn_gen_remove {P : Type u}[Axioms P](n: Int) (a : Int → P) (l : Int):
  ∀ i j k : Int, 1 ≤ i ∧ i < j ∧ j < k ∧ k ≤ n ∧ 1 ≤ l
    ∧ 1 ≤ l ∧ l ≤ n ∧ l ≠ i ∧ l ≠ j ∧ l ≠ k →
    btwn_gen (n-1) (a ∘ (remove l)) → btwn (a i) (a j) (a k) := by
  rintro i j k ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  by_cases l < j
  · exact btwn_gen_remove_1lj n a l i j k (by omega)
  · exact btwn_gen_remove_jln n a l i j k (by omega)

theorem btwn_gen_extra_midpoint {P: Type u}[Axioms P](n : Int) (a : Int → P) (l : Int):
  l > 1 ∧ l < n ∧ btwn_gen (n-1) (a ∘ (remove l)) ∧ btwn (a (l - 1)) (a l) (a (l + 1)) → btwn_gen n a := by
  rintro ⟨h1, h2, h3, h4⟩
  unfold btwn_gen
  rintro i j k ⟨h4_1, h4_2, h4_3, h4_4⟩

  by_cases case_neq: i ≠ l ∧ j ≠ l ∧ k ≠ l
  · rcases case_neq with ⟨case_neq_i, case_neq_j, case_neq_k⟩
    exact btwn_gen_remove n a l i j k (by omega) h3

  by_cases case_il : i = l
  · rw[case_il]
    apply btwn_fourpoints_2a (a (l - 1)) (a l) (a j) (a k)
    constructor
    · by_cases case_il1: j = l + 1
      · rw [case_il1]
        exact h4
      · apply btwn_fourpoints_2b (a (l - 1)) (a l) (a (l + 1)) (a j)
        exact ⟨h4, btwn_gen_remove n a l (l - 1) (l + 1) j (by omega) h3⟩
    · exact btwn_gen_remove n a l (l - 1) j k (by omega) h3

  by_cases case_jl : j = l
  · rw [case_jl]
    apply btwn_fourpoints_1b (a i) (a (l - 1)) (a l) (a k)
    constructor
    · by_cases case_il1 : i = l - 1
      · rw [case_il1]
        exact btwn_degen_left (a (l - 1)) (a k)
      · exact btwn_gen_remove n a l i (l - 1) k (by omega) h3
    · apply btwn_fourpoints_2b (a (l - 1)) (a l) (a (l + 1)) (a k)
      constructor
      · exact h4
      · by_cases case_il2 : l + 1 = k
        · rw [case_il2]
          exact btwn_degen_right (a (l - 1)) (a k)
        · exact btwn_gen_remove n a l (l - 1) (l + 1) k (by omega) h3

  · have case_kl : k = l := by omega
    rw [case_kl]
    apply btwn_fourpoints_1a (a i) (a j) (a (l)) (a (l + 1))
    constructor
    · exact btwn_gen_remove n a l i j (l + 1) (by omega) h3
    · by_cases case_kl1 : j = l - 1
      · rw [case_kl1]
        exact h4
      · apply btwn_fourpoints_1b (a j) (a (l - 1)) (a l) (a (l + 1))
        exact ⟨btwn_gen_remove n a l j (l - 1) (l + 1) (by omega) h3, h4⟩

/-
SST Theorem 3.12a (generalized betweenness when adding a point to the end)
Bₙa₁...aₙ ∧ Baₗaₙp → Bₙ₋ₗ₊₂aₗ...aₙp    (n ≥ 3, 1 ≤ l < n)

Like Theorem 3.11 I implemented this theorem slightly differently:
Bₙ₋₁a₁...aₙ₋₁ ∧ Baₗaₙ₋₁aₙ → Bₙ₋ₗ₊₁aₗ...aₙ    (n ≥ 4, 1 ≤ l < n - 1)

We define a helper function skip so that (a ∘ skip (l - 1)) starts at index l.
-/
def skip (n : Int) (i : Int) : Int :=
  i + n

theorem btwn_gen_extra_endpoint_a {P: Type u}[Axioms P](n : Int) (a : Int → P) (l : Int):
  n ≥ 4 ∧ 1 ≤ l ∧ l < n - 1 →
    btwn_gen (n - 1) a ∧ btwn (a l) (a (n - 1)) (a n) → btwn_gen (n - l + 1) (a ∘ skip (l - 1)) := by

  rintro ⟨h1, h2, h3⟩
  rintro ⟨h4, h5⟩
  unfold btwn_gen
  rintro i j k h6
  unfold btwn_gen at h4
  simp only [Function.comp_apply]
  unfold skip
  by_cases h7: k < n - l + 1
  · have h8 := h4 (i + (l - 1)) (j + (l - 1)) (k + (l - 1))
    apply h8
    omega
  · have h9 : k = n - l + 1 := by
      have h10 : k ≤ n - l + 1 := h6.right.right.right
      omega
    simp [h9]
    apply btwn_fourpoints_2b (a (i + (l - 1))) (a (j + (l - 1))) (a (n - 1)) (a n)
    constructor
    · by_cases j = k - 1
      · have h11 : j + (l - 1) = n - 1 := by omega
        simp [h11]
        exact btwn_degen_right (a (i + (l - 1))) (a (n - 1))
      · have h11 := h4 (i + (l - 1)) (j + (l - 1)) (n - 1)
        apply h11
        omega
    · by_cases i = 1
      · have h12: i + (l - 1) = l := by omega
        rw [h12]
        exact h5
      · apply btwn_fourpoints_2a (a l) (a (i + (l - 1))) (a (n - 1)) (a n)
        constructor
        · apply h4 l (i + (l - 1)) (n - 1)
          omega
        · exact h5

/-
SST Theorem 3.12b (generalized betweenness when adding a point to the end)
Bₙa₁...aₙ ∧ Baₗaₙp ∧ aₗ ≠ aₙ → Bₙ₊₁a₁...aₙp    (n ≥ 3, 1 ≤ l < n)

Like Theorem 3.11 and 3.12a I implemented this theorem slightly differently:
Bₙ₋₁a₁...aₙ₋₁ ∧ Baₗaₙ₋₁aₙ ∧ aₗ ≠ aₙ₋₁ → Bₙa₁...aₙ    (n ≥ 4, 1 ≤ l < n - 1)
-/
theorem btwn_gen_extra_endpoint_b  {P: Type u}[Axioms P](n : Int) (a : Int → P) (l : Int):
  n ≥ 4 ∧ 1 ≤ l ∧ l < n - 1 ∧ (a l) ≠ (a (n - 1)) →
    btwn_gen (n - 1) a ∧ btwn (a l) (a (n - 1)) (a n) → btwn_gen n a := by

  rintro ⟨h1, h2, h3, h4⟩
  rintro ⟨h5, h6⟩
  unfold btwn_gen
  rintro i j k ⟨h7, h8⟩
  unfold btwn_gen at h5
  by_cases k < n
  · apply h5
    omega
  · have h9: k = n := by omega
    rw[h9]
    have h10: btwn (a i) (a (n - 1)) (a n) := by
      by_cases h11: i = l
      · rw[h11]
        exact h6
      by_cases h12: l < i
      · apply btwn_fourpoints_2a (a l) (a i) (a (n - 1)) (a n)
        constructor
        · apply h5
          omega
        · exact h6
      -- i < l
      · apply btwn_fourpoints_3a (a i) (a l) (a (n - 1)) (a n)
        repeat' constructor
        · apply h5
          omega
        · exact h6
        · exact h4
    by_cases h11: j = n - 1
    · rw[h11]
      exact h10
    · apply btwn_fourpoints_2b (a i) (a j) (a (n - 1)) (a n)
      constructor
      · apply h5
        omega
      · exact h10

/-
SST Theorem 3.13: There's at least two different points
∃a∃b (a ≠ b)
-/
theorem two_points {P: Type u}[Axioms P] : ∃ a b : P, a ≠ b := by
  obtain ⟨a, b, c, h⟩ := (lower_dimension (P := P)) -- P := P means that the type P in the Axioms definition (left P) should
                                                   -- be the same as the P used in this theorem (right P). Lean cannot infer
                                                   -- this information (unlike in segment_cons) as lower_dimension
                                                   -- does not have any other parameters to pass (with which Lean
                                                   -- can deduce the P to use in segment_cons)
  have h1 : a = b → btwn a b c := by
    intro h'
    rw[h']
    exact btwn_degen_left b c
  have h2 : ¬(btwn a b c) → a ≠ b := mt h1
  have h3 := h2 h.left
  exact ⟨a, b, h3⟩ -- need to construct ∃ a b : P, a ≠ b from the individual components a, b and h3 : a ≠ b

/-
SST Theorem 3.14:
∃c (Babc ∧ b ≠ c)
-/
theorem extra_point_on_line {P: Type u}[Axioms P] : ∀ a b : P, ∃ c : P, btwn a b c ∧ b ≠ c := by
  intro a b
  obtain ⟨u, v, h1⟩ := (two_points (P := P))
  obtain ⟨c, h2⟩ := segment_cons b u v a
  refine ⟨c, ?_⟩
  constructor
  · exact h2.left
  · have h3 : cong b c  u v → (u ≠ v → b ≠ c) := by
      intro h4
      contrapose
      intro h5
      apply cong_ident u v b
      rw(occs := .pos [2])[h5]
      apply cong_symm
      exact h4
    apply h3 h2.right
    exact h1


/-
SST Theorem 3.17: (a line through a vertex and a side of a triangle contains a point in the interior)
Babc ∧ Ba'b'c' ∧ Bapa' → ∃q (Bpqc ∧ Bbqb')

Note: we skip theorems 3.15 and 3.16 as I don't think we need them for this project. Both are
general consequences of Tarski's geometry axioms that are quite interesting (together, they
prove that any model consists of either a single point or an infinite number of points),
but they don't appear to be necessary for creating the rest of the theory. Moreover, they need
induction to prove them, and I don't think induction is available to us right now, based on
Tarski's geometry axioms alone.
-/
theorem triangle_interior {P: Type u}[Axioms P] (a b c a' b' p : P) :
  btwn a b c ∧ btwn a' b' c ∧ btwn a p a' → ∃ q : P, btwn p q c ∧ btwn b q b' := by

  rintro ⟨h1, h2, h3⟩
  have h4 : ∃ q' : P, btwn p q' c ∧ btwn b' q' a := by
    apply pasch a c a' p b'
    constructor
    · exact h3
    · apply btwn_reverse
      exact h2
  obtain ⟨q', ⟨h5, h6⟩⟩ := h4
  have h7 : ∃ q : P, btwn q' q c ∧ btwn b q b' := by
    apply pasch b' c a q' b
    constructor
    · exact h6
    · apply btwn_reverse
      exact h1
  obtain ⟨q, ⟨h8, h9⟩⟩ := h7
  have h10 : btwn p q c := by
    apply btwn_fourpoints_1b p q' q c
    constructor
    · exact h5
    · exact h8
  exact ⟨q, h10, h9⟩
