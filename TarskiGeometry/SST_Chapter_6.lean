import TarskiGeometry.SST_Chapter_5

open Axioms

/-
SST Theorem 6.2
a ≠ p ∧ b ≠ p ∧ c ≠ p ∧ Bapc → [Bbpc ↔ a ≅p b]
-/
theorem same_side_opp_side {P: Type u} [Axioms P] {p a b c : P}:
  a ≠ p ∧ b ≠ p ∧ c ≠ p ∧ btwn a p c → (btwn b p c ↔ same_side p a b) := by

  rintro ⟨h1, h2, h3, h4⟩
  constructor
  · intro h5
    unfold same_side
    have h6: (btwn p a b ∨ btwn p b a) :=
      btwn_fourpoints_4b ⟨h3, btwn_reverse h4, btwn_reverse h5⟩
    exact ⟨h1, h2, h6⟩
  · unfold same_side
    rintro ⟨_, _, h7⟩
    rcases h7 with h8 | h8
    · exact btwn_fourpoints_3a ⟨btwn_reverse h8, h4, h1⟩
    · exact btwn_fourpoints_2a ⟨btwn_reverse h8, h4⟩

/-
SST Theorem 6.3
a ≅p b ↔ a ≠ p ∧ b ≠ p ∧ ∃c [c ≠ p ∧ Bapc ∧ Bbpc]
-/
theorem same_side_opp_side_2 {P: Type u} [Axioms P] {p a b : P}:
  same_side p a b ↔ a ≠ p ∧ b ≠ p ∧ ∃c : P, c ≠ p ∧ btwn a p c ∧ btwn b p c := by

  constructor
  · unfold same_side
    rintro ⟨h1, h2, h3⟩
    obtain ⟨c, ⟨h4, h5⟩⟩ := extra_point_on_line a p
    have h6 : btwn b p c := by
      rcases h3 with h7 | h7
      · exact btwn_fourpoints_3a ⟨btwn_reverse h7, h4, h1⟩
      · exact btwn_fourpoints_2a ⟨btwn_reverse h7, h4⟩
    exact ⟨h1, h2, ⟨c, Ne.symm h5, h4, h6⟩⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨c, ⟨h4, h5, h6⟩⟩ := h3
    exact (same_side_opp_side ⟨h1, h2, h4, h5⟩).mp h6

/-
SST Theorem 6.4
a ≅p b ↔ Col apb ∧ ¬Bapb
-/
theorem same_side_col {P: Type u} [Axioms P] {p a b : P}:
  same_side p a b ↔ Col a p b ∧ ¬btwn a p b := by

  constructor
  · unfold same_side
    rintro ⟨h1, h2, h3⟩
    unfold Col
    constructor
    · rcases h3 with h4 | h4
      · exact Or.inr (Or.inr (btwn_reverse h4))
      · exact Or.inr (Or.inl h4)
    · by_contra
      have h4 : btwn a p a := by
        rcases h3 with h1' | h1'
        · exact btwn_fourpoints_1a ⟨this, h1'⟩
        · exact btwn_fourpoints_3b ⟨this, h1', Ne.symm h2⟩
      have h6 : a = p := btwn_ident h4
      contradiction
  · rintro ⟨h1, h2⟩
    have h3 : a ≠ p := by
      by_contra
      rw [this] at h2
      have h3 : btwn p p b := btwn_degen_left p b
      contradiction
    have h4 : b ≠ p := by
      by_contra
      rw [this] at h2
      have h3 : btwn a p p := btwn_degen_right a p
      contradiction
    unfold Col at h1
    unfold same_side
    rcases h1 with h5 | h5 | h5
    · contradiction
    · exact ⟨h3, h4, Or.inr h5⟩
    · exact ⟨h3, h4, Or.inl (btwn_reverse h5)⟩

/-
SST Theorem 6.5 (≅p is reflexive)
a ≠ p → a ≅p a
-/
theorem same_side_rfl {P: Type u}[Axioms P] {p a : P}:
  a ≠ p → same_side p a a := by

  intro h1
  unfold same_side
  have h2 : btwn p a a := btwn_degen_right p a
  exact ⟨h1, h1, Or.inl h2⟩

/-
SST Theorem 6.6 (≅p is symmetric)
a ≅p b → b ≅p a
-/
theorem same_side_symm {P: Type u}[Axioms P] {p a b : P}:
  same_side p a b → same_side p b a := by

  unfold same_side
  rintro ⟨h1, h2, h3⟩
  exact ⟨h2, h1, Or.symm h3⟩

/-
SST Theorem 6.7 (≅p is transitive)
a ≅p b ∧ b ≅p c → a ≅p c
-/
theorem same_side_trans {P: Type u}[Axioms P] {p a b c : P}:
  same_side p a b ∧ same_side p b c → same_side p a c := by

  unfold same_side
  rintro ⟨⟨h1, h2, h3⟩ , ⟨h4, h5, h6⟩⟩
  have h7 : btwn p a c ∨ btwn p c a := by
    rcases h3 with h3 | h3 <;> rcases h6 with h6 | h6
    · exact Or.inl (btwn_fourpoints_2b ⟨h3, h6⟩)
    · exact btwn_fourpoints_4c ⟨h3, h6⟩
    · exact btwn_fourpoints_4a ⟨Ne.symm h2, h3, h6⟩
    · exact Or.inr (btwn_fourpoints_2b ⟨h6, h3⟩)
  exact ⟨h1, h5, h7⟩

/-
Lemma (H(pa) is an equivalence class with respect to ≅p)

This follows very generally from the fact that ≅p is an equivalence relation,
but we prove it here directly for this special case
-/
lemma ray_equiv_class {P: Type u} [Axioms P] {p a : P}:
  ∀ b : P, b ∈ Ray p a → Ray p a = Ray p b := by

  intro b h1
  have h1 := h1.out -- or simp only [Ray, Set.mem_ofPred_eq] at h1
  ext x
  constructor
  · intro h2
    have h2 := h2.out
    simp only [Ray, Set.mem_ofPred_eq] -- surely there's a better way
    exact same_side_trans ⟨h2, same_side_symm h1⟩
  · intro h2
    have h2 := h2.out
    simp only [Ray, Set.mem_ofPred_eq]
    exact same_side_trans ⟨h2, h1⟩

/-
SST Theorem 6.11 (uniqueness of a segment of a ray that is congruent with a given line segment)
r ≠ a ∧ b ≠ c → ∃!x [x ≅a r ∧ ax ≡ bc]
-/
theorem ray_cong_cons {P: Type u} [Axioms P] {a r b c : P}:
  r ≠ a ∧ b ≠ c → ∃! x : P, same_side a x r ∧ (a, x) ≡ (b, c) := by

  rintro ⟨h1, h2⟩
  obtain ⟨q, ⟨⟨h3, h4⟩, h5⟩⟩ := segment_cons_unique a r a r h1
  have h6 : q ≠ a := by
    by_contra
    rw [this] at h4
    have h1': r = a := cong_ident (cong_symm h4)
    contradiction
  obtain ⟨x, ⟨⟨h7, h8⟩, h9⟩⟩ := segment_cons_unique a b c q h6
  have h10 : x ≠ a := by
    by_contra
    rw [this] at h8
    have h1': b = c := cong_ident (cong_symm h8)
    contradiction
  have h11 : btwn a x r ∨ btwn a r x := btwn_fourpoints_4b ⟨h6, h7, btwn_reverse h3⟩
  have h12 : same_side a x r ∧ (a, x) ≡ (b, c) := ⟨⟨h10, h1, h11⟩, h8⟩

  refine ⟨x, h12, ?_⟩
  unfold same_side
  rintro x' ⟨⟨h13, h14, h15⟩, h16⟩
  have h17 : btwn a x x' ∨ btwn a x' x := by
    rcases h11 with h11 | h11 <;> rcases h15 with h15 | h15
    · exact btwn_fourpoints_4c ⟨h11, h15⟩
    · exact Or.inl (btwn_fourpoints_2b ⟨h11, h15⟩)
    · exact Or.inr (btwn_fourpoints_2b ⟨h15, h11⟩)
    · exact btwn_fourpoints_4a ⟨Ne.symm h14, h11, h15⟩
  have h18 : btwn q a x' := by
    rcases h17 with h17 | h17
    · exact btwn_fourpoints_3b ⟨h7, h17, Ne.symm h10⟩
    · exact btwn_fourpoints_1a ⟨h7, h17⟩
  have h19 : btwn q a x' ∧ (a, x') ≡ (b, c) := ⟨h18, h16⟩
  apply h9 x'
  exact h19

/-
SST Theorem 6.13
a ≅p b → [pa ≤ pb ↔ Bpab]
-/
theorem ray_le_closer {P: Type u} [Axioms P] {p a b: P} :
  same_side p a b → ((p, a) ≤ (p, b) ↔ btwn p a b) := by

  intro h1
  constructor
  · intro h2
    obtain ⟨y, ⟨h3, h4⟩⟩ := h2
    have h5 : same_side p a b ∧ (p, a) ≡ (p, a) := ⟨h1, cong_rfl p a⟩
    have h6 : y ≠ p := by
      by_contra
      rw [this] at h4
      have h1': p = a := cong_ident h4
      have h2': p ≠ a := Ne.symm h1.left
      contradiction
    have h7 : same_side p y b ∧ (p, y) ≡ (p, a) :=
      ⟨⟨h6, h1.right.left, Or.inl h3⟩, cong_symm h4⟩
    have h8 : ∃! y : P, same_side p y b ∧ (p, y) ≡ (p, a) := ray_cong_cons ⟨h1.right.left, Ne.symm h1.left ⟩
    have h9 : a = y := h8.unique h5 h7
    rw [h9]
    exact h3
  · intro h2
    exact ⟨a, h2, cong_rfl p a⟩

/-
SST Theorem 6.15
p ≠ q ∧ p ≠ r ∧ Bqpr → L(pq) = H(pq) ∪ {p} ∪ H(pr)

The line defined by p and q consists of two rays in opposite directions,
plus the point between those two rays.
-/
theorem line_rays {P: Type u} [Axioms P] {p q r : P}:
  p ≠ q ∧ p ≠ r ∧ btwn q p r → Line p q = Ray p q ∪ {p} ∪ Ray p r := by

  rintro ⟨h1, h2, h3⟩
  ext x
  constructor
  · intro h4
    have h4 := h4.out
    by_cases h5 : x = p
    · left
      right
      exact h5
    · unfold Col at h4
      rw [←or_assoc] at h4
      rcases h4 with h4 | h4
      · left
        left
        simp only [Ray, Set.mem_ofPred_eq]
        unfold same_side
        have h6 : btwn p x q ∨ btwn p q x := by
          rcases h4 with h4 | h4
          · right
            exact h4
          · left
            exact btwn_reverse h4
        exact ⟨h5, Ne.symm h1, h6⟩
      · right
        simp only [Ray, Set.mem_ofPred_eq]
        unfold same_side
        apply btwn_reverse at h4
        have h6 : btwn p x r ∨ btwn p r x := btwn_fourpoints_4b ⟨Ne.symm h1, h4, h3⟩
        exact ⟨h5, Ne.symm h2, h6⟩
  · intro h4
    simp only [Line, Set.mem_ofPred_eq]
    simp only [Set.mem_union] at h4
    rcases h4 with (h4 | h4) | h4
    · have h4 := h4.out
      unfold same_side at h4
      rcases h4.right.right with h5 | h5
      · exact Or.inr (Or.inl (btwn_reverse h5))
      · exact or_assoc.mp (Or.inl (Or.inl h5))
    · have h5 : x = p := by
        exact h4
      rw [h5]
      right
      left
      exact btwn_degen_right q p
    · have h4 := h4.out
      unfold same_side at h4
      have h6 : btwn x p q := by
        apply btwn_reverse
        rcases h4.right.right with h5 | h5
        · exact btwn_fourpoints_1a ⟨h3, h5⟩
        · exact btwn_fourpoints_3b ⟨h3, h5, h2⟩
      exact Or.inr (Or.inr h6)

/-
SST Theorem 6.16
p ≠ q ∧ s ≠ p ∧ s ∈ L(pq) → L(pq) = L(ps)
-/
theorem line_other_point {P: Type u} [Axioms P] {p q s : P}:
  p ≠ q ∧ s ≠ p ∧ s ∈ Line p q → Line p q = Line p s := by

  rintro ⟨h1, h2, h3⟩
  have ⟨r, ⟨h4, h5⟩⟩ := extra_point_on_line q p
  have h6 : Line p q = Ray p q ∪ {p} ∪ Ray p r := line_rays ⟨h1, h5, h4⟩
  rw [h6] at h3
  simp only [Set.mem_union] at h3
  rcases h3 with (h3 | h3) | h3
  · have h8 := ray_equiv_class s h3
    have h9 : btwn s p r := by
      have h3 := h3.out
      unfold same_side at h3
      rcases h3.right.right with h1' | h1'
      · exact btwn_fourpoints_2a ⟨btwn_reverse h1', h4⟩
      · exact btwn_fourpoints_3a ⟨btwn_reverse h1', h4, Ne.symm h1⟩
    have h10 : Line p s = Ray p s ∪ {p} ∪ Ray p r := line_rays ⟨Ne.symm h2, h5, h9⟩
    rw [←h8] at h10
    rw [h6, h10]
  · contradiction
  · have h8 := ray_equiv_class s h3
    have h9 : btwn s p q := by
      have h3 := h3.out
      unfold same_side at h3
      rcases h3.right.right with h1' | h1'
      · exact btwn_reverse (btwn_fourpoints_1a ⟨h4, h1'⟩)
      · exact btwn_reverse (btwn_fourpoints_3b ⟨h4, h1', h5⟩)
    have h10 : Line p s = Ray p s ∪ {p} ∪ Ray p q := line_rays ⟨Ne.symm h2, h1, h9⟩
    rw [h6, h10, ←h8]
    have h11 : Ray p q ∪ {p} ∪ Ray p r = Ray p r ∪ {p} ∪ Ray p q := by
      -- my first calc proof. Can probably be done much more cleanly than this
      calc
        Ray p q ∪ {p} ∪ Ray p r = Ray p r ∪ (Ray p q ∪ {p}) := by rw [Set.union_comm]
                               _ = Ray p r ∪ ({p} ∪ Ray p q) := by rw [Set.union_comm (Ray p q) ({p})]
                               _ = Ray p r ∪ {p} ∪ Ray p q := by rw [Set.union_assoc]
    rw [h11]

/-
SST Theorem 6.17
p ≠ q → p ∈ L(pq) ∧ q ∈ L(pq) ∧ L(pq) = L(qp)
-/
theorem line_symm {P: Type u} [Axioms P] {p q : P} :
  p ≠ q → Line p q = Line q p := by

  intro h1
  unfold Line
  ext x
  simp only [Set.mem_ofPred_eq]
  exact ⟨col_swap_ab, col_swap_ab⟩

theorem line_has_point_one {P: Type u} [Axioms P] {p q : P} :
  p ≠ q → p ∈ Line p q := by

  intro h1
  simp only [Line, Set.mem_ofPred_eq]
  apply col_swap_bc
  exact col_degen_left p q

theorem line_has_point_two {P: Type u} [Axioms P] {p q : P} :
  p ≠ q → q ∈ Line p q := by

  intro h1
  rw [line_symm h1]
  exact line_has_point_one (Ne.symm h1)

/-
SST Theorem 6.18
Ln A ∧ a ≠ b ∧ a ∈ A ∧ b ∈ A → A = L(ab)
-/
theorem line_determined_by_two_points {P: Type u} [Axioms P] {A : Set P} {a b : P}:
  isLine A ∧ a ≠ b ∧ a ∈ A ∧ b ∈ A → A = Line a b := by

  rintro ⟨h1, h2, h3, h4⟩
  obtain ⟨p, q, ⟨h5, h6⟩⟩ := h1
  by_cases h7 : a = p
  · have h8 : Line p q = Line a b := by
      rw [h7]
      have h1': b ≠ p := by
        rw [←h7]
        exact Ne.symm h2
      have h2': b ∈ Line p q := by
        rw[←h6]
        exact h4
      exact line_other_point ⟨h5, h1', h2'⟩
    rw [←h8]
    exact h6
  · have h8 : Line p q = Line a p := by
      have h1': a ∈ Line p q := by
        rw [←h6]
        exact h3
      have h2': Line p q = Line p a := line_other_point ⟨h5, h7, h1'⟩
      have h3': Line a p = Line p a := line_symm h7
      rw [h2', h3']
    by_cases h9 : b = p
    · rw [h6, h8, h9]
    · have h10 : Line a p = Line a b := by
        have h1': b ∈ Line a p := by
          rw [←h8, ←h6]
          exact h4
        exact line_other_point ⟨h7, Ne.symm h2, h1'⟩
      rw [←h10, ←h8]
      exact h6

/-
SST Theorem 6.19 (for every pair of distinct points there is exactly one
                  straight line going through both points)
a ≠ b → ∃! A, Ln A ∧ a ∈ A ∧ b ∈ A

This theorem is one of the first theorems (if not THE first) in this project
that is taught in highschool geometry class (as an axiom). I really enjoy
having proved this result from Tarski's axioms in Lean.

It is equivalent to Hilbert's axioms I.1 and I.2 and Euclid's
postulates 1 and 2 (if, in the latter, drawing a line through the points
is taken to mean that the line exists and only one such line exists).
-/
theorem unique_line_two_points {P: Type u} [Axioms P] {a b : P} :
  a ≠ b → ∃! A : Set P, isLine A ∧ a ∈ A ∧ b ∈ A := by

  -- prove existence
  intro h1
  let A : Set P := Line a b
  have h2 : isLine A := by
    unfold isLine
    use (discharger := skip) a, b
    have h1': A = Line a b := by
      subst A
      rfl
    exact ⟨h1, h1'⟩
  have h3: a ∈ A := line_has_point_one h1
  have h4: b ∈ A := line_has_point_two h1
  have h5: isLine A ∧ a ∈ A ∧ b ∈ A := ⟨h2, h3, h4⟩
  refine ⟨A, h5, ?_⟩

  -- prove uniqueness
  rintro B ⟨h6, h7, h8⟩
  have h9 : B = Line a b := line_determined_by_two_points ⟨h6, h1, h7, h8⟩
  subst A B
  rfl

/-
SST Theorem 6.21 (two lines intersect in at most 1 point)
Ln A ∧ Ln B ∧ A ≠ B → ∃(≤1) x [x ∈ A ∧ x ∈ B]

Another theorem that is well-known from highschool geometry
-/
theorem lines_le_one_intersect {P: Type u} [Axioms P] {A B : Set P} :
  isLine A ∧ isLine B ∧ A ≠ B → (∃ x y : P, x ∈ A ∩ B ∧ y ∈ A ∩ B → x = y) := by

  rintro ⟨h1, h2, h3⟩
  obtain ⟨x, y, z, h4⟩ := lower_dimension (P := P)
  use x, y
  rintro ⟨h5, h6⟩
  by_contra h7
  have h8:  isLine A ∧ x ∈ A ∧ y ∈ A := ⟨h1, h5.1, h6.1⟩
  have h9:  isLine B ∧ x ∈ B ∧ y ∈ B := ⟨h2, h5.2, h6.2⟩
  have h10: ∃! A : Set P, isLine A ∧ x ∈ A ∧ y ∈ A := unique_line_two_points h7
  have h11: A = B := h10.unique h8 h9
  contradiction

/-
SST Theorem 6.23
Col abc ↔ ∃ A : Set P [Ln A ∧ a ∈ A ∧ b ∈ A ∧ c ∈ A]
-/
theorem col_line {P: Type u} [Axioms P] {a b c : P} :
  Col a b c ↔ ∃ A : Set P, isLine A ∧ a ∈ A ∧ b ∈ A ∧ c ∈ A := by

  constructor
  · intro h1
    by_cases h2 : a = b
    · by_cases h2' : b = c
      · obtain ⟨c', ⟨_, h2''⟩⟩ := extra_point_on_line a a
        let A' : Set P := Line a c'
        have h3 : isLine A' := by
          unfold isLine
          have h1': A' = Line a c' := by
            subst A'
            rfl
          exact ⟨a, c', h2'', h1'⟩
        have h4 : a ∈ A' := by
          subst A'
          exact line_has_point_one h2''
        have h5 : b ∈ A' := by
          rw [←h2]
          exact line_has_point_one h2''
        have h6 : c ∈ A' := by
          rw [←h2', ←h2]
          exact line_has_point_one h2''
        exact ⟨A', h3, h4, h5, h6⟩
      · let A' : Set P := Line b c
        have h3 : isLine A' := by
          unfold isLine
          have h1': A' = Line b c := by
            subst A'
            rfl
          exact ⟨b, c, h2', h1'⟩
        have h4 : b ∈ A' := by
          subst A'
          exact line_has_point_one h2'
        have h5 : c ∈ A' := by
          subst A'
          exact line_has_point_two h2'
        have h6 : a ∈ A' := by
          rw [h2]
          exact h4
        exact ⟨A', h3, h6, h4, h5⟩
    · let A' : Set P := Line a b
      have h3 : isLine A' := by
        unfold isLine
        have h1': A' = Line a b := by
          subst A'
          rfl
        exact ⟨a, b, h2, h1'⟩
      have h4 : a ∈ A' := by
        subst A'
        exact line_has_point_one h2
      have h5 : b ∈ A' := by
        subst A'
        exact line_has_point_two h2
      have h6 : c ∈ A' := by
        subst A'
        unfold Line
        simp only [Set.mem_ofPred_eq]
        exact h1
      exact ⟨A', h3, h4, h5, h6⟩
  · intro ⟨A, h1, h2, h3, h4⟩
    by_cases h5 : a = b
    · rw[h5]
      exact col_degen_left b c
    · have h6 : A = Line a b := line_determined_by_two_points ⟨h1, h5, h2, h3⟩
      have h7 : c ∈ Line a b := by
        rw [←h6]
        exact h4
      have h7 := h7.out
      exact h7

/-
SST Theorem 6.24 (Lower dimension axiom in terms of Col)
∃a ∃b ∃c ¬Col abc
-/
theorem lower_dimension_col {P: Type u} [Axioms P] :
  ∃ a b c : P, ¬ Col a b c := by

  obtain ⟨a, b, c, h⟩ := lower_dimension (P := P)
  unfold Col
  push Not
  exact ⟨a, b, c, h⟩

/-
SST Theorem 6.25 (outside every line there's at least one point)
∀a ∀b [a ≠ b → ∃c ¬ Col a b c]
-/
theorem point_outside_line {P: Type u} [Axioms P] {a b : P} :
  a ≠ b → ∃ c : P, ¬ Col a b c := by

  intro h1
  rw [← not_forall]
  by_contra h2
  obtain ⟨a', b', c', h3⟩ := lower_dimension_col (P := P)
  let A : Set P := Line a b
  have h4 : ∀ x : P, x ∈ A := by
    intro x
    subst A
    simp only [Line, Set.mem_ofPred_eq]
    exact h2 x
  have h5 : a' ∈ A := h4 a'
  have h6 : b' ∈ A := h4 b'
  have h7 : c' ∈ A := h4 c'
  have h8 : isLine A := by
    unfold isLine
    have h1' : A = Line a b := by
      subst A
      rfl
    exact ⟨a, b, h1, h1'⟩
  have h9 : Col a' b' c' := col_line.mpr ⟨A, h8, h5, h6, h7⟩
  contradiction
