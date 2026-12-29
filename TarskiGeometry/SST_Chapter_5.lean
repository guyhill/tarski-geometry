import TarskiGeometry.Axioms
import TarskiGeometry.SST_Chapter_2
import TarskiGeometry.SST_Chapter_3
import TarskiGeometry.SST_Chapter_4

open Axioms

/-
SST Theorem 5.1
a ≠ b ∧ Babc ∧ Babd → Bacd ∨ Badc

Note that the proof of this theorem is quite involved. In his original formulation
of geometry, Tarski included the statement of this theorem as an axiom. It was
eventually proved to follow from the other axioms.
-/
theorem btwn_fourpoints_4a {P: Type u}[Axioms P]{a b c d : P}:
  a ≠ b ∧ btwn a b c ∧ btwn a b d → btwn a c d ∨ btwn a d c := by

  rintro ⟨h1, h2, h3⟩
  obtain ⟨c', ⟨h4, h5⟩⟩ := segment_cons d c d a
  obtain ⟨d', ⟨h6, h7⟩⟩ := segment_cons c c d a
  obtain ⟨b', ⟨h8, h9⟩⟩ := segment_cons c' c b a
  obtain ⟨b'', ⟨h10, h11⟩⟩ := segment_cons d' d b a

  -- Proof of B5 abcd'b''
  -- TODO: cleanup
  let points_abc_list := [a, b, c, d', b'']
  let points_abc := fun i : Int => points_abc_list.get (Fin.ofNat points_abc_list.length (i.toNat - 1))

  have h12 : btwn_gen 3 points_abc := by
    intro i j k ⟨h1', h2', h3', h4'⟩
    have h5' : i = 1 := by omega
    have h6' : j = 2 := by omega
    have h7' : k = 3 := by omega
    subst h5' h6' h7'
    exact h2

  have h13 : btwn (points_abc 1) (points_abc 3) (points_abc 4) := by
    exact h6

  have h14 : btwn_gen 4 points_abc := by
    have h1' := btwn_gen_extra_endpoint_a 4 points_abc 1 (by omega)
    simp at h1'
    simp [skip_zero_id] at h1'
    have h2' := h1' h12 h13
    exact h2'

  have h15 : btwn (points_abc 1) (points_abc 4) (points_abc 5) := by
    exact h10

  have h16 : btwn_gen 5 points_abc := by
    have h1' := btwn_gen_extra_endpoint_a 5 points_abc 1 (by omega)
    simp at h1'
    simp [skip_zero_id] at h1'
    have h2' := h1' h14 h15
    exact h2'

  -- Proof of B5 abdc'b'
  let points_abd_list := [a, b, d, c', b']
  let points_abd := fun i : Int => points_abd_list.get (Fin.ofNat points_abd_list.length (i.toNat - 1))

  have h17 : btwn_gen 3 points_abd := by
    intro i j k ⟨h1', h2', h3', h4'⟩
    have h5' : i = 1 := by omega
    have h6' : j = 2 := by omega
    have h7' : k = 3 := by omega
    subst h5' h6' h7'
    exact h3

  have h18 : btwn (points_abd 1) (points_abd 3) (points_abd 4) := by
    exact h4

  have h19 : btwn_gen 4 points_abd := by
    have h1' := btwn_gen_extra_endpoint_a 4 points_abd 1 (by omega)
    simp at h1'
    simp [skip_zero_id] at h1'
    have h2' := h1' h17 h18
    exact h2'

  have h20 : btwn (points_abd 1) (points_abd 4) (points_abd 5) := by
    exact h8

  have h21 : btwn_gen 5 points_abd := by
    have h1' := btwn_gen_extra_endpoint_a 5 points_abd 1 (by omega)
    simp at h1'
    simp [skip_zero_id] at h1'
    have h2' := h1' h19 h20
    exact h2'

  have h22 : (b, c') ≡ (b'', c) := by
    have h1': btwn b d c' := h21 2 3 4 (by omega)
    have h2': btwn b'' d' c := btwn_reverse (h16 3 4 5 (by omega))
    have h3': (b, d) ≡ (b'', d') := cong_symm (cong_comm_leftright h11)
    have h4': (d, c') ≡ (d', c) := cong_trans ⟨h5, (cong_symm (cong_comm_left h7))⟩
    exact combine_segments ⟨h1', h2', h3', h4'⟩

  have h23 : (b, b') ≡ (b'', b) := by
    have h1': btwn b c' b' := h21 2 4 5 (by omega)
    have h2': btwn b'' c b := btwn_reverse (h16 2 3 5 (by omega))
    exact combine_segments ⟨h1', h2', h22, h9⟩

  have h24 : b'' = b' := by
    have h1': btwn a b b'  ∧ (b, b' ) ≡ (b, b') := ⟨h21 1 2 5 (by omega), cong_rfl b b'⟩
    have h2': btwn a b b'' ∧ (b, b'') ≡ (b, b') := ⟨h16 1 2 5 (by omega), cong_symm (cong_comm_right h23)⟩
    have h3': ∃! x, btwn a b x ∧ (b, x) ≡ (b, b') := segment_cons_unique  b b b' a h1
    exact h3'.unique h2' h1'

  have h25 : OFS b c d' c' b' c' d c := by
    unfold OFS
    have h1': btwn b c d' := h16 2 3 4 (by omega)
    have h2': btwn b' c' d := btwn_reverse (h21 3 4 5 (by omega))
    have h3': (b, c) ≡ (b', c') := cong_symm (cong_comm_leftright h9)
    have h4': (c, d') ≡ (c', d) := cong_trans ⟨h7, cong_symm (cong_comm_left h5)⟩
    have h5': (b, c') ≡ (b', c) := by
      subst h24
      exact h22
    have h6': (c, c') ≡ (c', c) := cong_reversed c c'
    exact ⟨h1', h2', h3', h4', h5', h6'⟩

  have h26 : (c', d') ≡ (c, d) := by
    by_cases h1': b = c
    · have h2': b' = c' := by
        rw [h1'] at h9
        exact Eq.symm (cong_ident h9)
      subst h1' h2' h24
      apply cong_comm_leftright
      exact h11
    · exact cong_comm_leftright (OFS_five_segment ⟨h25, h1'⟩)

  obtain ⟨e, ⟨h27, h28⟩⟩ := pasch ⟨btwn_reverse h6, btwn_reverse h4⟩

  have h29 : IFS d e d' c d e d' c' := by
    unfold IFS
    have h1': (d, d') ≡ (d, d') := cong_rfl d d'
    have h2': (e, d') ≡ (e, d') := cong_rfl e d'
    have h3': (d, c) ≡ (d, c') := cong_symm (cong_comm_right h5)
    have h4': (d', c) ≡ (d', c') := cong_comm_leftright (cong_trans ⟨h7, cong_symm h26⟩)
    exact ⟨h28, h28, h1', h2', h3', h4'⟩

  have h30 : IFS c e c' d c e c' d' := by
    unfold IFS
    have h1': (c, c') ≡ (c, c') := cong_rfl c c'
    have h2': (e, c') ≡ (e, c') := cong_rfl e c'
    have h3': (c, d) ≡ (c, d') := cong_symm h7
    have h4': (c', d) ≡ (c', d') := cong_trans ⟨cong_comm_left h5, cong_symm h26⟩
    exact ⟨h27, h27, h1', h2', h3', h4'⟩

  have h31 : (e, c) ≡ (e, c') := IFS_five_segment h29
  have h32 : (e, d) ≡ (e, d') := IFS_five_segment h30

  by_cases h33 : c = c'
  · right
    rw [h33]
    exact h4
  by_cases h34 : c = d'
  · rw (occs := .pos [1]) [h34] at h7
    have h1' : c = d := cong_ident (cong_symm h7)
    rw (occs := .pos [1]) [h1'] at h5
    have h2' : d = c' := cong_ident h5
    have h3' : c = c' := Eq.trans h1' h2'
    contradiction

  obtain ⟨p, ⟨h35, h36⟩⟩ := segment_cons c c d' c'
  obtain ⟨r, ⟨h37, h38⟩⟩ := segment_cons c c e d'
  obtain ⟨q, ⟨h39, h40⟩⟩ := segment_cons r r p p

  have h41 : OFS d' c r p p c e d' := by
    unfold OFS
    have h1': btwn p c e := btwn_fourpoints_1a ⟨btwn_reverse h35, h27⟩
    have h2': (d', c) ≡ (p, c) := cong_symm (cong_comm_leftright h36)
    exact ⟨h37, h1', h2', h38, cong_reversed d' p, h36⟩

  have h42 : (r, p) ≡ (e, d') := OFS_five_segment ⟨h41, Ne.symm h34⟩
  have h43 : (r, q) ≡ (e, d) := cong_trans ⟨h40, cong_trans ⟨h42, cong_symm h32⟩⟩
  have h44 : (d', d) ≡ (p, q) := by
    have h1': btwn d' e d := btwn_reverse h28
    have h2': (d', e) ≡ (p, r) := cong_symm (cong_comm_leftright h42)
    have h3': (e, d) ≡ (r, q) := cong_symm h43
    exact combine_segments ⟨h1', h39, h2', h3'⟩

  have h45 : OFS d' e d c p r q c := by
    unfold OFS
    have h1': btwn d' e d := btwn_reverse h28
    have h2': (d', e) ≡ (p, r) := cong_symm (cong_comm_leftright h42)
    have h3': (e, d) ≡ (r, q) := cong_symm h43
    have h4': (d', c) ≡ (p, c) := cong_symm (cong_comm_leftright h36)
    have h5': (e, c) ≡ (r, c) := cong_symm (cong_comm_leftright h38)
    exact ⟨h1', h39, h2', h3', h4', h5'⟩

  have h46 : (c, q) ≡ (c, d) := by
    by_cases h1': d' = e
    · have h2': d' = d := by
        rw [h1'] at h32
        have h1'': e = d := cong_ident h32
        exact Eq.trans h1' h1''
      have h3': p = q := by
        apply cong_symm at h44
        rw [h2'] at h44
        exact cong_ident h44
      subst h2' h3'
      exact h36
    · exact cong_symm (cong_comm_leftright (OFS_five_segment ⟨h45, h1'⟩))

  have h47 : (c, p) ≡ (c, q) := cong_trans ⟨h36, cong_trans ⟨h7, cong_symm h46⟩⟩

  have h48 : (d', p) ≡ (d', q) := by
    have h1' : r ≠ c := by
      by_contra
      rw[this] at h38
      have h1'': c = e := cong_ident (cong_symm h38)
      rw[h1''] at h31
      have h2'': e = c' := cong_ident (cong_symm h31)
      have h3'': c = c' := Eq.trans h1'' h2''
      contradiction
    have h2': Col r c d' := by
      unfold Col
      left
      apply btwn_reverse
      exact h37
    have h3': (r, p) ≡ (r, q) := cong_symm h40
    exact equidistant_line ⟨h1', h2', h3', h47⟩

  have h49 : (b, p) ≡ (b, q) := by
    have h1': Col c d' b := by
      unfold Col
      right
      right
      exact h16 2 3 4 (by omega)
    exact equidistant_line ⟨h34, h1', h47, h48⟩

  have h50 : (b', p) ≡ (b', q) := by
    have h1': Col c d' b' := by
      rw [←h24]
      left
      exact h16 3 4 5 (by omega)
    exact equidistant_line ⟨h34, h1', h47, h48⟩

  have h51 : (c', p) ≡ (c', q) := by
    have h1' : b ≠ b' := by
      rw [←h24]
      by_contra
      have h1'': btwn b c b'' := h16 2 3 5 (by omega)
      rw [←this] at h1''
      have h2'': b = c := btwn_ident h1''
      have h3'': btwn b d' b'' := h16 2 4 5 (by omega)
      rw [←this] at h3''
      have h4'': b = d' := btwn_ident h3''
      have h5': c = d' := Eq.trans (Eq.symm h2'') h4''
      contradiction
    have h2': Col b b' c' := by
      apply col_swap_bc
      left
      exact h21 2 4 5 (by omega)
    exact equidistant_line ⟨h1', h2', h49, h50⟩

  have h52 : (p, p) ≡ (p, q) := by
    have h1': c' ≠ c := Ne.symm h33
    have h2': Col c' c p := by
      unfold Col
      left
      have h1'' := h35
      exact h1''
    exact equidistant_line ⟨h1', h2', h51, h47⟩

  have h53 : p = q := cong_ident (cong_symm h52)
  have h54 : d' = d := by
    rw [h53] at h44
    exact cong_ident h44
  left
  subst h54
  exact h6

/-
SST Theorem 5.2
a ≠ b ∧ Babc ∧ Babd → Bbcd ∨ Bbdc
-/
theorem btwn_fourpoints_4b {P: Type u} [Axioms P] {a b c d : P}:
  a ≠ b ∧ btwn a b c ∧ btwn a b d → btwn b c d ∨ btwn b d c := by

  rintro ⟨h1, h2, h3⟩
  have h4 : btwn a c d ∨ btwn a d c := btwn_fourpoints_4a ⟨h1, h2, h3⟩

  rcases h4 with h7 | h8
  · left
    exact btwn_fourpoints_2a ⟨h2, h7⟩
  · right
    exact btwn_fourpoints_2a ⟨h3, h8⟩

/-
SST Theorem 5.3
Babd ∧ Bacd → Babc ∧ Bacb
-/
theorem btwn_fourpoints_4c {P: Type u} [Axioms P] {a b c d : P}:
  btwn a b d ∧ btwn a c d → btwn a b c ∨ btwn a c b := by

  rintro ⟨h1, h2⟩
  obtain ⟨p, ⟨h3, h4⟩⟩ := extra_point_on_line d a

  have h5 : btwn p a b := btwn_fourpoints_1a ⟨btwn_reverse h3, h1⟩
  have h6 : btwn p a c := btwn_fourpoints_1a ⟨btwn_reverse h3, h2⟩

  exact btwn_fourpoints_4b ⟨Ne.symm h4, h5, h6⟩

/-
SST Theorem 5.5
ab ≤ cd ↔ ∃x [Babx ∧ ax ≡ cd]
-/
theorem le_outer {P: Type u} [Axioms P] {a b c d : P}:
  (a, b) ≤ (c, d) ↔ ∃x : P, btwn a b x ∧ (a, x) ≡ (c, d) := by

  constructor
  · intro h1
    obtain ⟨y, ⟨h2, h3⟩⟩ := h1
    have h4 : Col c y d := by
      left
      exact h2
    obtain ⟨x, h5⟩ := col_construct ⟨h4, cong_symm h3⟩
    have h6 := h5 0 2 (by omega)
    have h7 := preserve_betweenness ⟨h2, h5⟩
    exact ⟨x, h7, cong_symm h6⟩
  · intro h1
    obtain ⟨x, ⟨h2, h3⟩⟩ := h1
    have h4 : Col a x b := by
      apply col_swap_bc
      left
      exact h2
    obtain ⟨y, h5⟩ := col_construct ⟨h4, h3⟩
    have h6 := triangle_swap_bc h5
    have h7 := h6 0 1 (by omega)
    have h8 := preserve_betweenness ⟨h2, h6⟩
    exact ⟨y, h8, h7⟩

/-
SST Theorem 5.6
ab ≤ cd ∧ ab ≡ a'b' ∧ cd ≡ c'd' → a'b' ≤ c'd'
-/
theorem le_linesegments_preserved {P: Type u} [Axioms P] {a b c d a' b' c' d' : P}:
  (a, b) ≤ (c, d) ∧ (a, b) ≡ (a', b') ∧ (c, d) ≡ (c', d') → (a', b') ≤ (c', d') := by

  rintro ⟨h1, h2, h3⟩
  obtain ⟨y, ⟨h4, h5⟩⟩ := h1
  obtain ⟨x, ⟨h6, h7⟩⟩ := copy_segment ⟨h4, h3⟩
  have h8 : (c, y) ≡ (c', x) := h7 0 1 (by omega)
  have h9 : (a', b') ≡ (c', x) := cong_trans ⟨cong_trans ⟨(cong_symm h2), h5⟩, h8⟩
  exact ⟨x, h6, h9⟩

/-
SST Theorem 5.7 (Reflexivity of ≤)
ab ≤ ab
-/
theorem le_linesegments_rfl {P: Type u} [Axioms P] (a b : P):
  (a, b) ≤ (a, b) := by

  exact ⟨b, btwn_degen_right a b, cong_rfl a b⟩

/-
SST Theorem 5.8 (Transitivity of ≤)
ab ≤ cd ∧ cd ≤ ef → ab ≤ ef
-/
theorem le_linesegments_trans {P: Type u} [Axioms P] {a b c d e f : P}:
  (a, b) ≤ (c, d) ∧ (c, d) ≤ (e, f) → (a, b) ≤ (e, f) := by

  rintro ⟨h1, h2⟩
  obtain ⟨y1, ⟨h3, h4⟩⟩ := h1
  obtain ⟨y2, ⟨h5, h6⟩⟩ := h2
  obtain ⟨x, ⟨h7, h8⟩⟩ := copy_segment ⟨h3, h6⟩
  have h9 : (c, y1) ≡ (e, x) := h8 0 1 (by omega)
  have h10 : btwn e x f := btwn_fourpoints_2b ⟨h7, h5⟩
  have h11 : (a, b) ≡ (e, x) := cong_trans ⟨h4, h9⟩
  exact ⟨x, h10, h11⟩

/-
SST Theorem 5.9
ab ≤ cd ∧ cd ≤ ab → ab ≡ cd

TODO: simplify proof
-/
theorem le_linesegments_cong {P: Type u} [Axioms P] {a b c d : P}:
  (a, b) ≤ (c, d) ∧ (c, d) ≤ (a, b) → (a, b) ≡ (c, d) := by

  rintro ⟨h1, h2⟩
  obtain ⟨y1, ⟨h3, h4⟩⟩ := h1
  obtain ⟨y2, ⟨h5, h6⟩⟩ := h2
  obtain ⟨x, ⟨h7, h8⟩⟩ := copy_segment ⟨h3, h6⟩
  have h9 : (c, y1) ≡ (a, x) := h8 0 1 (by omega)
  have h10 : (a, b) ≡ (a, x) := cong_trans ⟨h4, h9⟩

  obtain ⟨q, ⟨h12, h13⟩⟩ := segment_cons a b a b
  by_cases h14: q = a
  · have h15 : a = b := by
      rw [h14] at h13
      exact Eq.symm (cong_ident (cong_symm h13))
    have h16: btwn b y2 b := by
      rw(occs := .pos [1]) [←h15]
      exact h5
    have h13 : b = y2 := btwn_ident h16
    apply cong_symm
    rw [h13]
    exact h6
  · have h15 : btwn q a x ∧ (a, x) ≡ (a, b) := by
      have h1': btwn q a y2 := btwn_fourpoints_1a ⟨btwn_reverse h12, h5⟩
      have h2': btwn q a x := btwn_fourpoints_1a ⟨h1', h7⟩
      exact ⟨h2', cong_symm h10⟩
    have h16 : btwn q a b ∧ (a, b) ≡ (a, b) := by
      exact ⟨btwn_reverse h12, cong_rfl a b⟩
    have h17 := segment_cons_unique a a b q h14
    have h18 := h17.unique h15 h16
    have h19 : btwn b y2 b := by
      have h1': btwn x y2 b := btwn_fourpoints_2a ⟨h7, h5⟩
      rw [h18] at h1'
      exact h1'
    have h20 : b = y2 := btwn_ident h19
    apply cong_symm
    rw [h20]
    exact h6

/-
SST Theorem 5.10 (Connectivity of ≤)
ab ≤ cd ∨ cd ≤ ab
-/
theorem le_linesegments_connected {P: Type u} [Axioms P] {a b c d : P}:
  (a, b) ≤ (c, d) ∨ (c, d) ≤ (a, b) := by

  obtain ⟨q, ⟨h1, h2⟩⟩ := extra_point_on_line d c
  have h3 := btwn_reverse h1
  obtain ⟨x, ⟨h4, h5⟩⟩ := segment_cons c a b q
  have h6 : btwn q d x ∨ btwn q x d := btwn_fourpoints_4a ⟨Ne.symm h2, h3, h4⟩
  rcases h6 with h7 | h8
  · have h9 : btwn c d x := btwn_fourpoints_2a ⟨h3, h7⟩
    right
    exact le_outer.mpr ⟨x, h9, h5⟩
  · have h9 : btwn c x d := btwn_fourpoints_2a ⟨h4, h8⟩
    left
    exact ⟨x, h9, cong_symm h5⟩

/-
SST Theorem 5.11 (null segments are minimal segments)
aa ≤ cd
-/
theorem le_linesegments_minimal {P: Type u} [Axioms P] (a c d : P):
  (a, a) ≤ (c, d) := by

  exact le_outer.mpr (segment_cons a c d a)

/-
SST Theorem 5.12
Col abc → [Babc ↔ ab ≤ ac ∧ bc ≤ ac]
-/
theorem col_btwn_le {P: Type u} [Axioms P] {a b c : P}:
  Col a b c → (btwn a b c ↔ (a, b) ≤ (a, c) ∧ (b, c) ≤ (a, c)) := by

  intro h1
  constructor
  · intro h2
    have h3 : btwn a b c ∧ (a, b) ≡ (a, b) := ⟨h2, cong_rfl a b⟩
    have h4 : btwn c b a ∧ (c, b) ≡ (c, b) := ⟨btwn_reverse h2, cong_rfl c b⟩
    constructor
    · exact ⟨b, h3⟩
    · have h5 : (c, b) ≤ (c, a) := ⟨b, h4⟩
      have h6 : (b, c) ≤ (a, c) := le_linesegments_preserved ⟨h5, cong_reversed c b, cong_reversed c a⟩
      exact h6
  · rintro ⟨h2, h3⟩
    rcases h1 with h4 | h4 | h4
    · exact h4
    · by_cases h5 : a = b
      · rw [h5]
        exact btwn_degen_left b c
      · apply btwn_reverse at h4
        obtain ⟨q, ⟨h6, h7⟩⟩ := extra_point_on_line b a
        apply btwn_reverse at h6
        obtain ⟨x, ⟨h8, h9⟩⟩ := le_outer.mp h2
        have h10 : btwn q a x ∧ (a, x) ≡ (a, c) :=
          ⟨btwn_fourpoints_3b ⟨h6, h8, h5⟩, h9⟩
        have h11 : btwn q a c ∧ (a, c) ≡ (a, c) :=
          ⟨btwn_fourpoints_1a ⟨h6, h4⟩, cong_rfl a c⟩
        have h12 := segment_cons_unique a a c q (Ne.symm h7)
        have h13 : c = x := h12.unique h11 h10
        rw [h13]
        exact h8
    · by_cases h5 : b = c
      · rw [h5]
        exact btwn_degen_right a c
      · obtain ⟨q, ⟨h6, h7⟩⟩ := extra_point_on_line b c
        apply btwn_reverse at h6
        have h8 : (c, b) ≤ (c, a) := le_linesegments_preserved ⟨h3, cong_reversed b c, cong_reversed a c⟩
        obtain ⟨x, ⟨h9, h10⟩⟩ := le_outer.mp h8
        have h11 : btwn q c x ∧ (c, x) ≡ (c, a) :=
          ⟨btwn_fourpoints_3b ⟨h6, h9, Ne.symm h5⟩, h10⟩
        have h12 : btwn q c a ∧ (c, a) ≡ (c, a) :=
          ⟨btwn_fourpoints_1a ⟨h6, h4⟩, cong_rfl c a⟩
        have h13 := segment_cons_unique c c a q (Ne.symm h7)
        have h14 : a = x := h13.unique h12 h11
        rw [h14]
        exact btwn_reverse h9
