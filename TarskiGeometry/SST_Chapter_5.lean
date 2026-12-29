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
theorem btwn_fourpoints_4 {P: Type u}[Axioms P]{a b c d : P}:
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

theorem btwn_fourpoints_4b {P: Type u} [Axioms P] {a b c d : P}:
  a ≠ b ∧ btwn a b c ∧ btwn a b d → btwn b c d ∨ btwn b d c := by

  rintro ⟨h1, h2, h3⟩
