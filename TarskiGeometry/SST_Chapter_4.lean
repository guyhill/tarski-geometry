import TarskiGeometry.Axioms
import TarskiGeometry.SST_Chapter_2
import TarskiGeometry.SST_Chapter_3

open Axioms

/-
SST Definition 4.1: (inner five-segment configuration)
IFS (a  b  c  d ) : ↔ Babc ∧ Ba'b'c' ∧ ac ≡ a'c' ∧ bc ≡ b'c' ∧ ad ≡ a'd' ∧ cd ≡ c'd'
    (a' b' c' d')

The difference between this and the outer five-segment configuration is that
b and b' have been swapped with c and c', respectively.
-/
def IFS {P: Type u}[Axioms P] (a b c d  a' b' c' d' : P) :=
  btwn a b c ∧ btwn a' b' c' ∧ cong a c  a' c' ∧ cong b c  b' c' ∧ cong a d  a' d' ∧ cong c d  c' d'

/-
SST Theorem 4.2: (inner five-segment theorem)
IFS (a  b  c  d ) → bd ≡ b'd'
    (a' b' c' d')
-/
theorem IFS_five_segment {P: Type u} [Axioms P] {a b c d a' b' c' d' : P}:
  IFS a b c d a' b' c' d' → cong b d b' d' := by

  unfold IFS
  intro ⟨h1, h2, h3, h4, h5, h6⟩
  by_cases h7: a = c
  · have h7': a' = c' := by
      apply cong_ident a' c' a
      apply cong_symm
      rw(occs := .pos [2])[h7]
      exact h3
    have h8 : c = b := by
      apply btwn_ident
      rw(occs := .pos [1])[← h7]
      exact h1
    have h8': c' = b' := by
      apply btwn_ident
      rw(occs := .pos [1])[← h7']
      exact h2
    rw[← h8, ← h8']
    exact h6
  · obtain ⟨e, ⟨h8, h9⟩⟩ := extra_point_on_line a c
    obtain ⟨e', ⟨h10, h11⟩⟩ := segment_cons c' c e a'
    have h12: OFS a c e d a' c' e' d' := by
      unfold OFS
      exact ⟨h8, h10, h3, cong_symm c' e' c e h11, h5, h6⟩
    have h13: cong e d e' d' := by
      apply OFS_five_segment a c e d a' c' e' d'
      exact ⟨h12, h7⟩
    have h14: OFS e c b d e' c' b' d' := by
      unfold OFS
      have h15: btwn e c b := by
        apply btwn_reverse
        apply btwn_fourpoints_2a a b c e
        exact ⟨h1, h8⟩
      have h15': btwn e' c' b' := by
        apply btwn_reverse
        apply btwn_fourpoints_2a a' b' c' e'
        exact ⟨h2, h10⟩
      exact ⟨h15, h15', cong_comm_leftright c e c' e' (cong_symm c' e' c e h11), cong_comm_leftright b c b' c' h4, h13, h6⟩
    apply OFS_five_segment e c b d e' c' b' d'
    exact ⟨h14, Ne.symm h9⟩

/-
SST Theorem 4.3 (Cut off congruent segments from longer congruent segments)
Babc ∧ Ba'b'c' ∧ ac ≡ a'c' ∧ bc ≡ b'c' → ab ≡ a'b'
-/
theorem cut_segments {P: Type u}[Axioms P](a b c a' b' c' : P):
  btwn a b c ∧ btwn a' b' c' ∧ cong a c  a' c' ∧ cong b c  b' c' → cong a b  a' b' := by

  rintro ⟨h1, h2, h3, h4⟩
  have h5 : IFS a b c a a' b' c' a' := by
    unfold IFS
    exact ⟨h1, h2, h3, h4, null_segments a a', cong_comm_leftright a c a' c' h3⟩
  apply cong_comm_leftright b a b' a'
  apply IFS_five_segment
  exact h5

/-
SST Definition 4.4 Congruence of polygons with n vertices
(a₁...aₙ) ≡ (b₁...bₙ): ↔ ∀ i, j ∈ ℕ, 1 ≤ i < j ≤ n, aᵢaⱼ ≡ bᵢbⱼ
-/
def cong_gen {P: Type u}{n : Nat}[Axioms P] (a b : Vector P n): Prop :=
  ∀ i j : Fin n, i < j → cong a[i] a[j] b[i] b[j]

/-
SST Theorem after 4.4 (Congruence of polygons is an equivalence relation)

This theorem is only mentioned in passing in SST. We prove it here as we
will need it in subsequent proofs.

Note: I am shifting towards a theorem syntax that is easier to use,
especially in term proofs. The idea is to have all free variables as
implicit parameters, and use → rather than ∧ between premises.
-/
theorem cong_gen_rfl {P: Type u}{n : Nat}[Axioms P] (a : Vector P n):
  cong_gen a a := by

  intro i j h
  exact cong_rfl a[i] a[j]

theorem cong_gen_symm {P: Type u}{n : Nat}[Axioms P] {a b : Vector P n}:
  cong_gen a b → cong_gen b a := by

  intro h1 i j h2
  have h3 : cong a[i] a[j] b[i] b[j] := h1 i j (by omega)
  exact cong_symm a[i] a[j] b[i] b[j] h3

theorem cong_gen_trans {P: Type u}{n : Nat}[Axioms P] {a b c : Vector P n}:
  cong_gen a b → cong_gen b c → cong_gen a c := by

  intro h1 h2 i j h3
  apply cong_trans a[i] a[j] b[i] b[j] c[i] c[j]
  constructor
  · exact h1 i j (by omega)
  · exact h2 i j (by omega)


/-
Some basic theorems about triangles. These are not in the books. We prove them
here for use in subsequent theorems.
-/
theorem triangle_rotate_left {P: Type u} [Axioms P] {a b c a' b' c': P}:
  cong_gen #v[a, b, c] #v[a', b', c'] → cong_gen #v[b, c, a] #v[b', c', a'] := by

  intro h1 i j h2
  fin_cases i <;> fin_cases j <;>
  norm_num at h2
  · exact h1 1 2 (by omega)
  · apply cong_comm_leftright
    exact h1 0 1 (by omega)
  · apply cong_comm_leftright
    exact h1 0 2 (by omega)

theorem triangle_rotate_right {P: Type u} [Axioms P] {a b c a' b' c': P}:
  cong_gen #v[a, b, c] #v[a', b', c'] → cong_gen #v[c, a, b] #v[c', a', b'] := by

  intro h1
  exact triangle_rotate_left (triangle_rotate_left h1)

theorem triangle_reverse {P: Type u} [Axioms P] {a b c a' b' c' : P}:
  cong_gen #v[a, b, c] #v[a', b', c'] → cong_gen #v[c, b, a] #v[c', b', a'] := by

  intro h1 i j h2
  fin_cases i <;> fin_cases j <;>
  norm_num at h2
  · apply cong_comm_leftright
    exact h1 1 2 (by omega)
  · apply cong_comm_leftright
    exact h1 0 2 (by omega)
  · apply cong_comm_leftright
    exact h1 0 1 (by omega)

theorem triangle_swap_ab {P: Type u} [Axioms P] {a b c a' b' c' : P}:
  cong_gen #v[a, b, c] #v[a', b', c'] → cong_gen #v[b, a, c] #v[b', a', c'] := by

  intro h1
  exact triangle_rotate_left (triangle_reverse h1)

theorem triangle_swap_bc {P: Type u} [Axioms P] {a b c a' b' c' : P}:
  cong_gen #v[a, b, c] #v[a', b', c'] → cong_gen #v[a, c, b] #v[a', c', b'] := by

  intro h1
  exact triangle_rotate_right (triangle_reverse h1)

/-
SST Theorem 4.5 (copy a segment bc on the longer segment ac to a segment a'c' that is congruent with ac)
Babc ∧ ac ≡ a'c' → ∃ b' (Ba'b'c' ∧ (abc) ≡ (a'b'c'))
-/
theorem copy_segment {P: Type u}[Axioms P] {a b c a' c' : P}:
  btwn a b c → cong a c a' c' → ∃ b' : P, btwn a' b' c' ∧ cong_gen #v[a, b, c] #v[a', b', c'] := by

  intro h1 h2
  obtain ⟨d', ⟨h3, h4⟩⟩ := extra_point_on_line c' a'
  obtain ⟨b',  ⟨h5, h6⟩⟩ := segment_cons a' a b d'
  obtain ⟨c'', ⟨h7, h8⟩⟩ := segment_cons b' b c d'
  have h9 : btwn a' b' c'' := by
    apply btwn_fourpoints_2a d' a' b' c''
    exact ⟨h5, h7⟩
  have h10 : btwn d' a' c'' := by
    apply btwn_fourpoints_2b d' a' b' c''
    exact ⟨h5, h7⟩
  have h11 : cong a c a' c'' := by
    apply combine_segments a b c a' b' c''
    exact ⟨h1, h9, cong_symm a' b' a b h6, cong_symm b' c'' b c h8⟩
  have h12 : btwn d' a' c'' ∧ cong a' c'' a c := by
    exact ⟨h10, cong_symm a c a' c'' h11⟩
  have h13 : btwn d' a' c' ∧ cong a' c' a c := by
    exact ⟨btwn_reverse c' a' d' h3, cong_symm a c a' c' h2⟩
  have h14 : ∃! x, btwn d' a' x ∧ cong a' x a c := segment_cons_unique a' a c d' (Ne.symm h4)
  have h15 : c'' = c' := by
    exact h14.unique h12 h13
  have h16 : cong_gen #v[a, b, c] #v[a', b', c'] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
    norm_num at hij
    -- case 0, 1: ab ≡ a'b'
    apply cong_symm
    exact h6
    -- case 0, 2: ac ≡ a'c'
    rw [h15] at h11
    exact h11
    -- case 1, 2 : bc ≡ b'c'
    rw [h15] at h8
    apply cong_symm
    exact h8
  rw [h15] at h9
  exact ⟨b', h9, h16⟩

/-
SST Theorem 4.6 (Betweenness is preserved between congruent line segments)
Babc ∧ (abc) ≡ (a'b'c') → Ba'b'c'
-/
theorem preserve_betweenness {P: Type u} [Axioms P] {a b c a' b' c' : P}:
  btwn a b c → cong_gen #v[a, b, c] #v[a', b', c'] → btwn a' b' c' := by

  intro h1 h2
  have h3 : cong a c a' c' := h2 (0 : Fin 3) (2 : Fin 3) (by omega)
  obtain ⟨b'', ⟨h4, h5⟩⟩ := copy_segment h1 h3
  have h6 : cong_gen #v[a', b'', c'] #v[a', b', c'] := cong_gen_trans (cong_gen_symm h5) h2
  have h7: IFS a' b'' c' b'' a' b'' c' b' := by
    unfold IFS
    repeat' constructor
    · exact h4
    · exact h4
    · exact cong_rfl a' c'
    · exact cong_rfl b'' c'
    · exact h6 (0: Fin 3) (1: Fin 3) (by omega)
    · apply cong_comm_leftright
      exact h6 (1: Fin 3) (2: Fin 3) (by omega)
  have h8: cong b'' b' b'' b'' := by
    apply cong_symm
    exact IFS_five_segment h7
  have h9: b'' = b' := by
    apply cong_ident b'' b' b''
    exact h8
  rw[← h9]
  exact h4

/-
SST Definition 4.10 (definition of collinearity)
Col abc :↔ Babc ∨ Bbca ∨ Bcab
-/
def Col {P: Type u} [Axioms P] (a b c : P): Prop :=
  btwn a b c ∨ btwn b c a ∨ btwn c a b

/-
SST Theorem 4.11 (Collinearity is preserved across permutations of the points)
Col abc → Col bca ∧ Col cab ∧ Col cba ∧ Col bac ∧ Col acb

We provide separate proofs for each conclusion, as that is more convenient
for use in future proofs.

Note that the symmetries in Col exactly mirror the symmetries in cong_gen for triangles
-/
theorem col_rotate_left {P: Type u} [Axioms P] {a b c : P}:
  Col a b c → Col b c a := by

  intro h1
  rcases h1 with h2 | h3 | h4
  · right
    right
    exact h2
  · left
    exact h3
  · right
    left
    exact h4

theorem col_rotate_right  {P: Type u} [Axioms P] {a b c : P}:
  Col a b c → Col c a b := by

  intro h1
  apply col_rotate_left
  apply col_rotate_left
  exact h1

theorem col_reverse  {P: Type u} [Axioms P] {a b c : P}:
  Col a b c → Col c b a := by

  intro h1
  rcases h1 with h2 | h3 | h4
  · left
    apply btwn_reverse
    exact h2
  · right
    right
    apply btwn_reverse
    exact h3
  · right
    left
    apply btwn_reverse
    exact h4

theorem col_swap_ab {P: Type u} [Axioms P] {a b c : P}:
  Col a b c → Col b a c := by

  intro h1
  apply col_rotate_left
  apply col_reverse
  exact h1

theorem col_swap_bc {P: Type u} [Axioms P] {a b c : P}:
  Col a b c → Col a c b := by

  intro h1
  apply col_rotate_right
  apply col_reverse
  exact h1

/-
SST Theorem 4.12 (Collinearity if both leftmost points coincide)
Col aab
-/
theorem col_degen_left {P: Type u} [Axioms P] (a b : P):
  Col a a b := by

  left
  exact btwn_degen_left a b

/-
SST Theorem 4.13 (preservation of collinearity between congruent line segments)
Col abc ∧ (abc) ≡ (a'b'c') → Col a' b' c'
-/
theorem preserve_collinearity {P : Type u} [Axioms P] {a b c a' b' c' : P}:
  Col a b c → cong_gen #v[a, b, c] #v[a', b', c'] → Col a' b' c' := by

  intro h1 h2
  rcases h1 with h3 | h4 | h5
  · left
    exact preserve_betweenness h3 h2
  · have h6 := triangle_rotate_left h2
    right
    left
    exact preserve_betweenness h4 h6
  · have h8 := triangle_rotate_right h2
    right
    right
    exact preserve_betweenness h5 h8

/-
SST Theorem 4.14 (construct congruent collinear segment from existing one)
Col abc ∧ ab ≡ a'b' → ∃ c' (abc) ≡ (a'b'c')

We first prove the case for Babc in a lemma, as this result is re-used for Bbac
in the theorem
-/
lemma col_construct_abc {P: Type u}[Axioms P] {a b c a' b' : P}:
  btwn a b c → cong a b a' b' → ∃ c' : P, cong_gen #v[a, b, c] #v[a', b', c'] := by

  intro h1 h2
  obtain ⟨c', ⟨h3, h4⟩⟩ := segment_cons b' b c a'
  have h4': cong b c b' c' := by
    apply cong_symm
    exact h4
  have h5 : cong a c a' c' := by
    apply combine_segments a b c a' b' c'
    exact ⟨h1, h3, h2, h4'⟩
  have h6 : cong_gen #v[a, b, c] #v[a', b', c'] := by
    intro i j h7
    fin_cases i <;> fin_cases j <;>
    norm_num at h7
    all_goals assumption
  exact ⟨c', h6⟩

theorem col_construct {P: Type u}[Axioms P] {a b c a' b' : P}:
  Col a b c → cong a b a' b' → ∃ c' : P, cong_gen #v[a, b, c] #v[a', b', c'] := by

  intro h1 h2
  rcases h1 with h1a | h1b | h1c
  · exact col_construct_abc h1a h2
  · have h1b': btwn a c b := by
      apply btwn_reverse
      exact h1b
    obtain ⟨c', ⟨h2, h3⟩⟩ := copy_segment h1b' h2
    exact ⟨c', triangle_swap_bc h3⟩
  · have h1c': btwn b a c := by
      apply btwn_reverse
      exact h1c
    have h2': cong b a b' a' := by
      apply cong_comm_leftright
      exact h2
    obtain ⟨c', h3⟩ := col_construct_abc h1c' h2'
    exact ⟨c', triangle_swap_ab h3⟩

/-
SST Definition 4.15 (Five segment configuration)
FS (a  b  c  d ) :↔ Col a b c ∧ (abc) ≡ (a'b'c') ∧ ad ≡ a'd' ∧ bd ≡ b'd'
   (a' b' c' d')
-/
def FS {P: Type u}[Axioms P] (a b c d  a' b' c' d' : P) :=
  Col a b c ∧ cong_gen #v[a, b, c] #v[a', b', c'] ∧ cong a d a' d' ∧ cong b d b' d'

/-
SST Theorem 4.16 (Five segment theorem)
FS (a  b  c  d ) ∧ a ≠ b → cd ≡ c'd'
   (a' b' c' d')
-/
theorem FS_five_segment {P: Type u} [Axioms P] {a b c d a' b' c' d' : P}:
  FS a b c d a' b' c' d' → a ≠ b → cong c d c' d' := by

  unfold FS
  rintro ⟨h1, h2, h3, h4⟩  h5
  rcases h1 with h1a | h1b | h1c
  · have h6a : btwn a' b' c' := preserve_betweenness h1a h2
    have h7a : OFS a b c d a' b' c' d' := by
      unfold OFS
      exact ⟨h1a, h6a, h2 0 1 (by omega), h2 1 2 (by omega), h3, h4⟩
    apply OFS_five_segment a b c d a' b' c' d'
    exact ⟨h7a, h5⟩
  · have h2b := triangle_rotate_left h2
    have h6b : btwn b' c' a' := preserve_betweenness h1b h2b
    have h7b : IFS b c a d b' c' a' d' := by
      unfold IFS
      exact ⟨h1b, h6b, h2b 0 2 (by omega), h2b 1 2 (by omega), h4, h3⟩
    exact IFS_five_segment h7b
  · have h1c': btwn b a c := by
      apply btwn_reverse
      exact h1c
    have h2c := triangle_swap_ab h2
    have h6c : btwn b' a' c' := preserve_betweenness h1c' h2c
    have h7c : OFS b a c d b' a' c' d' := by
      unfold OFS
      exact ⟨h1c', h6c, h2c 0 1 (by omega), h2c 1 2 (by omega), h4, h3⟩
    apply OFS_five_segment b a c d b' a' c' d'
    exact ⟨h7c, Ne.symm h5⟩

/-
SST Theorem 4.17 (a line that is equidistant to two given points on
                  two points on the line is also equidistance to those
                  given points on other points of the line)
a ≠ b ∧ Col abc ∧ ap ≡ aq ∧ bp ≡ bq → cp ≡ cq
-/
theorem equidistant_line {P : Type u}[Axioms P] {a b c p q : P}:
  a ≠ b → Col a b c → cong a p a q → cong b p b q → cong c p c q := by

  intro h1 h2 h3 h4
  have h5 : FS a b c p a b c q := by
    unfold FS
    exact ⟨h2, cong_gen_rfl #v[a, b, c], h3, h4⟩
  exact FS_five_segment h5 h1

/-
SST Theorem 4.18 (a point on a line is uniquely determined by its
                  distances to two other points on the line)
a ≠ b ∧ Col abc ∧ ac ≡ a'c' ∧ bc ≡ b'c' → c = c'
-/
theorem unique_point_on_line {P: Type u}[Axioms P] {a b c c' : P}:
  a ≠ b → Col a b c → cong a c a c' → cong b c b c' → c = c' := by

  intro h1 h2 h3 h4
  have h5 : cong c c c c' := equidistant_line h1 h2 h3 h4
  apply cong_ident c c' c
  apply cong_symm
  exact h5

/-
SST Theorem 4.19 (relaxation of theorem 4.18 in case Bacb)
Bacb ∧ ac ≡ ac' ∧ bc ≡ bc' → c = c'
-/
theorem unique_point_on_line_segment {P: Type u}[Axioms P] {a b c c' : P}:
  btwn a c b → cong a c a c' → cong b c b c' → c = c' := by

  intro h2 h3 h4
  by_cases h1 : a ≠ b
  · have h2': Col a c b := by
      unfold Col
      left
      exact h2
    have h2'': Col a b c := col_swap_bc h2'
    exact unique_point_on_line h1 h2'' h3 h4
  · have h5 : a = b := not_ne_iff.mp h1
    rw [h5] at h2
    have h6 : b = c := btwn_ident b c h2
    rw [h6] at h4
    apply cong_ident c c' c
    apply cong_symm
    exact h4
