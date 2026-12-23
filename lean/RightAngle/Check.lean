module

public import RightAngle.Main

/-! # Checks of the definitions

Nothing here is used in the proof. These facts show that the words of `Defs.lean` mean what they
should: the number `s(p, q)` exists and is unique, a tree of `q` quads with `x` four-ways has
`q + 2 + x` exits, and `Good` is a real condition (a rainbow colouring that is not good). -/

@[expose] public section

namespace RightAngle
namespace Side
variable {ι : Type*}

def quads : Side ι → ℕ
  | quad a b c => a.quads + b.quads + c.quads + 1
  | _ => 0

theorem Way.mem {A : Side ι} {p : ι} {n : ℕ} (h : A.Way p n) : p ∈ A.exits := by
  induction h with
  | here p => simp [exits]
  | turn_a _ ih => simp [exits, ih]
  | straight _ ih => simp [exits, ih]
  | turn_c _ ih => simp [exits, ih]

theorem Between.mem {A : Side ι} {p q : ι} {n : ℕ} (h : A.Between p q n) :
    p ∈ A.exits ∧ q ∈ A.exits := by
  induction h with
  | in_a _ ih => simp [exits, ih]
  | in_b _ ih => simp [exits, ih]
  | in_c _ ih => simp [exits, ih]
  | ab h h' => simp [exits, h.mem, h'.mem]
  | ba h h' => simp [exits, h.mem, h'.mem]
  | bc h h' => simp [exits, h.mem, h'.mem]
  | cb h h' => simp [exits, h.mem, h'.mem]
  | ac h h' => simp [exits, h.mem, h'.mem]
  | ca h h' => simp [exits, h.mem, h'.mem]

theorem way_exists {A : Side ι} {p : ι} (h : p ∈ A.exits) : ∃ n, A.Way p n := by
  induction A with
  | closed => simp [exits] at h
  | exit q => simp only [exits, List.mem_singleton] at h; subst h; exact ⟨0, .here _⟩
  | quad a b c iha ihb ihc =>
    simp only [exits, List.mem_append] at h
    rcases h with h | h | h
    · obtain ⟨n, h⟩ := iha h; exact ⟨n, .turn_a h⟩
    · obtain ⟨n, h⟩ := ihb h; exact ⟨n + 1, .straight h⟩
    · obtain ⟨n, h⟩ := ihc h; exact ⟨n, .turn_c h⟩

theorem between_exists {A : Side ι} {p q : ι} (hp : p ∈ A.exits) (hq : q ∈ A.exits)
    (hpq : p ≠ q) : ∃ n, A.Between p q n := by
  induction A with
  | closed => simp [exits] at hp
  | exit r =>
    simp only [exits, List.mem_singleton] at hp hq
    exact absurd (hp.trans hq.symm) hpq
  | quad a b c iha ihb ihc =>
    simp only [exits, List.mem_append] at hp hq
    rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq
    · obtain ⟨n, h⟩ := iha hp hq; exact ⟨n, .in_a h⟩
    · obtain ⟨n, h⟩ := way_exists hp; obtain ⟨m, h'⟩ := way_exists hq; exact ⟨_, .ab h h'⟩
    · obtain ⟨n, h⟩ := way_exists hp; obtain ⟨m, h'⟩ := way_exists hq; exact ⟨_, .ac h h'⟩
    · obtain ⟨n, h⟩ := way_exists hp; obtain ⟨m, h'⟩ := way_exists hq; exact ⟨_, .ba h h'⟩
    · obtain ⟨n, h⟩ := ihb hp hq; exact ⟨n, .in_b h⟩
    · obtain ⟨n, h⟩ := way_exists hp; obtain ⟨m, h'⟩ := way_exists hq; exact ⟨_, .bc h h'⟩
    · obtain ⟨n, h⟩ := way_exists hp; obtain ⟨m, h'⟩ := way_exists hq; exact ⟨_, .ca h h'⟩
    · obtain ⟨n, h⟩ := way_exists hp; obtain ⟨m, h'⟩ := way_exists hq; exact ⟨_, .cb h h'⟩
    · obtain ⟨n, h⟩ := ihc hp hq; exact ⟨n, .in_c h⟩

/-- the names in the three parts of a quad are different -/
theorem nodup_quad {a b c : Side ι} (h : (quad a b c).exits.Nodup) :
    (a.exits.Nodup ∧ b.exits.Nodup ∧ c.exits.Nodup) ∧ (∀ p, p ∈ a.exits → p ∉ b.exits) ∧
      (∀ p, p ∈ a.exits → p ∉ c.exits) ∧ (∀ p, p ∈ b.exits → p ∉ c.exits) := by
  simp only [exits, List.nodup_append, List.mem_append] at h
  obtain ⟨h1, ⟨h2, h3, h4⟩, h5⟩ := h
  exact ⟨⟨h1, h2, h3⟩, fun p h h' => h5 p h p (Or.inl h') rfl,
    fun p h h' => h5 p h p (Or.inr h') rfl, fun p h h' => h4 p h p h' rfl⟩

theorem way_unique {A : Side ι} (hA : A.exits.Nodup) {p : ι} {n m : ℕ} (h : A.Way p n)
    (h' : A.Way p m) : n = m := by
  induction h generalizing m with
  | here p => cases h'; rfl
  | turn_a h ih =>
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := nodup_quad hA
    have := h.mem
    cases h' with
    | turn_a h' => exact ih h1 h'
    | straight h' => exact absurd h'.mem (h4 _ this)
    | turn_c h' => exact absurd h'.mem (h5 _ this)
  | straight h ih =>
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := nodup_quad hA
    have := h.mem
    cases h' with
    | turn_a h' => exact absurd this (h4 _ h'.mem)
    | straight h' => rw [ih h2 h']
    | turn_c h' => exact absurd h'.mem (h6 _ this)
  | turn_c h ih =>
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := nodup_quad hA
    have := h.mem
    cases h' with
    | turn_a h' => exact absurd this (h5 _ h'.mem)
    | straight h' => exact absurd this (h6 _ h'.mem)
    | turn_c h' => exact ih h3 h'

theorem between_unique {A : Side ι} (hA : A.exits.Nodup) {p q : ι} {n m : ℕ}
    (h : A.Between p q n) (h' : A.Between p q m) : n = m := by
  induction A generalizing n m with
  | closed => cases h
  | exit r => cases h
  | quad a b c iha ihb ihc =>
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := nodup_quad hA
    cases h with
    | in_a h =>
      have k := h.mem
      cases h' with
      | in_a h' => exact iha h1 h h'
      | in_b h' => exact absurd h'.mem.1 (h4 _ k.1)
      | in_c h' => exact absurd h'.mem.1 (h5 _ k.1)
      | ab w w' => exact absurd w'.mem (h4 _ k.2)
      | ba w w' => exact absurd w.mem (h4 _ k.1)
      | bc w w' => exact absurd w.mem (h4 _ k.1)
      | cb w w' => exact absurd w.mem (h5 _ k.1)
      | ac w w' => exact absurd w'.mem (h5 _ k.2)
      | ca w w' => exact absurd w.mem (h5 _ k.1)
    | in_b h =>
      have k := h.mem
      cases h' with
      | in_a h' => exact absurd k.1 (h4 _ h'.mem.1)
      | in_b h' => exact ihb h2 h h'
      | in_c h' => exact absurd h'.mem.1 (h6 _ k.1)
      | ab w w' => exact absurd k.1 (h4 _ w.mem)
      | ba w w' => exact absurd k.2 (h4 _ w'.mem)
      | bc w w' => exact absurd w'.mem (h6 _ k.2)
      | cb w w' => exact absurd w.mem (h6 _ k.1)
      | ac w w' => exact absurd k.1 (h4 _ w.mem)
      | ca w w' => exact absurd w.mem (h6 _ k.1)
    | in_c h =>
      have k := h.mem
      cases h' with
      | in_a h' => exact absurd k.1 (h5 _ h'.mem.1)
      | in_b h' => exact absurd k.1 (h6 _ h'.mem.1)
      | in_c h' => exact ihc h3 h h'
      | ab w w' => exact absurd k.1 (h5 _ w.mem)
      | ba w w' => exact absurd k.1 (h6 _ w.mem)
      | bc w w' => exact absurd k.1 (h6 _ w.mem)
      | cb w w' => exact absurd k.2 (h6 _ w'.mem)
      | ac w w' => exact absurd k.1 (h5 _ w.mem)
      | ca w w' => exact absurd k.2 (h5 _ w'.mem)
    | ab u u' =>
      have k := u.mem
      have k' := u'.mem
      cases h' with
      | in_a h' => exact absurd k' (h4 _ h'.mem.2)
      | in_b h' => exact absurd h'.mem.1 (h4 _ k)
      | in_c h' => exact absurd h'.mem.1 (h5 _ k)
      | ab w w' => rw [way_unique h1 u w, way_unique h2 u' w']
      | ba w w' => exact absurd w.mem (h4 _ k)
      | bc w w' => exact absurd w.mem (h4 _ k)
      | cb w w' => exact absurd w.mem (h5 _ k)
      | ac w w' => exact absurd w'.mem (h6 _ k')
      | ca w w' => exact absurd w.mem (h5 _ k)
    | ba u u' =>
      have k := u.mem
      have k' := u'.mem
      cases h' with
      | in_a h' => exact absurd k (h4 _ h'.mem.1)
      | in_b h' => exact absurd h'.mem.2 (h4 _ k')
      | in_c h' => exact absurd h'.mem.1 (h6 _ k)
      | ab w w' => exact absurd k (h4 _ w.mem)
      | ba w w' => rw [way_unique h2 u w, way_unique h1 u' w']
      | bc w w' => exact absurd w'.mem (h5 _ k')
      | cb w w' => exact absurd w.mem (h6 _ k)
      | ac w w' => exact absurd k (h4 _ w.mem)
      | ca w w' => exact absurd w.mem (h6 _ k)
    | bc u u' =>
      have k := u.mem
      have k' := u'.mem
      cases h' with
      | in_a h' => exact absurd k (h4 _ h'.mem.1)
      | in_b h' => exact absurd k' (h6 _ h'.mem.2)
      | in_c h' => exact absurd h'.mem.1 (h6 _ k)
      | ab w w' => exact absurd k (h4 _ w.mem)
      | ba w w' => exact absurd k' (h5 _ w'.mem)
      | bc w w' => rw [way_unique h2 u w, way_unique h3 u' w']
      | cb w w' => exact absurd w.mem (h6 _ k)
      | ac w w' => exact absurd k (h4 _ w.mem)
      | ca w w' => exact absurd w.mem (h6 _ k)
    | cb u u' =>
      have k := u.mem
      have k' := u'.mem
      cases h' with
      | in_a h' => exact absurd k (h5 _ h'.mem.1)
      | in_b h' => exact absurd k (h6 _ h'.mem.1)
      | in_c h' => exact absurd h'.mem.2 (h6 _ k')
      | ab w w' => exact absurd k (h5 _ w.mem)
      | ba w w' => exact absurd k (h6 _ w.mem)
      | bc w w' => exact absurd k (h6 _ w.mem)
      | cb w w' => rw [way_unique h3 u w, way_unique h2 u' w']
      | ac w w' => exact absurd k (h5 _ w.mem)
      | ca w w' => exact absurd k' (h4 _ w'.mem)
    | ac u u' =>
      have k := u.mem
      have k' := u'.mem
      cases h' with
      | in_a h' => exact absurd k' (h5 _ h'.mem.2)
      | in_b h' => exact absurd h'.mem.1 (h4 _ k)
      | in_c h' => exact absurd h'.mem.1 (h5 _ k)
      | ab w w' => exact absurd k' (h6 _ w'.mem)
      | ba w w' => exact absurd w.mem (h4 _ k)
      | bc w w' => exact absurd w.mem (h4 _ k)
      | cb w w' => exact absurd w.mem (h5 _ k)
      | ac w w' => rw [way_unique h1 u w, way_unique h3 u' w']
      | ca w w' => exact absurd w.mem (h5 _ k)
    | ca u u' =>
      have k := u.mem
      have k' := u'.mem
      cases h' with
      | in_a h' => exact absurd k (h5 _ h'.mem.1)
      | in_b h' => exact absurd k (h6 _ h'.mem.1)
      | in_c h' => exact absurd h'.mem.2 (h5 _ k')
      | ab w w' => exact absurd k (h5 _ w.mem)
      | ba w w' => exact absurd k (h6 _ w.mem)
      | bc w w' => exact absurd k (h6 _ w.mem)
      | cb w w' => exact absurd w'.mem (h4 _ k')
      | ac w w' => exact absurd k (h5 _ w.mem)
      | ca w w' => rw [way_unique h3 u w, way_unique h1 u' w']

/-- The number of exits behind a side. -/
theorem exits_length {A : Side ι} : ∀ {d : ℕ}, A.AtMostOneClosed d →
    (A.exits.length + A.isClosed = 1 ∧ A.quads = 0 ∧ A.fourWays d = 0) ∨
      (A.isClosed = 0 ∧ 0 < A.quads ∧ A.exits.length = A.quads + 1 + A.fourWays d + d) := by
  induction A with
  | closed => intro d _; left; simp [exits, isClosed, quads, fourWays]
  | exit p => intro d _; left; simp [exits, isClosed, quads, fourWays]
  | quad a b c iha ihb ihc =>
    intro d h
    right
    obtain ⟨h0, h1, h2, h3⟩ := h
    have ka := iha h1
    have kb := ihb h2
    have kc := ihc h3
    simp only [exits, quads, fourWays, List.length_append, Side.isClosed_quad]
    refine ⟨trivial, by omega, ?_⟩
    split_ifs with h4 <;> omega

end Side

namespace QuadTree
variable {ι : Type*}

/-- `s(p, q)` is well defined. -/
theorem between_unique {K : QuadTree ι} (hK : K.exits.Nodup) {p q : ι} {n m : ℕ}
    (h : K.Between p q n) (h' : K.Between p q m) : n = m := by
  simp only [exits, List.nodup_append] at hK
  obtain ⟨h1, h2, h3⟩ := hK
  have h4 : ∀ p, p ∈ K.one.exits → p ∉ K.two.exits := fun p hp hp' => h3 p hp p hp' rfl
  cases h with
  | in_one h =>
    have k := h.mem
    cases h' with
    | in_one h' => exact Side.between_unique h1 h h'
    | in_two h' => exact absurd h'.mem.1 (h4 _ k.1)
    | across w w' => exact absurd w'.mem (h4 _ k.2)
    | back w w' => exact absurd w.mem (h4 _ k.1)
  | in_two h =>
    have k := h.mem
    cases h' with
    | in_one h' => exact absurd k.1 (h4 _ h'.mem.1)
    | in_two h' => exact Side.between_unique h2 h h'
    | across w w' => exact absurd k.1 (h4 _ w.mem)
    | back w w' => exact absurd k.2 (h4 _ w'.mem)
  | across u u' =>
    have k := u.mem
    have k' := u'.mem
    cases h' with
    | in_one h' => exact absurd k' (h4 _ h'.mem.2)
    | in_two h' => exact absurd h'.mem.1 (h4 _ k)
    | across w w' => rw [Side.way_unique h1 u w, Side.way_unique h2 u' w']
    | back w w' => exact absurd w.mem (h4 _ k)
  | back u u' =>
    have k := u.mem
    have k' := u'.mem
    cases h' with
    | in_one h' => exact absurd k (h4 _ h'.mem.1)
    | in_two h' => exact absurd h'.mem.2 (h4 _ k')
    | across w w' => exact absurd k (h4 _ w.mem)
    | back w w' => rw [Side.way_unique h2 u w, Side.way_unique h1 u' w']

theorem between_exists {K : QuadTree ι} {p q : ι} (hp : p ∈ K.exits) (hq : q ∈ K.exits)
    (hpq : p ≠ q) : ∃ n, K.Between p q n := by
  simp only [exits, List.mem_append] at hp hq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · obtain ⟨n, h⟩ := Side.between_exists hp hq hpq; exact ⟨n, .in_one h⟩
  · obtain ⟨n, h⟩ := Side.way_exists hp; obtain ⟨m, h'⟩ := Side.way_exists hq
    exact ⟨_, .across h h'⟩
  · obtain ⟨n, h⟩ := Side.way_exists hp; obtain ⟨m, h'⟩ := Side.way_exists hq
    exact ⟨_, .back h h'⟩
  · obtain ⟨n, h⟩ := Side.between_exists hp hq hpq; exact ⟨n, .in_two h⟩

/-- Section 1: a tree of `q >= 1` quads, `x` of them four-ways, has `q + 2 + x` exits. -/
theorem exits_length {K : QuadTree ι} (h : K.AtMostOneClosed) (h1 : 0 < K.one.quads) :
    K.exits.length = K.one.quads + K.two.quads + 2 + K.fourWays := by
  have ka := Side.exits_length h.1
  have kb := Side.exits_length h.2
  simp only [exits, fourWays, List.length_append]
  omega

end QuadTree

/-! ## A rainbow colouring that is not good -/

/-- two cubic quads, side to side; the exits are 0, 1, 2, 3 counterclockwise -/
def twoQuads : QuadTree ℕ := ⟨.quad (.exit 0) (.exit 1) .closed, .quad (.exit 2) (.exit 3) .closed⟩

def badColours : ℕ → Finset Col
  | 0 => {(1, 0), (0, 1)}
  | 1 => {(1, 1), (1, 0)}
  | 2 => {(1, 1), (0, 0)}
  | _ => {(1, 0), (1, 1)}

theorem badColours_rainbow : twoQuads.Rainbow badColours := by
  refine ⟨(0, 0), (0, 1), by decide, ⟨(1, 0), (1, 1), by decide, rfl, rfl, trivial⟩,
    ⟨(1, 1), (1, 0), by decide, rfl, rfl, trivial⟩⟩

/-- The block {0, 2}: its two exits have the same axis, but `Rt = -1`. -/
theorem badColours_not_good : ¬ twoQuads.Good badColours {0, 2} := by
  have h02 : (badColours 2) = (badColours 0)ᶜ := by decide +kernel
  have hne : badColours 2 ≠ badColours 0 := by decide +kernel
  have hax : ∀ p ∈ ({0, 2} : Finset ℕ), ∀ q ∈ ({0, 2} : Finset ℕ),
      SameAxis (badColours p) (badColours q) := by
    intro p hp q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr h02
    · right; rw [h02, compl_compl]
    · exact Or.inl rfl
  have hn : twoQuads.exits.Nodup := by decide
  rintro (⟨p, hp, h⟩ | ⟨p, hp, q, hq, hpq, _, _, n, h1, h2⟩)
  · classical
    rw [Finset.filter_true_of_mem (hax p hp)] at h
    exact absurd h (by decide +kernel)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact hpq rfl
    · have h3 : twoQuads.Between 0 2 (0 + 0) := .across (.turn_a (.here 0)) (.turn_a (.here 2))
      rw [QuadTree.between_unique hn h1 h3] at h2
      exact hne (by simpa using h2)
    · have h3 : twoQuads.Between 2 0 (0 + 0) := .back (.turn_a (.here 2)) (.turn_a (.here 0))
      rw [QuadTree.between_unique hn h1 h3] at h2
      exact hne (by simpa using h2.symm)
    · exact hpq rfl

/-- The assumptions of Theorem 1 can be met with a four-way: one quad with four exits. -/
example : ∃ g, (QuadTree.mk (.quad (.exit 0) (.exit 1) (.exit 2)) (.exit 3)).Rainbow g ∧
    ∀ b, ((QuadTree.mk (.quad (.exit 0) (.exit 1) (.exit 2)) (.exit 3)).block
      (fun _ : ℕ => ()) b).Nonempty →
      (QuadTree.mk (.quad (.exit 0) (.exit 1) (.exit 2)) (.exit 3)).Good g
        ((QuadTree.mk (.quad (.exit 0) (.exit 1) (.exit 2)) (.exit 3)).block
          (fun _ : ℕ => ()) b) := by
  refine one_four_way ℕ Unit _ _ (by decide) ?_ (by decide) (fun b => ?_) (fun _ _ _ _ _ _ _ => rfl)
  · exact ⟨by simp [Side.AtMostOneClosed, Side.isClosed], trivial⟩
  · have : (QuadTree.mk (.quad (.exit 0) (.exit 1) (.exit 2)) (.exit 3)).block
        (fun _ : ℕ => ()) b = {0, 1, 2, 3} := by
      ext x
      simp [QuadTree.block, QuadTree.exits, Side.exits]
    rw [this]
    decide

end RightAngle
