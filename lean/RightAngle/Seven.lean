module

public import RightAngle.Main
public import RightAngle.Check

/-! # Proposition 7 for a `QuadTree`

`one_four_way` is about quads with at most one closed side and blocks of even size. Here quads may
have more closed sides and blocks may be odd (an odd block is always good). Trick: at a side that
is closed but should not be, and at one exit of every odd block, an extra quad with two exits is
put; its two exits are a block of their own (`graft`, `fix`). -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle

/-- names of the exits: the old ones, and two for every place (address) of an extra quad -/
abbrev Nm (ι : Type) := ι ⊕ (List (Fin 3) × Bool)

namespace Side
variable {ι : Type}

def graft (π : List (Fin 3)) : Side (Nm ι) :=
  .quad (.exit (.inr (π, false))) (.exit (.inr (π, true))) .closed

/-- `stay`: this side may stay closed. `d`: the side of entry of the quad is closed. -/
def fix (keep : ι → Prop) : List (Fin 3) → ℕ → Prop → Side ι → Side (Nm ι)
  | π, _, stay, closed => if stay then closed else graft π
  | π, _, _, exit p => if keep p then exit (.inl p) else graft π
  | π, d, _, quad a b c => quad (fix keep (0 :: π) 0 (d = 0) a)
      (fix keep (1 :: π) 0 (d = 0 ∧ a.isClosed = 0) b)
      (fix keep (2 :: π) 0 (d = 0 ∧ a.isClosed = 0 ∧ b.isClosed = 0) c)

variable {keep : ι → Prop}

theorem isClosed_fix (A : Side ι) (π : List (Fin 3)) (d : ℕ) (st : Prop) :
    (A.fix keep π d st).isClosed = if st then A.isClosed else 0 := by
  cases A with
  | closed => unfold fix; split_ifs <;> rfl
  | exit p => unfold fix; split_ifs <;> rfl
  | quad a b c => simp [fix, isClosed]

theorem isClosed_le (A : Side ι) : A.isClosed ≤ 1 := by cases A <;> simp [isClosed]

theorem closed_graft (π : List (Fin 3)) : (graft π : Side (Nm ι)).AtMostOneClosed 0 := by
  simp [graft, AtMostOneClosed, isClosed]

theorem four_graft (π : List (Fin 3)) (d : ℕ) : (graft π : Side (Nm ι)).fourWays d = 0 := by
  simp [graft, fourWays, isClosed]

theorem closed_fix (A : Side ι) : ∀ (π : List (Fin 3)) (d : ℕ) (st : Prop), d ≤ 1 →
    (d = 0 ∨ ∃ a b c, A = quad a b c) → (A.fix keep π d st).AtMostOneClosed d := by
  induction A with
  | closed =>
    intro π d st _ h; unfold fix
    rcases h with rfl | ⟨a, b, c, h⟩
    · split_ifs with h1
      · trivial
      · exact closed_graft π
    · cases h
  | exit p =>
    intro π d st hd h; unfold fix
    rcases h with rfl | ⟨a, b, c, h⟩
    · split_ifs with h1
      · trivial
      · exact closed_graft π
    · cases h
  | quad a b c iha ihb ihc =>
    intro π d st hd _
    refine ⟨?_, iha _ _ _ (by omega) (Or.inl rfl), ihb _ _ _ (by omega) (Or.inl rfl),
      ihc _ _ _ (by omega) (Or.inl rfl)⟩
    simp only [isClosed_fix]
    have h1 := a.isClosed_le
    have h2 := b.isClosed_le
    have h3 := c.isClosed_le
    split_ifs <;> omega

theorem four_fix (A : Side ι) : ∀ (π : List (Fin 3)) (d : ℕ) (st : Prop),
    (A.fix keep π d st).fourWays d = A.fourWays d := by
  induction A with
  | closed => intro π d st; unfold fix; split_ifs <;> simp [four_graft, fourWays]
  | exit p => intro π d st; unfold fix; split_ifs <;> simp [four_graft, fourWays]
  | quad a b c iha ihb ihc =>
    intro π d st
    simp only [fix, fourWays, iha, ihb, ihc, isClosed_fix]
    congr 1
    have h1 := a.isClosed_le
    have h2 := b.isClosed_le
    have h3 := c.isClosed_le
    split_ifs <;> first | rfl | (exfalso; omega)

theorem names_fix (A : Side ι) : ∀ (π : List (Fin 3)) (d : ℕ) (st : Prop),
    ∀ x ∈ (A.fix keep π d st).exits, (∃ p ∈ A.exits, keep p ∧ x = .inl p) ∨
      ∃ π' b, x = .inr (π', b) ∧ π <:+ π' := by
  have hg : ∀ π : List (Fin 3), ∀ x ∈ (graft π : Side (Nm ι)).exits,
      ∃ π' b, x = .inr (π', b) ∧ π <:+ π' := by
    intro π x hx
    simp only [graft, exits, List.append_nil, List.mem_append, List.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨π, false, rfl, List.suffix_refl _⟩
    · exact ⟨π, true, rfl, List.suffix_refl _⟩
  induction A with
  | closed =>
    intro π d st x hx; unfold fix at hx
    split_ifs at hx
    · simp [exits] at hx
    · exact Or.inr (hg π x hx)
  | exit p =>
    intro π d st x hx; unfold fix at hx
    split_ifs at hx with h
    · simp only [exits, List.mem_singleton] at hx
      exact Or.inl ⟨p, by simp [exits], h, hx⟩
    · exact Or.inr (hg π x hx)
  | quad a b c iha ihb ihc =>
    intro π d st x hx
    simp only [fix, exits, List.mem_append] at hx ⊢
    rcases hx with hx | hx | hx
    · rcases iha _ _ _ x hx with ⟨p, h1, h2, h3⟩ | ⟨π', b', h1, h2⟩
      · exact Or.inl ⟨p, Or.inl h1, h2, h3⟩
      · exact Or.inr ⟨π', b', h1, (List.suffix_cons _ _).trans h2⟩
    · rcases ihb _ _ _ x hx with ⟨p, h1, h2, h3⟩ | ⟨π', b', h1, h2⟩
      · exact Or.inl ⟨p, Or.inr (Or.inl h1), h2, h3⟩
      · exact Or.inr ⟨π', b', h1, (List.suffix_cons _ _).trans h2⟩
    · rcases ihc _ _ _ x hx with ⟨p, h1, h2, h3⟩ | ⟨π', b', h1, h2⟩
      · exact Or.inl ⟨p, Or.inr (Or.inr h1), h2, h3⟩
      · exact Or.inr ⟨π', b', h1, (List.suffix_cons _ _).trans h2⟩

theorem suffix_ne {π π' : List (Fin 3)} {i j : Fin 3} (hij : i ≠ j) (h : (i :: π) <:+ π')
    (h' : (j :: π) <:+ π') : False := by
  have h1 := (List.suffix_of_suffix_length_le h h' (by simp)).eq_of_length (by simp)
  exact hij (List.cons.inj h1).1

theorem names_disj {A B : Side ι} {π : List (Fin 3)} {i j : Fin 3} (hij : i ≠ j)
    (h : ∀ p ∈ A.exits, p ∉ B.exits) {d d' : ℕ} {st st' : Prop} :
    ∀ x ∈ (A.fix keep (i :: π) d st).exits, ∀ y ∈ (B.fix keep (j :: π) d' st').exits, x ≠ y := by
  rintro x hx _ hy rfl
  rcases names_fix A _ _ _ x hx with ⟨p, h1, _, h3⟩ | ⟨π', b, h1, h2⟩ <;>
    rcases names_fix B _ _ _ x hy with ⟨q, h4, _, h6⟩ | ⟨π'', b', h4, h5⟩
  · rw [h3] at h6; exact h p h1 (Sum.inl.inj h6 ▸ h4)
  · rw [h3] at h4; cases h4
  · rw [h1] at h6; cases h6
  · rw [h1] at h4
    have := Sum.inr.inj h4
    rw [← (Prod.mk.inj this).1] at h5
    exact suffix_ne hij h2 h5

theorem addr_disj {A B : Side ι} {π : List (Fin 3)} {i j : Fin 3} (hij : i ≠ j) {d d' : ℕ}
    {st st' : Prop} {π' : List (Fin 3)} {b b' : Bool}
    (h : (.inr (π', b) : Nm ι) ∈ (A.fix keep (i :: π) d st).exits)
    (h' : (.inr (π', b') : Nm ι) ∈ (B.fix keep (j :: π) d' st').exits) : False := by
  rcases names_fix A _ _ _ _ h with ⟨p, _, _, h3⟩ | ⟨π1, b1, h1, h2⟩
  · cases h3
  rcases names_fix B _ _ _ _ h' with ⟨p, _, _, h3⟩ | ⟨π2, b2, h3, h4⟩
  · cases h3
  rw [← (Prod.mk.inj (Sum.inr.inj h1)).1] at h2
  rw [← (Prod.mk.inj (Sum.inr.inj h3)).1] at h4
  exact suffix_ne hij h2 h4

theorem nodup_fix (A : Side ι) : ∀ (π : List (Fin 3)) (d : ℕ) (st : Prop), A.exits.Nodup →
    (A.fix keep π d st).exits.Nodup := by
  have hg : ∀ π : List (Fin 3), (graft π : Side (Nm ι)).exits.Nodup := by
    intro π; simp [graft, exits]
  induction A with
  | closed => intro π d st _; unfold fix; split_ifs; exacts [by simp [exits], hg π]
  | exit p => intro π d st _; unfold fix; split_ifs; exacts [by simp [exits], hg π]
  | quad a b c iha ihb ihc =>
    intro π d st h
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := nodup_quad h
    simp only [fix, exits, List.nodup_append, List.mem_append]
    refine ⟨iha _ _ _ h1, ⟨ihb _ _ _ h2, ihc _ _ _ h3, names_disj (by decide) h6⟩, ?_⟩
    rintro x hx y (hy | hy)
    · exact names_disj (by decide) h4 x hx y hy
    · exact names_disj (by decide) h5 x hx y hy

/-- the two exits of an extra quad are neighbours in the list -/
def NoMid (l : List (Nm ι)) : Prop :=
  ∀ π b b' y, ¬ [(.inr (π, b) : Nm ι), y, .inr (π, b')].Sublist l

theorem NoMid.append {l l' : List (Nm ι)} (h : NoMid l) (h' : NoMid l')
    (hd : ∀ π b b', (.inr (π, b) : Nm ι) ∈ l → (.inr (π, b') : Nm ι) ∈ l' → False) :
    NoMid (l ++ l') := by
  intro π b b' y hs
  rw [List.sublist_append_iff] at hs
  obtain ⟨u, v, h1, h2, h3⟩ := hs
  match u, h1 with
  | [], h1 => simp only [List.nil_append] at h1; subst h1; exact h' _ _ _ _ h3
  | [x], h1 =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact hd π b b' (h2.subset (by simp)) (h3.subset (by simp))
  | [x, z], h1 =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    exact hd π b b' (h2.subset (by simp)) (h3.subset (by simp))
  | [x, z, w], h1 =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
    exact h _ _ _ _ h2
  | _ :: _ :: _ :: _ :: _, h1 => simp at h1

theorem noMid_fix (A : Side ι) : ∀ (π : List (Fin 3)) (d : ℕ) (st : Prop),
    NoMid (A.fix keep π d st).exits := by
  have hg : ∀ π : List (Fin 3), NoMid (graft π : Side (Nm ι)).exits := by
    intro π π' b b' y hs
    have := hs.length_le
    simp [graft, exits] at this
  have h1 : ∀ x : Nm ι, NoMid [x] := by
    intro x π' b b' y hs
    have := hs.length_le
    simp at this
  have h0 : NoMid ([] : List (Nm ι)) := by
    intro π' b b' y hs
    have := hs.length_le
    simp at this
  induction A with
  | closed => intro π d st; unfold fix; split_ifs; exacts [h0, hg π]
  | exit p => intro π d st; unfold fix; split_ifs; exacts [h1 _, hg π]
  | quad a b c iha ihb ihc =>
    intro π d st
    simp only [fix, exits]
    refine (iha _ _ _).append ((ihb _ _ _).append (ihc _ _ _) ?_) ?_
    · intro π' x x' h h'; exact addr_disj (by decide) h h'
    · intro π' x x' h h'
      rcases List.mem_append.1 h' with h' | h'
      · exact addr_disj (by decide) h h'
      · exact addr_disj (by decide) h h'

theorem pair_fix (A : Side ι) : ∀ (π : List (Fin 3)) (d : ℕ) (st : Prop) (π' : List (Fin 3)),
    (.inr (π', false) : Nm ι) ∈ (A.fix keep π d st).exits ↔
      (.inr (π', true) : Nm ι) ∈ (A.fix keep π d st).exits := by
  have hg : ∀ π π' : List (Fin 3), (.inr (π', false) : Nm ι) ∈ (graft π : Side (Nm ι)).exits ↔
      (.inr (π', true) : Nm ι) ∈ (graft π : Side (Nm ι)).exits := by
    intro π π'; simp [graft, exits]
  induction A with
  | closed => intro π d st π'; unfold fix; split_ifs; exacts [by simp [exits], hg π π']
  | exit p => intro π d st π'; unfold fix; split_ifs; exacts [by simp [exits], hg π π']
  | quad a b c iha ihb ihc =>
    intro π d st π'
    simp only [fix, exits, List.mem_append, iha, ihb, ihc]

theorem old_fix (A : Side ι) : ∀ (π : List (Fin 3)) (d : ℕ) (st : Prop),
    (A.fix keep π d st).exits.filterMap Sum.getLeft? = A.exits.filter fun p => decide (keep p) := by
  have hg : ∀ π : List (Fin 3), (graft π : Side (Nm ι)).exits.filterMap Sum.getLeft? = [] := by
    intro π; simp [graft, exits]
  induction A with
  | closed => intro π d st; unfold fix; split_ifs; exacts [by simp [exits], by rw [hg]; simp [exits]]
  | exit p =>
    intro π d st; unfold fix; split_ifs with h
    · simp [exits, h]
    · rw [hg]; simp [exits, h]
  | quad a b c iha ihb ihc =>
    intro π d st
    simp only [fix, exits, List.filterMap_append, List.filter_append, iha, ihb, ihc]

theorem way_fix (A : Side ι) : ∀ (π : List (Fin 3)) (d : ℕ) (st : Prop) (p : ι) (n : ℕ),
    (A.fix keep π d st).Way (.inl p) n → A.Way p n := by
  have hg : ∀ (π : List (Fin 3)) (p : ι) (n : ℕ), ¬ (graft π : Side (Nm ι)).Way (.inl p) n := by
    intro π p n h
    have := h.mem
    simp [graft, exits] at this
  induction A with
  | closed =>
    intro π d st p n h; unfold fix at h; split_ifs at h
    · cases h
    · exact (hg _ _ _ h).elim
  | exit q =>
    intro π d st p n h; unfold fix at h; split_ifs at h
    · cases h; exact .here _
    · exact (hg _ _ _ h).elim
  | quad a b c iha ihb ihc =>
    intro π d st p n h
    simp only [fix] at h
    cases h with
    | turn_a h => exact .turn_a (iha _ _ _ _ _ h)
    | straight h => exact .straight (ihb _ _ _ _ _ h)
    | turn_c h => exact .turn_c (ihc _ _ _ _ _ h)

theorem between_fix (A : Side ι) : ∀ (π : List (Fin 3)) (d : ℕ) (st : Prop) (p q : ι) (n : ℕ),
    (A.fix keep π d st).Between (.inl p) (.inl q) n → A.Between p q n := by
  have hg : ∀ (π : List (Fin 3)) (p q : ι) (n : ℕ),
      ¬ (graft π : Side (Nm ι)).Between (.inl p) (.inl q) n := by
    intro π p q n h
    have := h.mem.1
    simp [graft, exits] at this
  induction A with
  | closed =>
    intro π d st p q n h; unfold fix at h; split_ifs at h
    · cases h
    · exact (hg _ _ _ _ h).elim
  | exit r =>
    intro π d st p q n h; unfold fix at h; split_ifs at h
    · cases h
    · exact (hg _ _ _ _ h).elim
  | quad a b c iha ihb ihc =>
    intro π d st p q n h
    simp only [fix] at h
    cases h with
    | in_a h => exact .in_a (iha _ _ _ _ _ _ h)
    | in_b h => exact .in_b (ihb _ _ _ _ _ _ h)
    | in_c h => exact .in_c (ihc _ _ _ _ _ _ h)
    | ab h h' => exact .ab (way_fix _ _ _ _ _ _ h) (way_fix _ _ _ _ _ _ h')
    | ba h h' => exact .ba (way_fix _ _ _ _ _ _ h) (way_fix _ _ _ _ _ _ h')
    | bc h h' => exact .bc (way_fix _ _ _ _ _ _ h) (way_fix _ _ _ _ _ _ h')
    | cb h h' => exact .cb (way_fix _ _ _ _ _ _ h) (way_fix _ _ _ _ _ _ h')
    | ac h h' => exact .ac (way_fix _ _ _ _ _ _ h) (way_fix _ _ _ _ _ _ h')
    | ca h h' => exact .ca (way_fix _ _ _ _ _ _ h) (way_fix _ _ _ _ _ _ h')

theorem Rainbow.congr {κ : Type*} {A : Side κ} : ∀ {u v : Col} {g g' : κ → Finset Col},
    A.Rainbow u v g → (∀ p ∈ A.exits, g' p = g p) → A.Rainbow u v g' := by
  induction A with
  | closed => intros; trivial
  | exit p => intro u v g g' h h'; exact (h' p (by simp [exits])).trans h
  | quad a b c iha ihb ihc =>
    intro u v g g' h h'
    obtain ⟨x, y, h1, h2, h3, h4⟩ := h
    simp only [exits, List.mem_append] at h'
    exact ⟨x, y, h1, iha h2 fun p hp => h' p (Or.inl hp),
      ihb h3 fun p hp => h' p (Or.inr (Or.inl hp)), ihc h4 fun p hp => h' p (Or.inr (Or.inr hp))⟩

theorem rainbow_fix (A : Side ι) : ∀ (π : List (Fin 3)) (d : ℕ) (st : Prop) (u v : Col)
    (g' : Nm ι → Finset Col), A.exits.Nodup → (A.fix keep π d st).Rainbow u v g' →
      ∃ g, A.Rainbow u v g ∧ ∀ p ∈ A.exits, keep p → g p = g' (.inl p) := by
  induction A with
  | closed => intro π d st u v g' _ _; exact ⟨fun _ => ∅, trivial, by simp [exits]⟩
  | exit p =>
    intro π d st u v g' _ h
    refine ⟨fun _ => {u, v}, rfl, ?_⟩
    intro q hq hk
    simp only [exits, List.mem_singleton] at hq
    subst hq
    unfold fix at h
    rw [ite_eq_left hk] at h
    exact h.symm
  | quad a b c iha ihb ihc =>
    intro π d st u v g' hn h
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := nodup_quad hn
    simp only [fix] at h
    obtain ⟨x, y, hxy, ha, hb, hc⟩ := h
    obtain ⟨ga, ra, ea⟩ := iha _ _ _ _ _ _ h1 ha
    obtain ⟨gb, rb, eb⟩ := ihb _ _ _ _ _ _ h2 hb
    obtain ⟨gc, rc, ec⟩ := ihc _ _ _ _ _ _ h3 hc
    refine ⟨fun p => if p ∈ a.exits then ga p else if p ∈ b.exits then gb p else gc p,
      ⟨x, y, hxy, ra.congr ?_, rb.congr ?_, rc.congr ?_⟩, ?_⟩
    · intro p hp; simp [hp]
    · intro p hp
      have : p ∉ a.exits := fun h => h4 p h hp
      simp [hp, this]
    · intro p hp
      have h7 : p ∉ a.exits := fun h => h5 p h hp
      have h8 : p ∉ b.exits := fun h => h6 p h hp
      simp [h7, h8]
    · intro p hp hk
      simp only [exits, List.mem_append] at hp
      by_cases h7 : p ∈ a.exits
      · simp only [h7, ite_true]; exact ea p h7 hk
      · by_cases h8 : p ∈ b.exits
        · simp only [h7, h8, ite_false, ite_true]; exact eb p h8 hk
        · simp only [h7, h8, ite_false]; exact ec p (by tauto) hk

end Side

namespace QuadTree
variable {ι β : Type}

/-- **Proposition 7 for a `QuadTree`**: any number of closed sides at a quad, at most one quad
without closed side; the blocks do not cross. Some rainbow colouring is good for all blocks of even
size. (One of the two sides of the cut is a quad.) -/
theorem prop7 (a b c B : Side ι) (blk : ι → β)
    (hn : (QuadTree.mk (.quad a b c) B).exits.Nodup)
    (h4 : (QuadTree.mk (.quad a b c) B).fourWays ≤ 1)
    (hnc : (QuadTree.mk (.quad a b c) B).NonCrossing blk) :
    ∃ g, (QuadTree.mk (.quad a b c) B).Rainbow g ∧
      ∀ x, ((QuadTree.mk (.quad a b c) B).block blk x).Nonempty →
        Even ((QuadTree.mk (.quad a b c) B).block blk x).card →
          (QuadTree.mk (.quad a b c) B).Good g ((QuadTree.mk (.quad a b c) B).block blk x) := by
  set A : Side ι := .quad a b c with hA
  set K : QuadTree ι := ⟨A, B⟩ with hK
  -- one exit of every odd block gets an extra quad
  obtain ⟨keep, hkd⟩ : ∃ keep : ι → Prop, ∀ p, keep p ↔ ¬ (Odd (K.block blk (blk p)).card ∧
      ∃ h : (K.block blk (blk p)).Nonempty, p = h.choose) := ⟨_, fun _ => Iff.rfl⟩
  let K' : QuadTree (Nm ι) := ⟨A.fix keep [0] B.isClosed True, B.fix keep [1] 0 True⟩
  let blk' : Nm ι → β ⊕ List (Fin 3) := Sum.map blk Prod.fst
  have hnA : A.exits.Nodup := (List.nodup_append.1 hn).1
  have hnB : B.exits.Nodup := (List.nodup_append.1 hn).2.1
  have hnAB : ∀ p ∈ A.exits, p ∉ B.exits := fun p h h' => (List.nodup_append.1 hn).2.2 p h p h' rfl
  have cA : (A.fix keep [0] B.isClosed True).isClosed = 0 := by
    rw [Side.isClosed_fix]; simp [hA, Side.isClosed]
  have cB : (B.fix keep [1] 0 True).isClosed = B.isClosed := by
    rw [Side.isClosed_fix]; simp
  have hex : K'.exits = (A.fix keep [0] B.isClosed True).exits ++ (B.fix keep [1] 0 True).exits := rfl
  have hn' : K'.exits.Nodup := by
    rw [hex, List.nodup_append]
    exact ⟨Side.nodup_fix _ _ _ _ hnA, Side.nodup_fix _ _ _ _ hnB, Side.names_disj (by decide) hnAB⟩
  have hc' : K'.AtMostOneClosed := by
    constructor
    · show (A.fix keep [0] B.isClosed True).AtMostOneClosed (B.fix keep [1] 0 True).isClosed
      rw [cB]
      exact Side.closed_fix _ _ _ _ B.isClosed_le (Or.inr ⟨a, b, c, rfl⟩)
    · show (B.fix keep [1] 0 True).AtMostOneClosed (A.fix keep [0] B.isClosed True).isClosed
      rw [cA]
      exact Side.closed_fix _ _ _ _ (Nat.zero_le _) (Or.inl rfl)
  have h4' : K'.fourWays ≤ 1 := by
    show (A.fix keep [0] B.isClosed True).fourWays (B.fix keep [1] 0 True).isClosed +
      (B.fix keep [1] 0 True).fourWays (A.fix keep [0] B.isClosed True).isClosed ≤ 1
    rw [cA, cB, Side.four_fix, Side.four_fix]
    exact h4
  have hmid : Side.NoMid K'.exits := by
    rw [hex]
    refine (Side.noMid_fix _ _ _ _).append (Side.noMid_fix _ _ _ _) ?_
    intro π x x' h h'
    exact Side.addr_disj (by decide) h h'
  have hold : K'.exits.filterMap Sum.getLeft? = K.exits.filter fun p => decide (keep p) := by
    rw [hex, List.filterMap_append, Side.old_fix, Side.old_fix, ← List.filter_append]; rfl
  have hold_mem : ∀ p, (.inl p : Nm ι) ∈ K'.exits ↔ p ∈ K.exits ∧ keep p := by
    intro p
    have h1 : (.inl p : Nm ι) ∈ K'.exits ↔ p ∈ K'.exits.filterMap Sum.getLeft? := by
      rw [List.mem_filterMap]
      constructor
      · intro h; exact ⟨_, h, rfl⟩
      · rintro ⟨x, h1, h2⟩
        rcases x with x | x
        · have h2 : some x = some p := h2
          rw [Option.some.inj h2] at h1; exact h1
        · cases h2
    rw [h1, hold, List.mem_filter, decide_eq_true_eq]
  have hnc' : K'.NonCrossing blk' := by
    intro p q p' q' hs h1 h2
    have hnd := hs.nodup hn'
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd
    have s1 : [p, q, p'].Sublist K'.exits := (List.sublist_append_left [p, q, p'] [q']).trans hs
    have s2 : [q, p', q'].Sublist K'.exits := (List.sublist_cons_self p _).trans hs
    rcases p with p | ⟨π, x⟩ <;> rcases p' with p' | ⟨π', x'⟩
    · rcases q with q | ⟨π, y⟩ <;> rcases q' with q' | ⟨π', y'⟩
      · have h3 : [p, q, p', q'].Sublist (K.exits.filter fun p => decide (keep p)) := by
          rw [← hold]; exact hs.filterMap Sum.getLeft?
        have h5 := hnc p q p' q' (h3.trans List.filter_sublist) (Sum.inl.inj h1) (Sum.inl.inj h2)
        exact congrArg Sum.inl h5
      · cases h2
      · cases h2
      · have h3 : π = π' := Sum.inr.inj h2
        subst h3
        exact (hmid _ _ _ _ s2).elim
    · cases h1
    · cases h1
    · have h3 : π = π' := Sum.inr.inj h1
      subst h3
      exact (hmid _ _ _ _ s1).elim
  -- the blocks of K'
  have hb1 : ∀ x, K'.block blk' (.inl x) =
      ((K.block blk x).filter keep).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    intro x
    ext y
    simp only [block, mem_filter, List.mem_toFinset, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h1, h2⟩
      rcases y with y | y
      · obtain ⟨h3, h5⟩ := (hold_mem y).1 h1
        exact ⟨y, ⟨⟨h3, Sum.inl.inj h2⟩, h5⟩, rfl⟩
      · cases h2
    · rintro ⟨p, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      exact ⟨(hold_mem p).2 ⟨h1, h3⟩, congrArg Sum.inl h2⟩
  have hkeep : ∀ x, Even (K.block blk x).card → (K.block blk x).filter keep = K.block blk x := by
    intro x hx
    rw [Finset.filter_eq_self]
    intro p hp
    have h1 : blk p = x := (mem_filter.1 hp).2
    rw [hkd, h1]
    exact fun h => (Nat.not_odd_iff_even.2 hx) h.1
  have hev' : ∀ x, Even (K'.block blk' x).card := by
    intro x
    rcases x with x | π
    · rw [hb1, card_map]
      by_cases hx : Even (K.block blk x).card
      · rw [hkeep x hx]; exact hx
      · have hodd := Nat.not_even_iff_odd.1 hx
        have hne : (K.block blk x).Nonempty := card_pos.1 hodd.pos
        have h1 : (K.block blk x).filter keep = (K.block blk x).erase hne.choose := by
          ext p
          simp only [mem_filter, mem_erase, hkd]
          constructor
          · rintro ⟨h2, h3⟩
            have h5 : blk p = x := (mem_filter.1 h2).2
            rw [h5] at h3
            exact ⟨fun h6 => h3 ⟨hodd, hne, h6⟩, h2⟩
          · rintro ⟨h2, h3⟩
            have h5 : blk p = x := (mem_filter.1 h3).2
            rw [h5]
            exact ⟨h3, fun h6 => h2 h6.2.choose_spec⟩
        rw [h1, card_erase_of_mem hne.choose_spec]
        obtain ⟨k, hk⟩ := hodd
        exact ⟨k, by omega⟩
    · have hp : (.inr (π, false) : Nm ι) ∈ K'.exits ↔ (.inr (π, true) : Nm ι) ∈ K'.exits := by
        rw [hex, List.mem_append, List.mem_append, Side.pair_fix, Side.pair_fix]
      by_cases h : (.inr (π, false) : Nm ι) ∈ K'.exits
      · have h1 : K'.block blk' (.inr π) = {.inr (π, false), .inr (π, true)} := by
          ext y
          simp only [block, mem_filter, List.mem_toFinset, mem_insert, mem_singleton]
          constructor
          · rintro ⟨h2, h3⟩
            rcases y with y | ⟨π', x⟩
            · cases h3
            · have h5 : π' = π := Sum.inr.inj h3
              subst h5
              cases x
              · exact Or.inl rfl
              · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨h, rfl⟩
            · exact ⟨hp.1 h, rfl⟩
        rw [h1, card_pair (by simp)]
        exact even_two
      · have h1 : K'.block blk' (.inr π) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro y hy
          simp only [block, mem_filter, List.mem_toFinset] at hy
          obtain ⟨h2, h3⟩ := hy
          rcases y with y | ⟨π', x⟩
          · cases h3
          · have h5 : π' = π := Sum.inr.inj h3
            subst h5
            cases x
            · exact h h2
            · exact h (hp.2 h2)
        rw [h1]; simp
  obtain ⟨g', hg', hgood⟩ := one_four_way (Nm ι) (β ⊕ List (Fin 3)) K' blk' hn' hc' h4' hev' hnc'
  -- back to K
  obtain ⟨u, v, huv, r1, r2⟩ := hg'
  obtain ⟨gA, rA, eA⟩ := Side.rainbow_fix A [0] B.isClosed True _ _ _ hnA r1
  obtain ⟨gB, rB, eB⟩ := Side.rainbow_fix B [1] 0 True _ _ _ hnB r2
  let g : ι → Finset Col := fun p => if p ∈ A.exits then gA p else gB p
  have hg : ∀ p ∈ K.exits, keep p → g p = g' (.inl p) := by
    intro p hp hk
    rcases List.mem_append.1 hp with h | h
    · exact (ite_eq_left h).trans (eA p h hk)
    · have h1 : p ∉ A.exits := fun h' => hnAB p h' h
      exact (ite_eq_right h1).trans (eB p h hk)
  refine ⟨g, ⟨u, v, huv, rA.congr ?_, rB.congr ?_⟩, ?_⟩
  · intro p hp; simp [g, hp]
  · intro p hp
    have h1 : p ∉ A.exits := fun h' => hnAB p h' hp
    simp [g, h1]
  · intro x hne hx
    have h1 := hkeep x hx
    have h2 := hb1 x
    rw [h1] at h2
    have mem : ∀ p ∈ K.block blk x, p ∈ K.exits ∧ keep p := by
      intro p hp
      rw [← h1] at hp
      exact ⟨List.mem_toFinset.1 (mem_filter.1 (mem_filter.1 hp).1).1, (mem_filter.1 hp).2⟩
    have hgg : ∀ p ∈ K.block blk x, g p = g' (.inl p) := fun p hp => hg p (mem p hp).1 (mem p hp).2
    have h3 := hgood (.inl x) (by rw [h2]; exact hne.map)
    rw [h2] at h3
    rcases h3 with ⟨p, hp, hodd⟩ | ⟨p, hp, q, hq, hpq, hax, huq, n, hb, hr⟩
    · obtain ⟨p, hp0, rfl⟩ := mem_map.1 hp
      refine Or.inl ⟨p, hp0, ?_⟩
      rw [Finset.filter_map, card_map] at hodd
      convert hodd using 2
      refine Finset.filter_congr fun q hq => ?_
      simp only [Function.comp, Function.Embedding.coeFn_mk]
      rw [hgg p hp0, hgg q hq]
    · obtain ⟨p, hp0, rfl⟩ := mem_map.1 hp
      obtain ⟨q, hq0, rfl⟩ := mem_map.1 hq
      simp only [Function.Embedding.coeFn_mk] at hpq hax huq hb hr
      refine Or.inr ⟨p, hp0, q, hq0, fun h => hpq (by rw [h]), ?_, ?_, n, ?_, ?_⟩
      · rw [hgg p hp0, hgg q hq0]; exact hax
      · intro r hr' hax'
        rw [hgg p hp0, hgg r hr'] at hax'
        rcases huq (.inl r) (mem_map.2 ⟨r, hr', rfl⟩) hax' with h | h
        · exact Or.inl (Sum.inl.inj h)
        · exact Or.inr (Sum.inl.inj h)
      · have wA : ∀ r m, K'.one.Way (.inl r) m → K.one.Way r m := fun r m h =>
          Side.way_fix A [0] B.isClosed True r m h
        have wB : ∀ r m, K'.two.Way (.inl r) m → K.two.Way r m := fun r m h =>
          Side.way_fix B [1] 0 True r m h
        cases hb with
        | in_one h => exact Between.in_one (K := K) (Side.between_fix A [0] B.isClosed True _ _ _ h)
        | in_two h => exact Between.in_two (K := K) (Side.between_fix B [1] 0 True _ _ _ h)
        | across h h' => exact Between.across (K := K) (wA _ _ h) (wB _ _ h')
        | back h h' => exact Between.back (K := K) (wB _ _ h) (wA _ _ h')
      · rw [hgg p hp0, hgg q hq0]; exact hr

end QuadTree
end RightAngle
