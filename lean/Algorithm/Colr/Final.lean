module

public import Algorithm.Colr.NetLoop
public import Algorithm.Colr.TreeC
public import Algorithm.Colr.RingC

/-!
# The whole: from the table of the links to the colors

* `glN_num, isL_iff, stN_iff`: the table `Gl` read through the names of the sides (`CxRep`).
* `ntRep`: the lists of `ntOf q Gl` are the tables of the complex, so `NtRep.net_ok` holds for them.
* `preN_num`, `strp_spec`, `colC_free`, `colC_straight`: the last step, the walls of the straight quads.
* **`col_ok`**: the colors that `col` gives are a coloring as in Theorem 3.
-/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace Algorithm.Colr
open RightAngle RightAngle.QuadComplex
open Algorithm.Geo (CxRep code colN)

/-! ## Reading the table of the links -/

section Read
variable {Q : Type} [Fintype Q] {S : QuadComplex Q} {q : ℕ} {Gl : List ℕ} {nm : Q → ℕ}

theorem num_lt_of (h : CxRep S q Gl nm) (s : Sd Q) : num nm s < 4 * q := Algorithm.Geo.side_lt h.lt s

/-- The other side of a link. -/
theorem glN_num (h : CxRep S q Gl nm) (s : Sd Q) : glN q Gl (num nm s) = num nm ((S.glue s).getD s) := by
  have h1 : Gl.getD (num nm s) 0 = code nm (S.glue s) := h.glue s
  unfold glN
  simp only [h1]
  cases S.glue s with
  | none => rfl
  | some t =>
    have h2 : 4 * nm t.1 + (t.2 : ℕ) < 4 * q := num_lt_of h t
    rw [Algorithm.Geo.code_some, ite_eq_left ⟨by omega, by omega⟩]
    rfl

/-- "the side is glued". -/
theorem isL_iff (h : CxRep S q Gl nm) (x : Q) (i : ℕ) :
    isL q Gl (nm x) i = true ↔ S.glue (x, mod4 i) ≠ none := by
  have h1 : 4 * nm x + i % 4 = num nm (x, mod4 i) := rfl
  unfold isL
  rw [decide_eq_true_iff, h1, glN_num h, (num_inj h.inj).ne_iff]
  cases h2 : S.glue (x, mod4 i) with
  | none => simp
  | some t => simpa using (S.glue_ne h2).symm

theorem isL_not_iff (h : CxRep S q Gl nm) (x : Q) (i : ℕ) :
    (!isL q Gl (nm x) i) = true ↔ S.glue (x, mod4 i) = none := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, isL_iff h, not_not]

theorem mod4_add (i j : ℕ) : mod4 (i + j) = mod4 i + mod4 j :=
  Fin.ext (by rw [Fin.val_add]; exact Nat.add_mod i j 4)

theorem mod4_val (i : Fin 4) : mod4 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- "the quad is straight". -/
theorem stN_iff (h : CxRep S q Gl nm) (x : Q) : stN q Gl (nm x) = true ↔ S.Straight x := by
  unfold stN
  rw [List.any_eq_true]
  simp only [Bool.and_eq_true, isL_iff h, isL_not_iff h, mod4_add, List.mem_range]
  constructor
  · rintro ⟨i, _, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨mod4 i, h1, h2, h3, h4⟩
  · rintro ⟨i, h1, h2, h3, h4⟩
    refine ⟨i.val, i.isLt, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> rw [mod4_val] <;> assumption

/-- "one end of the link lies at a straight quad". -/
theorem sfN_iff (h : CxRep S q Gl nm) (s : Sd Q) :
    sfN q Gl (num nm s) = true ↔ S.Straight s.1 ∨ S.Straight ((S.glue s).getD s).1 := by
  unfold sfN
  rw [Bool.or_eq_true, glN_num h, num_div, num_div, stN_iff h, stN_iff h]

theorem hardN_num (h : CxRep S q Gl nm) (s : Sd Q) (d : ℕ) :
    (hardN q Gl).getD (num nm s) d = num nm (hl S s) := by
  unfold hardN
  rw [getD_map_range _ (num_lt_of h s), glN_num h]
  unfold hl
  cases h1 : S.glue s with
  | none => rw [lk_none h1, ite_eq_left rfl]; simp
  | some t =>
    have h3 := sfN_iff h s
    rw [h1] at h3
    simp only [Option.getD_some] at h3 ⊢
    by_cases h2 : S.Straight s.1 ∨ S.Straight t.1
    · rw [ite_eq_left (h3.2 h2), lk_soft h1 h2, ite_eq_right (S.glue_ne h1).symm]
    · rw [ite_eq_right fun h4 => h2 (h3.1 h4), lk_hard h1 h2, ite_eq_left rfl]

theorem softN_num (h : CxRep S q Gl nm) (s : Sd Q) (d : ℕ) :
    (softN q Gl).getD (num nm s) d = num nm (S.lk s) := by
  unfold softN
  rw [getD_map_range _ (num_lt_of h s), glN_num h]
  cases h1 : S.glue s with
  | none => rw [lk_none h1]; simp
  | some t =>
    have h3 := sfN_iff h s
    rw [h1] at h3
    simp only [Option.getD_some] at h3 ⊢
    by_cases h2 : S.Straight s.1 ∨ S.Straight t.1
    · rw [ite_eq_left (h3.2 h2), lk_soft h1 h2]
    · rw [ite_eq_right fun h4 => h2 (h3.1 h4), lk_hard h1 h2]

/-- The names of the pieces. -/
theorem pcsN_iff (h : CxRep S q Gl nm) (x y : Q) :
    (pcsN q Gl).getD (nm x) 0 = (pcsN q Gl).getD (nm y) 0 ↔ S.region x = S.region y := by
  have hL : ∀ p ∈ (List.range (4 * q)).map (fun s => (s / 4, (hardN q Gl).getD s s / 4)),
      ∃ s : Sd Q, p = (nm s.1, nm (hl S s).1) := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
    obtain ⟨s, rfl⟩ := h.side_surj (List.mem_range.1 ha)
    exact ⟨s, Prod.ext (num_div s) (by
      show (hardN q Gl).getD (num nm s) (num nm s) / 4 = _
      rw [hardN_num h, num_div])⟩
  have hL' : ∀ s : Sd Q, (nm s.1, nm (hl S s).1) ∈
      (List.range (4 * q)).map (fun s => (s / 4, (hardN q Gl).getD s s / 4)) := fun s =>
    List.mem_map.2 ⟨num nm s, List.mem_range.2 (num_lt_of h s), by rw [hardN_num h, num_div, num_div]⟩
  unfold pcsN
  rw [classes_ok (fun p hp => by obtain ⟨s, rfl⟩ := hL p hp; exact ⟨h.lt _, h.lt _⟩) (h.lt x) (h.lt y)]
  constructor
  · intro h1
    let f : ℕ → Finset Q := fun a => if h : ∃ x, nm x = a then S.region h.choose else ∅
    have hf : ∀ x, f (nm x) = S.region x := fun x => by
      have h2 : ∃ y, nm y = nm x := ⟨x, rfl⟩
      show (if h : ∃ y, nm y = nm x then S.region h.choose else ∅) = _
      rw [dite_eq_left h2, h.inj h2.choose_spec]
    have key : ∀ a b, Relation.EqvGen (fun a b => (a, b) ∈
        (List.range (4 * q)).map (fun s => (s / 4, (hardN q Gl).getD s s / 4))) a b → f a = f b := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        obtain ⟨s, hs⟩ := hL _ hab
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
        rw [hf, hf]
        by_cases h3 : hl S s = s
        · rw [h3]
        · exact (region_hard (hl_ne h3).1 (hl_ne h3).2).symm
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h3 h4 => exact h3.trans h4
    rw [← hf x, ← hf y]
    exact key _ _ h1
  · intro h1
    have h2 : y ∈ S.region x := h1 ▸ region_self y
    have h3 := mem_region.1 h2
    clear h1 h2
    induction h3 with
    | refl => exact .refl _
    | tail _ h4 ih =>
      refine .trans _ _ _ ih ?_
      obtain ⟨⟨s, t, h5, rfl, rfl⟩, h6, h7⟩ := h4
      have h8 : hl S s = t := hl_of_HL ⟨h5, lk_hard h5 (not_or.2 ⟨h6, h7⟩)⟩
      exact .rel _ _ (h8 ▸ hL' s)

/-- **The lists of `ntOf q Gl` are the tables of the complex.** -/
theorem ntRep (h : CxRep S q Gl nm) : NtRep S nm (ntOf q Gl) where
  inj := h.inj
  lt := h.lt
  surj a ha := h.surj ha
  pcs := pcsN_iff h
  pcs_lt x := classes_lt ((Nat.zero_le _).trans_lt (h.lt x)) _ _
  hard s := hardN_num h s _
  soft0 s := softN_num h s _
  stx x := by
    show ((List.range q).map fun x => stN q Gl x).getD (nm x) false = true ↔ _
    rw [getD_map_range _ (h.lt x), stN_iff h]
  len_pcs := length_pcsN _ _
  len_soft0 := length_softN _ _

end Read

/-! ## The walls of the straight quads -/

section Walls
variable {Q : Type} [Fintype Q] {S : QuadComplex Q} {nm : Q → ℕ}

/-- `preN` is `pre`. -/
theorem preN_num {C : Nt} (hC : NtRep S nm C) (F : List CC) (s : Sd Q) :
    preN C F (num nm s) = pre S (rd nm F) s := by
  have h1 : C.stx.getD (nm (S.lk s).1) false = false ↔ ¬ S.Straight (S.lk s).1 := by
    rw [← hC.stx, Bool.not_eq_true]
  have h2 : num nm s % 2 = 1 ↔ ¬ s.Even := by rw [← num_even (nm := nm)]; omega
  unfold preN pre Slave
  simp only [hC.soft0, num_div, (num_inj hC.inj).ne_iff, hC.stx, h1, h2]
  split_ifs <;> rfl

/-- What the table `strp` holds: colors of the walls as in the lemma `strip`. -/
theorem strp_spec (i : Fin 4) {A C : CC} (hA : A.1 ≠ A.2) (hC : C.1 ≠ C.2) :
    strp (i, A, C, i) = A ∧ strp (i, A, C, i + 2) = C ∧
      (∀ j, (strp (i, A, C, j)).1 ≠ (strp (i, A, C, j)).2) ∧
      (∀ x, ∃ j, (strp (i, A, C, j)).1 = x ∨ (strp (i, A, C, j)).2 = x) ∧
      (bq (fun j => strp (i, A, C, j)) : ℤ) = 1 + ip (sp A.1 A.2) (sp C.1 C.2) := by
  have h1 : ∀ j, strp (i, A, C, j) = (strip i A C hA hC).choose j := fun j => dite_eq_left ⟨hA, hC⟩
  simp only [h1]
  exact (strip i A C hA hC).choose_spec

variable {q : ℕ} {Gl : List ℕ}

/-- The first linked side of a straight quad. -/
theorem fstL_spec (h : CxRep S q Gl nm) {x : Q} (hx : S.Straight x) :
    S.glue (x, fstL q Gl (nm x)) ≠ none ∧ S.glue (x, fstL q Gl (nm x) + 1) = none ∧
      S.glue (x, fstL q Gl (nm x) + 2) ≠ none ∧ S.glue (x, fstL q Gl (nm x) + 3) = none := by
  have h0 : isL q Gl (nm x) 0 = true ↔ S.glue (x, 0) ≠ none := isL_iff h x 0
  obtain ⟨i, h1, h2, h3, h4⟩ := hx
  unfold fstL
  rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl | rfl | rfl | rfl
  · rw [ite_eq_left (h0.2 h1)]; exact ⟨h1, h2, h3, h4⟩
  · rw [ite_eq_right fun h5 => h0.1 h5 h4]; exact ⟨h1, h2, h3, h4⟩
  · rw [ite_eq_left (h0.2 h3)]; exact ⟨h3, h4, h1, h2⟩
  · rw [ite_eq_right fun h5 => h0.1 h5 h2]; exact ⟨h3, h4, h1, h2⟩

/-- The colors of a quad that is not straight. -/
theorem colC_free (h : CxRep S q Gl nm) {x : Q} (hx : ¬ S.Straight x) (j : Fin 4) :
    fg (colC q Gl) (num nm (x, j)) = pre S (rd nm (ntOf q Gl).net) (x, j) := by
  unfold colC
  rw [fg_map_range _ (num_lt_of h (x, j)), num_div,
    ite_eq_right fun h1 => hx (((ntRep h).stx x).1 h1), preN_num (ntRep h)]

/-- The colors of a straight quad. -/
theorem colC_straight (h : CxRep S q Gl nm) {x : Q} (hx : S.Straight x) (j : Fin 4) :
    fg (colC q Gl) (num nm (x, j)) = strp (fstL q Gl (nm x),
      pre S (rd nm (ntOf q Gl).net) (x, fstL q Gl (nm x)),
      pre S (rd nm (ntOf q Gl).net) (x, fstL q Gl (nm x) + 2), j) := by
  have h1 : mod4 (num nm (x, j)) = j := Fin.ext (num_mod (nm := nm) (x, j))
  have h2 : ∀ i : Fin 4, 4 * nm x + (i.val + 2) % 4 = num nm (x, i + 2) := fun i => by
    unfold num; rw [Fin.val_add]; rfl
  have h3 : ∀ i : Fin 4, 4 * nm x + i.val = num nm (x, i) := fun i => rfl
  unfold colC
  rw [fg_map_range _ (num_lt_of h (x, j)), num_div, ite_eq_left (((ntRep h).stx x).2 hx), h1, h2, h3,
    preN_num (ntRep h), preN_num (ntRep h)]

end Walls

/-! ## The whole -/

/-- **The function `col` finds a coloring as in Theorem 3.** -/
theorem col_ok : Algorithm.Geo.ColorSpec col := by
  intro Q _ S q Gl nm h h1 h2 h3
  obtain ⟨hs1, hs2⟩ := (ntRep h).net_ok (fun _ _ _ => tree_ok) (fun _ _ _ => ring_ok) h1 h2 h3
  set F := rd nm (ntOf q Gl).net with hF
  have hP : ∀ x, S.Paints (S.region x) F := fun x => hs1 _ (mem_image_of_mem _ (mem_univ x))
  have hne : ∀ s, (F s).1 ≠ (F s).2 := fun s => (hP s.1).ne s (region_self _)
  have hhard : ∀ s t, S.HL s t → F t = ((F s).2, (F s).1) := fun s t hst =>
    (hP s.1).hard s t hst (region_self _)
  have hall : ∀ q x, ∃ i, (F (q, i)).1 = x ∨ (F (q, i)).2 = x := fun q x =>
    (hP q).all q (region_self _) x
  have hstr : ∀ q, S.Straight q → ∀ i, (F (q, i)).2 = (F (q, i + 1)).1 := fun q hq i =>
    (hP q).str q (region_self _) hq i
  let f : Q → Fin 4 → CC := fun x j => fg (colC q Gl) (num nm (x, j))
  have hf : ∀ x, (∀ j, S.glue (x, j) ≠ none → f x j = pre S F (x, j)) ∧ (∀ j, (f x j).1 ≠ (f x j).2) ∧
      (∀ c, ∃ j, (f x j).1 = c ∨ (f x j).2 = c) ∧
      (bq (f x) : ℤ) ≤ (bq fun j => F (x, j)) +
        ∑ j, if S.Slave (x, j) then S.net.tm (spS F) (x, j) else 0 := by
    intro x
    by_cases hx : S.Straight x
    · have e : f x = fun j => strp (fstL q Gl (nm x), pre S F (x, fstL q Gl (nm x)),
          pre S F (x, fstL q Gl (nm x) + 2), j) := funext fun j => colC_straight h hx j
      obtain ⟨e0, e2, k1, k2, k3⟩ := strp_spec (fstL q Gl (nm x))
        (pre_ne (S := S) F hne (x, fstL q Gl (nm x))) (pre_ne (S := S) F hne (x, fstL q Gl (nm x) + 2))
      rw [e]
      exact one_quad_of F hne hall hstr (fstL_spec h hx) e0 e2 k1 k2 k3
    · exact one_quad_free F hne hall hx fun j => colC_free h hx j
  obtain ⟨h4, h5⟩ := realise_of F hhard f (fun x => (hf x).1) (fun x => (hf x).2.1)
    (fun x => (hf x).2.2.1) (fun x => (hf x).2.2.2)
  refine ⟨_, h4, ?_, fun s => ?_⟩
  · have h6 := S.bound_eq h2
    unfold Net.cost at hs2
    rw [S.sum_brk F] at hs2
    omega
  · exact getD_map (fun c : CC => (colN c.1, colN c.2)) (colC q Gl) (num nm s) (0, 0)

end Algorithm.Colr
