module

public import Algorithm.Geo.Defs
public import Rooms.Sweep

/-!
# The cutting

Not needed to read the final theorem.  `cutL_ok`: the list of quads that `cutL` computes from the tables of
a room (`RoomOk`) is a cutting of this room, in the sense of `Rooms.Pos.Cut`.

The sweep goes over the horizontal edges from bottom to top.  The proof that every room has a cutting
(`Rooms/Sweep.lean`) keeps a set of chains of walls (`Rooms.Pos.Inv`); the program keeps nothing but the
table of the permutation `σ`, and reads the chain under a ceiling off from it.

* `walk_ok`: `walk` finds the chain that begins with a given wall.
* `chain_ok`: `chain` finds the chain under a ceiling.
* `topIdx_ok`: `topIdx` finds the highest floor of a chain.
* `pst_runs`: the inner loop `cstep` does what the proof in `Rooms/Mountain.lean` does.
* `down`: the outer loop, from the last horizontal edge back to the first.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Algorithm.Geo

open Rooms (Pos)

/-! ## Lists and loops -/

/-- If exactly one element of a list has the property, `find?` finds it. -/
theorem find?_eq_of_unique {α : Type*} {l : List α} {p : α → Bool} {a : α} (ha : a ∈ l) (hp : p a = true)
    (hu : ∀ b ∈ l, p b = true → b = a) : l.find? p = some a := by
  cases e : l.find? p with
  | none => exact absurd hp (List.find?_eq_none.1 e a ha)
  | some b => rw [hu b (List.mem_of_find?_eq_some e) (List.find?_some e)]

/-- One step of the loop in `walk`. -/
def wstep (KY : List ℕ) (i : ℕ) (SL : List ℕ) (s : ℕ × List ℕ) : ℕ × List ℕ :=
  if gt KY s.1 < i then (gt SL s.1, s.2 ++ [gt SL s.1]) else s

theorem walk_eq (R : Rm) (i : ℕ) (SL : List ℕ) (H : ℕ) :
    walk R i SL H = ((wstep R.KY i SL)^[R.n] (H, [H])).2 := rfl

/-- The loop runs along a chain and stands still at its end. -/
theorem wstep_iterate {KY SL : List ℕ} {i : ℕ} : ∀ (l : List ℕ) (a : ℕ) (acc : List ℕ) (m : ℕ),
    l.length ≤ m → ((a :: l).IsChain fun x y => gt KY x < i ∧ gt SL x = y) →
    (∀ z ∈ (a :: l).getLast?, ¬ gt KY z < i) → ((wstep KY i SL)^[m] (a, acc)).2 = acc ++ l
  | [], a, acc, m, _, _, hz => by
    have h : wstep KY i SL (a, acc) = (a, acc) := by
      rw [wstep, ite_eq_right (hz a (by simp))]
    rw [Function.iterate_fixed h, List.append_nil]
  | b :: l, a, acc, 0, hm, _, _ => absurd hm (by simp)
  | b :: l, a, acc, m + 1, hm, hc, hz => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := List.isChain_cons_cons.1 hc
    have h : wstep KY i SL (a, acc) = (b, acc ++ [b]) := by
      rw [wstep, ite_eq_left h1, h2]
    rw [Function.iterate_succ_apply, h, wstep_iterate l b (acc ++ [b]) m (by simpa using hm) h3
      (by simpa using hz)]
    simp

section
variable {W : Type*} [Fintype W] [DecidableEq W] {R : Rm} {num : W → ℕ} {c : Pos W}
  {σ0 σ : Equiv.Perm W} {i : ℕ} {SL : List ℕ} {C : Set (List W)} {l : List W}

/-- The horizontal edges that are done when the sweep has come to the height `i`. -/
def low (R : Rm) (num : W → ℕ) (i : ℕ) : Finset W :=
  Finset.univ.filter fun E => gt R.KY (num E) < i

@[simp] theorem mem_low {E : W} : E ∈ low R num i ↔ gt R.KY (num E) < i := by simp [low]

theorem card_walls_le_n (hR : RoomOk R num c σ0) : Fintype.card W ≤ R.n := by
  simpa using Fintype.card_le_of_injective (fun E : W => (⟨num E, hR.lt E⟩ : Fin R.n))
    fun E F h => hR.inj (by simpa using h)

theorem nodup_of_sorted (h : c.Sorted l) : l.Nodup :=
  List.Pairwise.imp (fun h => ne_of_apply_ne c.X (ne_of_lt h)) h

/-- A chain has at most as many walls as there are corners. -/
theorem length_chain_le (hR : RoomOk R num c σ0) (h : c.Sorted l) : l.length ≤ R.n :=
  (nodup_of_sorted h).length_le_card.trans (card_walls_le_n hR)

/-- `σ` leads from every member of the chain to the next one, and all members but the last have `p`. -/
theorem follows_and (hs : c.Sorted l) (hf : Pos.Follows σ l) {p : W → Prop}
    (h : ∀ y ∈ l, y ∉ l.getLast? → p y) : l.IsChain fun E G => p E ∧ σ E = G := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => exact .singleton _
    | cons b l =>
      obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hf
      obtain ⟨h3, h4⟩ := List.pairwise_cons.1 hs
      refine List.isChain_cons_cons.2 ⟨⟨h a (by simp) ?_, h1⟩, ih h4 h2 fun y hy hy' =>
        h y (by simp [hy]) (by simpa using hy')⟩
      intro ha
      have : a ∈ (b :: l).getLast? := by simpa using ha
      exact lt_irrefl _ (h3 a (List.mem_of_mem_getLast? this))

/-! ## The chain under a ceiling -/

/-- `walk` finds the chain that begins with `H`. -/
theorem walk_ok (hR : RoomOk R num c σ0) (h : c.Inv σ0 (low R num i) σ C) (hs : Rp R.n num σ SL)
    (hl : l ∈ C) {H : W} (hH : H ∈ l.head?) : walk R i SL (num H) = l.map num := by
  obtain ⟨l', rfl⟩ := List.head?_eq_some_iff.1 hH
  have hc := follows_and (h.srt _ hl) (h.fol _ hl) (p := fun E => gt R.KY (num E) < i)
    fun y hy hy' => mem_low.1 (((h.st _ hl y hy).1).2 hy')
  have hc' : (num H :: l'.map num).IsChain fun x y => gt R.KY x < i ∧ gt SL x = y := by
    rw [← List.map_cons, List.isChain_map]
    exact hc.imp fun E G e => ⟨e.1, by rw [hs.2, e.2]⟩
  have hn := length_chain_le hR (h.srt _ hl)
  rw [List.length_cons] at hn
  rw [walk_eq, wstep_iterate _ _ _ _ (by simpa using by omega) hc' ?_]
  · simp
  · intro z hz
    rw [← List.map_cons, List.getLast?_map] at hz
    obtain ⟨Z, hZ, rfl⟩ := Option.mem_map.1 hz
    intro e
    exact ((h.st _ hl Z (List.mem_of_mem_getLast? hZ)).1.1 (mem_low.2 e)) hZ

/-- What the test `fits` means for a wall `H` that begins a chain. -/
theorem fits_iff (hR : RoomOk R num c σ0) (h : c.Inv σ0 (low R num i) σ C) (hs : Rp R.n num σ SL)
    (hl : l ∈ C) {H : W} (hH : H ∈ l.head?) (E : W) :
    fits R i SL (num E) (num H) = true ↔
      c.X H ≤ c.X (σ E) ∧ ∀ Z ∈ l.getLast?, c.X E ≤ c.X Z := by
  have hHl := List.mem_of_mem_head? hH
  have h1 : gt R.KY (num H) < i := mem_low.1 ((h.st l hl H hHl).1.2 (h.two l hl H hH))
  have h2 : ¬ gt R.KY (gt R.SI (num H)) < i := by
    rw [hR.si.2]
    exact fun e => (h.st l hl H hHl).2.1 (mem_low.2 e) hH
  obtain ⟨Z, hZ⟩ : ∃ Z, l.getLast? = some Z :=
    ⟨l.getLast (List.ne_nil_of_mem hHl), List.getLast?_eq_some_getLast _⟩
  simp only [fits, decide_eq_true_eq, h1, h2, walk_ok hR h hs hl hH, List.getLast?_map, hZ, hs.2, hR.kx_le,
    not_false_eq_true, true_and, Option.map_some, Option.getD_some, Option.mem_def, Option.some.injEq,
    forall_eq']

/-- A wall that passes the test `fits` begins a chain. -/
theorem fits_head (hR : RoomOk R num c σ0) (h : c.Inv σ0 (low R num i) σ C) {H : W} {k : ℕ}
    (hf : fits R i SL k (num H) = true) : ∃ l ∈ C, H ∈ l.head? := by
  simp only [fits, decide_eq_true_eq] at hf
  obtain ⟨h1, h2, -, -⟩ := hf
  rw [hR.si.2] at h2
  by_contra h3
  push Not at h3
  by_cases h4 : ∀ l ∈ C, H ∉ l
  · exact h2 (mem_low.1 ((h.out H h4).1 (mem_low.2 h1)))
  · push Not at h4
    obtain ⟨l, hl, hHl⟩ := h4
    exact h2 (mem_low.1 ((h.st l hl H hHl).2.2 (h3 l hl)))

/-- `chain` finds the chain under the ceiling `E → σ E`. -/
theorem chain_ok (hR : RoomOk R num c σ0) (h : c.Inv σ0 (low R num i) σ C) (hs : Rp R.n num σ SL)
    {E : W} (hce : c.X (σ E) < c.X E) (hl : l ∈ C) (hn : l ≠ []) (hh : ∀ H ∈ l.head?, c.X H ≤ c.X (σ E))
    (hr : ∀ Z ∈ l.getLast?, c.X E ≤ c.X Z) : chain R i SL (num E) = l.map num := by
  obtain ⟨H, hH⟩ : ∃ H, H ∈ l.head? := ⟨l.head hn, List.head?_eq_some_head hn⟩
  have hu : ∀ H', fits R i SL (num E) (num H') = true → H' = H := by
    intro H' hf
    obtain ⟨l', hl', hH'⟩ := fits_head hR h hf
    obtain ⟨h1, h2⟩ := (fits_iff hR h hs hl' hH' E).1 hf
    by_cases hll : l = l'
    · subst hll; exact Option.mem_unique hH' hH
    have hHl' := List.mem_of_mem_head? hH'
    have hZ := List.getLast?_eq_some_getLast hn
    have hZ' := List.getLast?_eq_some_getLast (List.ne_nil_of_mem hHl')
    rcases h.sep l hl l' hl' hll with e | e
    · have := e _ (List.mem_of_mem_getLast? hZ) H' hHl'
      have := hr _ hZ
      linarith
    · have := e H (List.mem_of_mem_head? hH) _ (List.mem_of_mem_getLast? hZ')
      have := h2 _ hZ'
      have := hh H hH
      linarith
  rw [chain, hR.find_num ((fits_iff hR h hs hl hH E).2 ⟨hh H hH, hr⟩) hu, Option.map_some,
    Option.getD_some, walk_ok hR h hs hl hH]

/-! ## One step of the inner loop -/

/-- `topIdx` finds the highest floor `F` of a chain. -/
theorem topIdx_ok (hR : RoomOk R num c σ0) {A B : List W} {F : W} (hB : B ≠ [])
    (hs : c.Sorted (A ++ [F] ++ B))
    (ht : ∀ y ∈ A ++ [F] ++ B, y ∉ (A ++ [F] ++ B).getLast? → y ≠ F → c.YB y < c.YB F) :
    topIdx R.KY ((A ++ [F] ++ B).map num) = some A.length := by
  have hn := nodup_of_sorted hs
  have hB' := List.length_pos_iff.2 hB
  have hlen : (A ++ [F] ++ B).length = A.length + 1 + B.length := by simp; omega
  have hF : (A ++ [F] ++ B)[A.length]? = some F := by simp
  generalize A ++ [F] ++ B = l at hn hlen hF hs ht ⊢
  obtain ⟨hlt, hF'⟩ := List.getElem?_eq_some_iff.1 hF
  have hg : ∀ j (hj : j < l.length), gt (l.map num) j = num l[j] := fun j hj => gt_map num l hj
  have hlast : ∀ j (hj : j < l.length - 1), l[j] ∉ l.getLast? := by
    intro j hj e
    rw [List.getLast?_eq_getElem?, Option.mem_def, List.getElem?_eq_getElem (by omega),
      Option.some.injEq] at e
    have := (hn.getElem_inj_iff).1 e
    omega
  refine find?_eq_of_unique (by simp only [List.length_map, List.mem_range]; omega) ?_ ?_
  · simp only [List.length_map, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro k hk
    rw [hg k (by omega), hg A.length hlt, hF', hR.ky_le]
    by_cases e : l[k] = F
    · rw [e]
    · exact (ht _ (List.getElem_mem _) (hlast k hk) e).le
  · simp only [List.length_map, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro j hj h
    have h1 := h A.length (by omega)
    rw [hg j (by omega), hg A.length hlt, hF', hR.ky_le] at h1
    by_contra hne
    refine absurd (ht l[j] (List.getElem_mem _) (hlast j hj) fun e => hne ?_) (not_lt.2 h1)
    exact (hn.getElem_inj_iff).1 (e.trans hF'.symm)

/-- The step at an edge that is not a ceiling. -/
theorem cstep_pop (hR : RoomOk R num c σ0) (hs : Rp R.n num σ SL) {E : W} (h : ¬ c.X (σ E) < c.X E)
    (acc : List Quad) (l : List ℕ) (ts : List (ℕ × List ℕ)) :
    cstep R (SL, acc, (num E, l) :: ts) = (SL, acc, ts) := by
  simp only [cstep]
  rw [ite_eq_right (by rwa [hs.2, hR.kx])]

/-- The step at a ceiling `E → σ E` with the highest floor `F → σ F`: one quad is taken off. -/
theorem cstep_cut (hR : RoomOk R num c σ0) (hs : Rp R.n num σ SL) {E F : W} {A B : List W}
    (hF : F ∈ A.getLast?) (hB : B ≠ []) (hsr : c.Sorted (A ++ B))
    (ht : ∀ y ∈ A ++ B, y ∉ (A ++ B).getLast? → y ≠ F → c.YB y < c.YB F)
    (h : c.X (σ E) < c.X E) (acc : List Quad) (ts : List (ℕ × List ℕ)) :
    cstep R (SL, acc, (num E, (A ++ B).map num) :: ts) =
      ((SL.set (num F) (num (σ E))).set (num E) (num (σ F)),
        acc ++ [(num F, num (σ F), num E, num (σ E))],
        (num F, A.map num) :: (num E, B.map num) :: ts) := by
  obtain ⟨A, rfl⟩ := List.getLast?_eq_some_iff.1 hF
  have h1 := topIdx_ok hR hB hsr ht
  have h2 : gt ((A ++ [F] ++ B).map num) A.length = num F := by
    rw [gt_map num _ (by simp)]; simp
  have h3 : ((A ++ [F] ++ B).map num).take (A.length + 1) = (A ++ [F]).map num := by
    rw [List.map_append]; exact List.take_left' (by simp)
  have h4 : ((A ++ [F] ++ B).map num).drop (A.length + 1) = B.map num := by
    rw [List.map_append]; exact List.drop_left' (by simp)
  simp only [cstep]
  rw [ite_eq_left (by rwa [hs.2, hR.kx]), h1]
  simp only [h2, h3, h4, hs.2]

/-! ## The inner loop -/

/-- So many steps are enough for the ceilings `ts` that are still to do. -/
def need (ts : List (W × List W)) : ℕ := (ts.map fun e => 2 * e.2.length - 1).sum

/-- The predicate for `Rooms.Pos.Runs`: from the permutation `σ` and the ceilings `ts` that are still to do,
the inner loop followed by `rest` finds a cutting. -/
def Pst (R : Rm) (num : W → ℕ) (c : Pos W) (rest : List ℕ × List Quad → List Quad)
    (σ : Equiv.Perm W) (ts : List (W × List W)) : Prop :=
  ∀ (SL : List ℕ) (acc : List Quad) (fuel : ℕ), Rp R.n num σ SL → need ts ≤ fuel →
    ∃ S, c.Cut σ S ∧
      rest (((cstep R)^[fuel] (SL, acc, ts.map fun e => (num e.1, e.2.map num))).1,
        ((cstep R)^[fuel] (SL, acc, ts.map fun e => (num e.1, e.2.map num))).2.1) =
          acc ++ encS num σ S

theorem pst_runs (hR : RoomOk R num c σ0) (rest : List ℕ × List Quad → List Quad) :
    c.Runs (Pst R num c rest) := by
  constructor
  · intro σ E l ts hl hE hP SL acc fuel hs hf
    have hl' := List.length_pos_iff.2 hl
    simp only [need, List.map_cons, List.sum_cons] at hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [List.map_cons, Function.iterate_succ_apply, cstep_pop hR hs hE]
    exact hP SL acc f hs (by simp only [need]; omega)
  · intro σ E F A B ts hF hB hsr ht hE hg hP SL acc fuel hs hf
    have hA' := List.length_pos_iff.2 (List.ne_nil_of_mem (List.mem_of_mem_getLast? hF))
    have hB' := List.length_pos_iff.2 hB
    simp only [need, List.map_cons, List.sum_cons, List.length_append] at hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hFE : F ≠ E := by
      rintro rfl; exact lt_asymm hg.floor hE
    obtain ⟨S, h1, h2⟩ := hP _ (acc ++ [(num F, num (σ F), num E, num (σ E))]) f
      (hs.swap hR.inj hR.lt hFE) (by simp only [need, List.map_cons, List.sum_cons]; omega)
    refine ⟨(F, E) :: S, .cons hg h1, ?_⟩
    simp only [List.map_cons] at h2
    simp only [List.map_cons, Function.iterate_succ_apply, cstep_cut hR hs hF hB hsr ht hE, h2, encS,
      List.append_assoc, List.singleton_append]

/-! ## The outer loop -/

/-- The outer loop from the height `i` on.  The induction goes from the end of the loop to its beginning. -/
theorem down (hR : RoomOk R num c σ0) (hL : c.Layout σ0) : ∀ (k i : ℕ),
    i + k = (R.n + 1) * (R.n + 1) → ∀ (σ : Equiv.Perm W) (C : Set (List W)) (SL : List ℕ)
      (acc : List Quad), c.Inv σ0 (low R num i) σ C → Rp R.n num σ SL →
      ∃ S, c.Cut σ S ∧
        ((List.range' i k).foldl (sweep1 R) (SL, acc)).2 = acc ++ encS num σ S := by
  intro k
  induction k with
  | zero =>
    intro i hi σ C SL acc h hs
    have hu : low R num i = Finset.univ := by
      ext E
      simpa [mem_low, ← hi] using hR.kyB E
    rw [hu] at h
    rw [h.finish]
    exact ⟨[], .nil, by simp [encS]⟩
  | succ k ih =>
    intro i hi σ C SL acc h hs
    rw [List.range'_succ, List.foldl_cons]
    by_cases hE : ∃ E, gt R.KY (num E) = i
    · obtain ⟨E, hE⟩ := hE
      have hEl : E ∉ low R num i := by simp [hE]
      have hmin : ∀ F, F ∉ low R num i → c.YB E ≤ c.YB F := fun F hF => by
        rw [← hR.ky_le, hE]; simpa using hF
      have hu : ∀ F, gt R.KY (num F) = i → F = E := fun F hF =>
        hL.injY (le_antisymm ((hR.ky_le F E).1 (by rw [hF, hE])) ((hR.ky_le E F).1 (by rw [hF, hE])))
      have hins : low R num (i + 1) = insert E (low R num i) := by
        ext F
        simp only [mem_low, Finset.mem_insert, Nat.lt_succ_iff_lt_or_eq]
        exact ⟨fun e => e.symm.imp (hu F) id, fun e => e.symm.imp id fun e => by rw [e]; exact hE⟩
      have hfind : R.Ws.find? (fun k => decide (gt R.KY k = i)) = some (num E) :=
        hR.find_num (by simpa using hE) fun F hF => hu F (by simpa using hF)
      have hσ := h.new E hEl
      by_cases hce : c.X (σ0 E) < c.X E
      · -- a ceiling
        obtain ⟨l, hl, hh, hr, hrun⟩ := Pos.Inv.ceilRun hL h hEl hmin
          (pst_runs hR fun st => ((List.range' (i + 1) k).foldl (sweep1 R) st).2) [] hce
        have hn := (h.mtn l hl E hEl).ne_nil
        have hlen := length_chain_le hR (h.srt l hl)
        have hstep : Pst R num c (fun st => ((List.range' (i + 1) k).foldl (sweep1 R) st).2) σ
            [(E, l)] := by
          refine hrun fun σ' C' h' SL' acc' fuel hs' _ => ?_
          rw [Function.iterate_fixed (by rfl)]
          exact ih (i + 1) (by omega) σ' C' SL' acc' (hins ▸ h') hs'
        obtain ⟨S, h1, h2⟩ := hstep SL acc (2 * R.n) hs (by simp [need]; omega)
        refine ⟨S, h1, ?_⟩
        rw [← h2]
        have hce' : gt R.KX (gt SL (num E)) < gt R.KX (num E) := by rwa [hs.2, hR.kx, hσ]
        have hch := chain_ok hR h hs (by rwa [hσ]) hl hn (by rwa [hσ]) hr
        simp only [sweep1, hfind, hce', ite_true, hch, List.map_cons, List.map_nil]
      · -- a floor
        have hfl : c.X E < c.X (σ0 E) :=
          lt_of_le_of_ne (not_lt.1 hce) fun e => hL.ne E (hL.injX e).symm
        obtain ⟨C', h'⟩ := Pos.Inv.floorStep hL h hEl hmin hfl
        have hce' : ¬ gt R.KX (gt SL (num E)) < gt R.KX (num E) := by rwa [hs.2, hR.kx, hσ]
        have hst : sweep1 R (SL, acc) i = (SL, acc) := by
          simp only [sweep1, hfind, hce', ite_false]
        rw [hst]
        exact ih (i + 1) (by omega) σ C' SL acc (hins ▸ h') hs
    · have hfind : R.Ws.find? (fun k => decide (gt R.KY k = i)) = none :=
        hR.find_none.2 fun E e => hE ⟨E, by simpa using e⟩
      have hst : sweep1 R (SL, acc) i = (SL, acc) := by simp only [sweep1, hfind]
      have hins : low R num (i + 1) = low R num i := by
        ext F
        simp only [mem_low, Nat.lt_succ_iff_lt_or_eq]
        exact ⟨fun e => e.resolve_right fun e => hE ⟨F, e⟩, .inl⟩
      rw [hst]
      exact ih (i + 1) (by omega) σ C SL acc (hins ▸ h) hs

/-- **The cutting is right**: `cutL` computes a cutting of the room into good quads. -/
theorem cutL_ok (hR : RoomOk R num c σ0) (hL : c.Layout σ0) :
    ∃ S, c.Cut σ0 S ∧ cutL R = encS num σ0 S := by
  have h0 : low R num 0 = ∅ := by ext E; simp
  obtain ⟨S, h1, h2⟩ := down hR hL _ 0 (Nat.zero_add _) σ0 ∅ R.SG [] (h0 ▸ Pos.Inv.start σ0) hR.sg
  exact ⟨S, h1, by rw [cutL, List.range_eq_range', h2, List.nil_append]⟩

end

end Algorithm.Geo
