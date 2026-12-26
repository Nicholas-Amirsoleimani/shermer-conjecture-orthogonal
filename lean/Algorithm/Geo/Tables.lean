module

public import Algorithm.Geo.Defs
public import Rooms.Final

/-!
# From the polygons to the guards: numbers and tables

Not needed to read the final theorem.  The corner `j` of the polygon `C i` has the number `cnr C i j`.
Here: every number below `n` belongs to exactly one corner (`cnr_inj`, `cnr_surj`); the tables of the next
and of the previous corner are right (`nxt_ok`, `prv_ok`); the ranks have the order of the coordinates
(`rkX_lt`, `rkY_lt`); the list of the walls holds exactly the numbers of the walls (`walls_ok`).
-/

@[expose] public section

namespace Algorithm.Geo

open Rooms

/-! ## Blocks -/

/-- Entry `j` of block `p`. -/
theorem blk_get (f : ℕ → ℕ → ℕ) (z : List ℕ) {p j : ℕ} (hp : p < z.length) (hj : j < gt z p) :
    gt (blk f z) ((z.take p).sum + j) = (z.take p).sum + f (gt z p) j := by
  have h := flatMap_get
    (fun p => (List.range (gt z p)).map fun j => (z.take p).sum + f (gt z p) j)
    (List.range z.length) p (by simpa using hp) (j := j) (by simpa using hj)
  have h1 : (((List.range z.length).take p).map fun a =>
      ((List.range (gt z a)).map fun j => (z.take a).sum + f (gt z a) j).length) = z.take p := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_take,
      List.getElem_range]
    exact gt_eq _
  rw [h1] at h
  rw [gt_def, List.getD_eq_getElem?_getD, blk, h]
  simp [hj]

/-! ## Ranks -/

section Rank
variable {n : ℕ} {q : ℕ → ℝ}

/-- The rank of `i` is the number of smaller values. -/
theorem rank_eq {i : ℕ} (hi : i < n) :
    gt (rankT (table n q)) i = ((Finset.range n).filter fun m => q m < q i).card := by
  rw [rankT, length_table, gt_table _ hi, table, List.map_map, Finset.card_filter,
    ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  exact gt_table (fun j => if q m < q j then 1 else 0) hi

/-- The ranks have the order of the values. -/
theorem rank_lt {i j : ℕ} (hi : i < n) (hj : j < n) :
    gt (rankT (table n q)) i < gt (rankT (table n q)) j ↔ q i < q j := by
  have mono : ∀ {i j : ℕ}, i < n → j < n → q i < q j →
      gt (rankT (table n q)) i < gt (rankT (table n q)) j := by
    intro i j hi hj h
    rw [rank_eq hi, rank_eq hj]
    refine Finset.card_lt_card ⟨fun m hm => ?_, fun hs => ?_⟩
    · simp only [Finset.mem_filter] at hm ⊢
      exact ⟨hm.1, hm.2.trans h⟩
    · have := hs (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, h⟩)
      exact lt_irrefl _ (Finset.mem_filter.1 this).2
  refine ⟨fun h => ?_, mono hi hj⟩
  by_contra h1
  rcases (not_lt.1 h1).lt_or_eq with h2 | h2
  · exact lt_asymm h (mono hj hi h2)
  · rw [rank_eq hi, rank_eq hj, h2] at h
    exact lt_irrefl _ h

/-- A rank is less than the number of values. -/
theorem rank_lt_n {i : ℕ} (hi : i < n) : gt (rankT (table n q)) i < n := by
  rw [rank_eq hi]
  refine (Finset.card_lt_card (t := Finset.range n) ⟨Finset.filter_subset _ _, fun hs => ?_⟩).trans_eq
    (Finset.card_range n)
  exact lt_irrefl _ (Finset.mem_filter.1 (hs (Finset.mem_range.2 hi))).2

end Rank

/-! ## Numbers of corners -/

section Corners
variable {h : ℕ} {C : Fin (h + 1) → Polygon}

/-- The blocks of the polygons follow each other. -/
theorem off_add_le {i i' : Fin (h + 1)} (hi : i < i') : off C i + (C i).N ≤ off C i' := by
  have h1 : (C i).N + off C i =
      ∑ x ∈ insert i (Finset.univ.filter fun x => x < i), (C x).N := by
    rw [Finset.sum_insert (by simp)]; rfl
  rw [add_comm, h1]
  refine Finset.sum_le_sum_of_subset fun x hx => ?_
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rcases hx with rfl | hx
  · exact hi
  · exact hx.trans hi

/-- Different corners have different numbers. -/
theorem cnr_inj {i i' : Fin (h + 1)} {j : ZMod (C i).N} {j' : ZMod (C i').N}
    (e : cnr C i j = cnr C i' j') : (⟨i, j⟩ : Σ i, ZMod (C i).N) = ⟨i', j'⟩ := by
  have key : ∀ {i i' : Fin (h + 1)} (j : ZMod (C i).N) (j' : ZMod (C i').N), i < i' →
      cnr C i j < cnr C i' j' := by
    intro i i' j j' hi
    have h1 := off_add_le (C := C) hi
    have h2 := ZMod.val_lt j
    unfold cnr; omega
  rcases lt_trichotomy i i' with h1 | h1 | h1
  · exact absurd e (key j j' h1).ne
  · subst h1
    have h2 : j = j' := ZMod.val_injective _ (by unfold cnr at e; omega)
    rw [h2]
  · exact absurd e (key j' j h1).ne'

/-- Every number below `n` is the number of a corner. -/
theorem cnr_surj {k : ℕ} (hk : k < ∑ i, (C i).N) : ∃ i j, cnr C i j = k := by
  classical
  let f : (Σ i, ZMod (C i).N) → Fin (∑ i, (C i).N) := fun e => ⟨cnr C e.1 e.2, cnr_lt _ _⟩
  have hf : Function.Injective f := fun e e' h => cnr_inj (congrArg Fin.val h)
  have hb := (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by
    rw [Fintype.card_sigma, Fintype.card_fin]
    exact Finset.sum_congr rfl fun i _ => ZMod.card _⟩
  obtain ⟨e, he⟩ := hb.2 ⟨k, hk⟩
  exact ⟨e.1, e.2, congrArg Fin.val he⟩

theorem getD_cnr (i : Fin (h + 1)) (j : ZMod (C i).N) :
    (corners C).getD (cnr C i j) (0, 0) = (C i).corner j := by
  rw [List.getD_eq_getElem?_getD, corners_cnr]; rfl

theorem length_input_fst : (input C).1.length = h + 1 := by simp [input_fst]

theorem gt_input_fst (i : Fin (h + 1)) : gt (input C).1 i = (C i).N := by
  rw [input_fst, gt_map _ _ (by simpa using Nat.le_of_lt_succ i.2)]; simp

theorem sum_take_input (i : Fin (h + 1)) : ((input C).1.take i).sum = off C i := by
  rw [input_fst, ← List.map_take,
    ← List.sum_toFinset _ ((List.nodup_finRange _).sublist (List.take_sublist _ _)), off]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_take_iff_getElem, List.getElem_finRange]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simp only [List.length_finRange, lt_inf_iff] at ha
    simpa [Fin.lt_def] using ha.1
  · intro hx; exact ⟨x.1, by simpa using hx, by simp⟩

/-- An entry of a table made of the blocks of the polygons. -/
theorem blk_cnr (f : ℕ → ℕ → ℕ) (i : Fin (h + 1)) (j : ZMod (C i).N) :
    gt (blk f (input C).1) (cnr C i j) = off C i + f (C i).N j.val := by
  have h1 := blk_get f (input C).1 (p := i) (j := j.val) (by rw [length_input_fst]; exact i.2)
    (by rw [gt_input_fst]; exact ZMod.val_lt j)
  rwa [sum_take_input, gt_input_fst] at h1

theorem val_succ {N : ℕ} [NeZero N] (j : ZMod N) :
    (j + 1).val = if j.val + 1 = N then 0 else j.val + 1 := by
  have h1 := ZMod.val_lt j
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  split_ifs with h2
  · rw [h2, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- The table of the next corner. -/
theorem nxt_ok (i : Fin (h + 1)) (j : ZMod (C i).N) :
    gt (nxtL (input C).1) (cnr C i j) = cnr C i (j + 1) := by
  rw [nxtL, blk_cnr, cnr, val_succ]

/-- The table of the previous corner. -/
theorem prv_ok (i : Fin (h + 1)) (j : ZMod (C i).N) :
    gt (prvL (input C).1) (cnr C i j) = cnr C i (j - 1) := by
  rw [prvL, blk_cnr, cnr]
  have h1 := val_succ (j - 1)
  rw [sub_add_cancel] at h1
  have h2 := ZMod.val_lt (j - 1)
  split_ifs at h1 ⊢ <;> omega

/-- The ranks of the abscissas have the order of the abscissas. -/
theorem rkX_lt (i i' : Fin (h + 1)) (j : ZMod (C i).N) (j' : ZMod (C i').N) :
    gt (rankT (input C).2.1) (cnr C i j) < gt (rankT (input C).2.1) (cnr C i' j') ↔
      ((C i).corner j).1 < ((C i').corner j').1 := by
  rw [input_x, rank_lt (cnr_lt i j) (cnr_lt i' j'), getD_cnr, getD_cnr]

/-- The ranks of the heights have the order of the heights. -/
theorem rkY_lt (i i' : Fin (h + 1)) (j : ZMod (C i).N) (j' : ZMod (C i').N) :
    gt (rankT (input C).2.2) (cnr C i j) < gt (rankT (input C).2.2) (cnr C i' j') ↔
      ((C i).corner j).2 < ((C i').corner j').2 := by
  rw [input_y, rank_lt (cnr_lt i j) (cnr_lt i' j'), getD_cnr, getD_cnr]

theorem rkX_eq (i i' : Fin (h + 1)) (j : ZMod (C i).N) (j' : ZMod (C i').N) :
    gt (rankT (input C).2.1) (cnr C i j) = gt (rankT (input C).2.1) (cnr C i' j') ↔
      ((C i).corner j).1 = ((C i').corner j').1 := by
  rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt, rkX_lt, rkX_lt, not_lt, not_lt]

theorem rkX_lt_n (i : Fin (h + 1)) (j : ZMod (C i).N) :
    gt (rankT (input C).2.1) (cnr C i j) < ∑ i, (C i).N := by
  rw [input_x]; exact rank_lt_n (cnr_lt i j)

theorem rkY_lt_n (i : Fin (h + 1)) (j : ZMod (C i).N) :
    gt (rankT (input C).2.2) (cnr C i j) < ∑ i, (C i).N := by
  rw [input_y]; exact rank_lt_n (cnr_lt i j)

end Corners

/-! ## Numbers of walls -/

section WallNum
variable {h : ℕ} {C : Fin (h + 1) → Polygon}

theorem num_inj : Function.Injective (num : Wall C → ℕ) := fun _ _ h => Subtype.ext (cnr_inj h)

theorem num_lt (e : Wall C) : num e < ∑ i, (C i).N := cnr_lt _ _

/-- The list of the walls. -/
theorem walls_ok (k : ℕ) :
    k ∈ wallsL (nxtL (input C).1) (rankT (input C).2.1) ↔ ∃ e : Wall C, num e = k := by
  simp only [wallsL, List.mem_filter, List.mem_range, length_rx, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨i, j, rfl⟩ := cnr_surj h1
    rw [nxt_ok, rkX_eq] at h2
    exact ⟨⟨⟨i, j⟩, h2⟩, rfl⟩
  · rintro ⟨e, rfl⟩
    refine ⟨num_lt e, ?_⟩
    rw [num, nxt_ok, rkX_eq]
    exact e.2

theorem nodup_walls (nx rx : List ℕ) : (wallsL nx rx).Nodup := List.nodup_range.filter _

theorem num_next (e : Wall C) :
    num (nextW C e) = gt (nxtL (input C).1) (gt (nxtL (input C).1) (num e)) := by
  rw [num, num, nxt_ok, nxt_ok]; rfl

theorem num_prev (e : Wall C) :
    num ((nextW C).symm e) = gt (prvL (input C).1) (gt (prvL (input C).1) (num e)) := by
  rw [num, num, prv_ok, prv_ok]; rfl

end WallNum

end Algorithm.Geo
