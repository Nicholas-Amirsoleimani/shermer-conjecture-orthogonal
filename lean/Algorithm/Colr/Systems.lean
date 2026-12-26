module

public import RightAngle.Greedy

/-!
# What the conditions on the colors of tracks depend on

Small additions to `RightAngle/Greedy.lean`, for a system `D : Occ V ι β` of tracks and blocks.
`GoodOn` looks only at the colors of the tracks of `Z` (`GoodOn.congr`) and only at the kinds of the
blocks that occur (`goodOn_congr_kind`), and so does the set `rel` of the blocks that ask something of a
track (`rel_congr_kind`).  In a larger set a track has more conditions (`rel_mono`).
-/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle
namespace Occ
variable {V ι β : Type*} (D : Occ V ι β)

/-- `BC` looks only at the colors on `Z`. -/
theorem BC_congr {k : Kind} {Z : Finset V} {phi psi : V → Col} (hp : ∀ t ∈ Z, psi t = phi t) {b : β}
    (h : D.BC k Z phi b) : D.BC k Z psi b := by
  cases k with
  | sum =>
    intro hne hsub
    rw [Finset.sum_congr rfl fun t ht => hp t (hsub ht)]
    exact h hne hsub
  | uni a =>
    intro hne
    obtain ⟨c, hc, h1⟩ := h hne
    refine ⟨c, hc, ?_⟩
    rw [← h1]
    congr 1
    exact filter_congr fun t ht => by rw [hp t (mem_inter.1 ht).2]
  | skip => trivial

/-- `GoodOn` looks only at the colors on `Z`. -/
theorem GoodOn.congr {D : Occ V ι β} {Adj : V → V → Prop} {k : β → Kind} {Z : Finset V}
    {phi psi : V → Col} (h : D.GoodOn Adj k Z phi) (hp : ∀ t ∈ Z, psi t = phi t) :
    D.GoodOn Adj k Z psi :=
  ⟨fun t ht => by rw [hp t ht]; exact h.ne0 t ht,
    fun t ht u hu htu => by rw [hp t ht, hp u hu]; exact h.prop t ht u hu htu,
    fun b => D.BC_congr hp (h.bc b)⟩

/-- A block without entries has no condition. -/
theorem BC_of_no_entry {b : β} (hb : ∀ e ∈ D.E, D.blk e ≠ b) (k : Kind) (Z : Finset V)
    (phi : V → Col) : D.BC k Z phi b := by
  cases k with
  | sum =>
    rintro ⟨t, ht⟩ _
    obtain ⟨e, he, _, h1⟩ := D.exists_of_mem_supp ht
    exact absurd h1 (hb e he)
  | uni a =>
    rintro ⟨t, ht⟩
    obtain ⟨e, he, _, h1⟩ := D.exists_of_mem_dbl (mem_inter.1 ht).1
    exact absurd h1 (hb e he)
  | skip => trivial

/-- `GoodOn` looks only at the kinds of the blocks that occur. -/
theorem GoodOn.congr_kind {D : Occ V ι β} {Adj : V → V → Prop} {k k' : β → Kind} {Z : Finset V}
    {phi : V → Col} (h : D.GoodOn Adj k Z phi) (hk : ∀ e ∈ D.E, k' (D.blk e) = k (D.blk e)) :
    D.GoodOn Adj k' Z phi := by
  refine ⟨h.ne0, h.prop, fun b => ?_⟩
  by_cases hb : ∃ e ∈ D.E, D.blk e = b
  · obtain ⟨e, he, rfl⟩ := hb
    rw [hk e he]
    exact h.bc _
  · exact D.BC_of_no_entry (fun e he h1 => hb ⟨e, he, h1⟩) _ _ _

/-- `GoodOn` for two tables of kinds that agree on the blocks that occur. -/
theorem goodOn_congr_kind {D : Occ V ι β} {Adj : V → V → Prop} {k k' : β → Kind} {Z : Finset V}
    {phi : V → Col} (hk : ∀ e ∈ D.E, k' (D.blk e) = k (D.blk e)) :
    D.GoodOn Adj k' Z phi ↔ D.GoodOn Adj k Z phi :=
  ⟨fun h => h.congr_kind fun e he => (hk e he).symm, fun h => h.congr_kind hk⟩

/-- `rel` looks only at the kinds of the blocks that occur. -/
theorem rel_congr_kind {k k' : β → Kind} (hk : ∀ e ∈ D.E, k' (D.blk e) = k (D.blk e))
    (Z : Finset V) (t : V) : D.rel k' Z t = D.rel k Z t := by
  unfold rel
  refine filter_congr fun b hb => ?_
  obtain ⟨e, he, rfl⟩ := mem_image.1 hb
  rw [hk e (D.mem_ends.1 he).1]

theorem asks_mono {k : Kind} {Y Z : Finset V} (h : Y ⊆ Z) {t : V} {b : β} (ha : D.Asks k Y t b) :
    D.Asks k Z t b := by
  cases k with
  | sum => exact ⟨ha.1, ha.2.trans h⟩
  | uni a => exact ha
  | skip => exact ha

/-- In a larger set more blocks ask something of `t`. -/
theorem rel_mono {Y Z : Finset V} (h : Y ⊆ Z) (k : β → Kind) (t : V) : D.rel k Y t ⊆ D.rel k Z t :=
  fun _ hb => D.mem_rel.2 (D.asks_mono h (D.mem_rel.1 hb))

/-- In a larger set the track `t` has more conditions. -/
theorem conds_mono (Adj : V → V → Prop) {Y Z : Finset V} (h : Y ⊆ Z) (k : β → Kind) (t : V) :
    (Y.filter (Adj t)).card + (D.rel k Y t).card ≤ (Z.filter (Adj t)).card + (D.rel k Z t).card :=
  Nat.add_le_add (card_le_card (filter_subset_filter _ h)) (card_le_card (D.rel_mono h k t))

end Occ
end RightAngle
