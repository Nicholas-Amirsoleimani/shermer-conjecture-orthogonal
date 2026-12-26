module

public import Algorithm.Geo.Tables

/-!
# From the polygons to the guards: the guards

Not needed to read the final theorem.  Two things are shown here.

* The numbers `cnum u` of the corners of the room are the numbers of the corners of the polygons
  (`cnum_get`), different corners have different numbers (`cnum_inj`), and the list `cls` for the color
  `x` consists of the numbers of the corners at which some quad has the color `x` (`cls_ok`).
* `geo_ok_of`: if for all small `ε` the tables that `geo` makes belong to a model of the moved room and to
  a coloring of it with few breaks, then the output of `geo` is right for the region itself.  The output does
  not depend on `ε`; this is why one list works for all small `ε`, and so in the limit.
-/

@[expose] public section

namespace Algorithm.Geo

open RightAngle Rooms Filter Topology

/-! ## The shortest of four lists -/

theorem foldl_shortest (C : ℕ → List ℕ) : ∀ (l : List ℕ) (a : List ℕ),
    let r := l.foldl (fun a x => if (C x).length < a.length then C x else a) a
    (r = a ∨ ∃ x ∈ l, r = C x) ∧ r.length ≤ a.length ∧ ∀ x ∈ l, r.length ≤ (C x).length
  | [], a => by simp
  | y :: l, a => by
    obtain ⟨h1, h2, h3⟩ := foldl_shortest C l (if (C y).length < a.length then C y else a)
    simp only [List.foldl_cons]
    generalize l.foldl (fun a x => if (C x).length < a.length then C x else a)
      (if (C y).length < a.length then C y else a) = r at h1 h2 h3 ⊢
    by_cases h : (C y).length < a.length
    · simp only [h, ite_true] at h1 h2
      refine ⟨.inr ?_, by omega, fun x hx => ?_⟩
      · rcases h1 with h1 | ⟨x, hx, h1⟩
        · exact ⟨y, by simp, h1⟩
        · exact ⟨x, by simp [hx], h1⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact h2
        · exact h3 x hx
    · simp only [h, ite_false] at h1 h2
      refine ⟨?_, h2, fun x hx => ?_⟩
      · rcases h1 with h1 | ⟨x, hx, h1⟩
        · exact .inl h1
        · exact .inr ⟨x, by simp [hx], h1⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact h3 x hx

/-- `shortest C` is one of the four lists, and four times its length is at most the sum of the lengths. -/
theorem shortest_ok (C : ℕ → List ℕ) : (∃ x < 4, shortest C = C x) ∧
    4 * (shortest C).length ≤ (C 0).length + (C 1).length + (C 2).length + (C 3).length := by
  obtain ⟨h1, -, h3⟩ := foldl_shortest C (List.range 4) (C 0)
  refine ⟨?_, ?_⟩
  · rcases h1 with h1 | ⟨x, hx, h1⟩
    · exact ⟨0, by norm_num, h1⟩
    · exact ⟨x, List.mem_range.1 hx, h1⟩
  · have a0 := h3 0 (by simp)
    have a1 := h3 1 (by simp)
    have a2 := h3 2 (by simp)
    have a3 := h3 3 (by simp)
    simp only [shortest]
    omega

/-- A sum over the four colors. -/
theorem sum_colN (g : ℕ → ℕ) : ∑ x : Col, g (colN x) = g 0 + g 1 + g 2 + g 3 := by
  have h : (Finset.univ : Finset Col) = {(0, 0), (0, 1), (1, 0), (1, 1)} := by decide
  have h0 : colN (0, 0) = 0 := by decide
  have h1 : colN (0, 1) = 1 := by decide
  have h2 : colN (1, 0) = 2 := by decide
  have h3 : colN (1, 1) = 3 := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, h0, h1, h2, h3]
  omega

/-! ## The classes of the colors -/

section Classes
variable {W : Type*} [Fintype W] [DecidableEq W] {num : W → ℕ} {n : ℕ} {c : Pos W} {σ : Equiv.Perm W}
  {R : Rm} {M : Pos.Model c σ} {m : Mst} {nm : M.Q → ℕ}

/-- The function `cn` gives the number of the corner at the first end of a side. -/
theorem cn_ok (hM : RepM num n M m nm) (s : Sd M.Q) :
    cn R.BL R.WH m.CW (4 * nm s.1 + s.2) = cnum R num (M.cn s) := by
  by_cases h : s.Even
  · rw [M.cn_even h, cn, ite_eq_left ((side_even nm s).2 h), hM.cw, cnum_inl]
  · rw [M.cn_odd h, cn, ite_eq_right (fun h' => h ((side_even nm s).1 h')), hM.cw, cnum_inr]

/-- The list `cls` for the color `x` holds the numbers of the corners in the class of `x`. -/
theorem cls_ok (hM : RepM num n M m nm) {f : Sd M.Q → Col × Col} {FL : List (ℕ × ℕ)}
    (hf : ∀ s : Sd M.Q, FL.getD (4 * nm s.1 + s.2) (0, 0) = (colN (f s).1, colN (f s).2))
    (hi : ∀ u, cnum R num u < R.n) (x : Col) (v : ℕ) :
    v ∈ cls R m.CW FL (colN x) ↔ ∃ u ∈ M.cls f x, cnum R num u = v := by
  have key : ∀ s : Sd M.Q, ((cn R.BL R.WH m.CW (4 * nm s.1 + s.2) = v ∧
        (FL.getD (4 * nm s.1 + s.2) (0, 0)).1 = colN x) ∨
      (cn R.BL R.WH m.CW (nxs (4 * nm s.1 + s.2)) = v ∧
        (FL.getD (4 * nm s.1 + s.2) (0, 0)).2 = colN x)) ↔
      (cnum R num (M.cn s) = v ∧ (f s).1 = x) ∨ (cnum R num (M.cn s.nx) = v ∧ (f s).2 = x) := by
    intro s
    rw [nxs_side, cn_ok hM, cn_ok hM, hf]
    simp only [colN_inj.eq_iff]
  simp only [cls, List.mem_filter, List.mem_range, List.any_eq_true, decide_eq_true_eq, hM.cwl,
    Pos.Model.cls, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨-, k, hk, h⟩
    obtain ⟨s, rfl⟩ := hM.cx.side_surj hk
    rcases (key s).1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, ⟨s, .inl ⟨rfl, h2⟩⟩, h1⟩
    · exact ⟨_, ⟨s, .inr ⟨rfl, h2⟩⟩, h1⟩
  · rintro ⟨u, ⟨s, h⟩, rfl⟩
    refine ⟨hi u, _, side_lt hM.cx.lt s, (key s).2 ?_⟩
    rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact .inl ⟨rfl, h2⟩
    · exact .inr ⟨rfl, h2⟩

/-- So the list is as long as the class is large. -/
theorem length_cls (hM : RepM num n M m nm) {f : Sd M.Q → Col × Col} {FL : List (ℕ × ℕ)}
    (hf : ∀ s : Sd M.Q, FL.getD (4 * nm s.1 + s.2) (0, 0) = (colN (f s).1, colN (f s).2))
    (hi : ∀ u, cnum R num u < R.n) (hj : Function.Injective (cnum R num)) (x : Col) :
    (cls R m.CW FL (colN x)).length = (M.cls f x).card := by
  classical
  have hnd : (cls R m.CW FL (colN x)).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_image_of_injective _ hj]
  congr 1
  ext v
  rw [List.mem_toFinset, Finset.mem_image]
  exact cls_ok hM hf hi x v

/-- The shortest class: it is the class of a color `x0`, and it has at most a quarter of all corners and
breaks. -/
theorem shortest_cls (hM : RepM num n M m nm) {f : Sd M.Q → Col × Col} {FL : List (ℕ × ℕ)}
    (hf : ∀ s : Sd M.Q, FL.getD (4 * nm s.1 + s.2) (0, 0) = (colN (f s).1, colN (f s).2))
    (hc : M.C.IsColouring f) (hi : ∀ u, cnum R num u < R.n) (hj : Function.Injective (cnum R num)) :
    (∃ x0, ∀ u, cnum R num u ∈ shortest (fun x => cls R m.CW FL x) ↔ u ∈ M.cls f x0) ∧
      4 * (shortest fun x => cls R m.CW FL x).length ≤
        2 * Fintype.card W + QuadComplex.breaks f := by
  obtain ⟨⟨k, hk, h1⟩, h2⟩ := shortest_ok fun x => cls R m.CW FL x
  refine ⟨?_, ?_⟩
  · obtain ⟨x0, rfl⟩ := colN_surj hk
    refine ⟨x0, fun u => ?_⟩
    rw [h1, cls_ok hM hf hi]
    constructor
    · rintro ⟨u', h, h'⟩; rwa [← hj h']
    · exact fun h => ⟨u, h, rfl⟩
  · refine h2.trans (le_trans (le_of_eq ?_) (M.sum_cls hc))
    rw [← sum_colN fun x => (cls R m.CW FL x).length]
    exact Finset.sum_congr rfl fun x _ => length_cls hM hf hi hj x

end Classes

/-! ## Polygons that are turned round -/

section Rev
variable {W T : Type*} [Fintype W] [DecidableEq W] {σ : Equiv.Perm W} {d : W → Prop}
  (hd : ∀ E, d (σ E) ↔ d E) {lam : W → T}

/-- Turning polygons round does not lead from one polygon to another. -/
theorem revP_lam (l1 : ∀ E, lam (σ E) = lam E) (E : W) : lam (Pos.revP σ d hd E) = lam E := by
  by_cases h : d E
  · rw [Pos.revP_pos _ h, l1]
  · rw [Pos.revP_neg _ h]
    have := l1 (σ.symm E)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm

/-- If every predicate that is constant along `σ` is constant on each polygon, the same holds after some
polygons are turned round. -/
theorem revP_const (l1 : ∀ E, lam (σ E) = lam E)
    (l2 : ∀ E F, lam E = lam F → ∀ p : W → Prop, (∀ x, p (σ x) ↔ p x) → (p E ↔ p F)) :
    ∀ E F, lam E = lam F → ∀ p : W → Prop, (∀ x, p (Pos.revP σ d hd x) ↔ p x) → (p E ↔ p F) := by
  classical
  intro E F hEF p hp
  have key := l2 E F hEF (fun x => if lam x = lam E then p x else True) (fun x => by
    simp only [l1]
    by_cases hx : lam x = lam E
    · simp only [hx, ite_true]
      by_cases h : d x
      · have := hp x; rwa [Pos.revP_pos _ h] at this
      · have h' : ¬ d (σ x) := by rwa [hd]
        have := hp (σ x)
        rw [Pos.revP_neg _ h', Equiv.symm_apply_apply] at this; exact this.symm
    · simp [hx])
  simpa [hEF.symm] using key

end Rev

/-! ## The corners of the region -/

section Region
variable {h : ℕ} {C : Fin (h + 1) → Rooms.Polygon} {P : Set Pt}

/-- Every polygon has a vertical edge. -/
theorem lam_surj : Function.Surjective fun e : Wall C => e.1.1 := by
  intro i
  by_cases h0 : (C i).V 0
  · exact ⟨⟨⟨i, 0⟩, h0⟩, rfl⟩
  · exact ⟨⟨⟨i, _⟩, Polygon.not_V h0⟩, rfl⟩

theorem nonempty_wall : Nonempty (Wall C) := ⟨(lam_surj 0).choose⟩

variable {d : Wall C → Prop}
  (hl : ∀ e : Wall C, dirL (input C).1 (rankT (input C).2.1) (rankT (input C).2.2) (num e) = true ↔ d e)
include hl

/-- The corner with the number `cnum u` is the corner `u` of the room.  (`hl` is `lft_ok`.) -/
theorem cnum_get (u : Wall C ⊕ Wall C) :
    (corners C)[cnum (roomOf C) num u]? = some (((places C).rev d).pc u) := by
  have hlt : ∀ e : Wall C, num e < (rankT (input C).2.1).length := fun e => by
    rw [length_rx]; exact num_lt e
  have en : ∀ e : Wall C, num e = cnr C e.1.1 e.1.2 := fun _ => rfl
  rcases u with e | e
  · rw [cnum_inl, roomOf, room_BL (hlt e)]
    by_cases hde : d e
    · rw [ite_eq_left ((hl e).2 hde), en, nxt_ok, corners_cnr, ← places_b]
      simp [Pos.pc, Pos.b, Pos.rev, hde]
    · rw [ite_eq_right (fun h' => hde ((hl e).1 h')), en, corners_cnr, ← places_w]
      simp [Pos.pc, Pos.b, Pos.w, Pos.rev, hde]
  · rw [cnum_inr, roomOf, room_WH (hlt e)]
    by_cases hde : d e
    · rw [ite_eq_left ((hl e).2 hde), en, corners_cnr, ← places_w]
      simp [Pos.pc, Pos.w, Pos.rev, hde]
    · rw [ite_eq_right (fun h' => hde ((hl e).1 h')), en, nxt_ok, corners_cnr, ← places_b]
      simp [Pos.pc, Pos.b, Pos.w, Pos.rev, hde]

theorem cnum_lt (u : Wall C ⊕ Wall C) : cnum (roomOf C) num u < (roomOf C).n := by
  rw [roomOf_n, ← length_corners]
  exact (List.getElem?_eq_some_iff.1 (cnum_get hl u)).1

/-- Different corners of the room have different numbers. -/
theorem cnum_inj {σ : Equiv.Perm (Wall C)} (hraw : ((places C).rev d).Raw σ P) :
    Function.Injective (cnum (roomOf C) (num : Wall C → ℕ)) := by
  intro u v e
  have h1 := cnum_get hl u
  rw [e, cnum_get hl v] at h1
  exact hraw.pc_inj (Option.some.inj h1).symm

end Region

/-! ## The end: from the moved rooms to the region -/

/-- The three hypotheses of `Model.facts` for the walls of a region, whichever polygons are turned round:
`fun e => e.1.1` is the name of the polygon of a wall. -/
theorem lam_wall {h : ℕ} {C : Fin (h + 1) → Rooms.Polygon} {d : Wall C → Prop}
    (hd : ∀ e, d (nextW C e) ↔ d e) :
    Function.Surjective (fun e : Wall C => e.1.1) ∧
      (∀ E, (fun e : Wall C => e.1.1) (Pos.revP (nextW C) d hd E) = (fun e : Wall C => e.1.1) E) ∧
      ∀ E F, (fun e : Wall C => e.1.1) E = (fun e : Wall C => e.1.1) F →
        ∀ p : Wall C → Prop, (∀ x, p (Pos.revP (nextW C) d hd x) ↔ p x) → (p E ↔ p F) :=
  ⟨lam_surj, revP_lam hd (lam := fun e : Wall C => e.1.1) fun _ => rfl,
    revP_const hd (lam := fun e : Wall C => e.1.1) (fun _ => rfl) fun _ _ hef _ hp => polygon_const hp hef⟩

/-- **The output is right for the region**, if for all small `ε` the tables belong to a model of the moved
room and to a coloring of it with at most `h` breaks.  (`hl` is `lft_ok`.) -/
theorem geo_ok_of {col : ℕ → List ℕ → List (ℕ × ℕ)} {h : ℕ} {C : Fin (h + 1) → Rooms.Polygon} {P : Set Pt}
    (hR : IsRegion C P) {d : Wall C → Prop} (hd : ∀ e, d (nextW C e) ↔ d e)
    (hraw : ((places C).rev d).Raw (Pos.revP (nextW C) d hd) P)
    (hl : ∀ e : Wall C,
      dirL (input C).1 (rankT (input C).2.1) (rankT (input C).2.2) (num e) = true ↔ d e)
    (hM : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ (M : Pos.Model (((places C).rev d).mv (Pos.revP (nextW C) d hd) ε) (Pos.revP (nextW C) d hd))
        (nm : M.Q → ℕ) (f : Sd M.Q → Col × Col),
        RepM num (roomOf C).n M (modelL (roomOf C).n (cutL (roomOf C))) nm ∧ M.C.IsColouring f ∧
        QuadComplex.breaks f + 1 ≤ h + 1 ∧
        ∀ s : Sd M.Q, (colorAll col (modelL (roomOf C).n (cutL (roomOf C))).q
          (modelL (roomOf C).n (cutL (roomOf C))).Gl).getD (4 * nm s.1 + s.2) (0, 0) =
            (colN (f s).1, colN (f s).2)) :
    (geo col (input C)).length ≤ ((∑ i, (C i).N) + h) / 4 ∧
      (∀ i ∈ geo col (input C), i < ∑ i, (C i).N) ∧
      ∀ x ∈ P, ∃ i ∈ geo col (input C), ∃ g, (corners C)[i]? = some g ∧ segment ℝ g x ⊆ P := by
  classical
  have hi := cnum_lt hl
  have hj := cnum_inj hl hraw
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨ε, M, nm, f, h1, h2, h3, h4⟩ := hM.exists
    have h5 := (shortest_cls h1 h4 h2 hi hj).2
    rw [← geo_input, card_walls] at h5
    omega
  · intro i hi'
    rw [geo_input] at hi'
    obtain ⟨⟨k, -, h1⟩, -⟩ := shortest_ok fun x => cls (roomOf C) (modelL (roomOf C).n (cutL (roomOf C))).CW
      (colorAll col (modelL (roomOf C).n (cutL (roomOf C))).q (modelL (roomOf C).n (cutL (roomOf C))).Gl) x
    rw [h1] at hi'
    have h2 := List.mem_range.1 (List.mem_filter.1 hi').1
    rwa [roomOf_n] at h2
  · let G : Finset (Wall C ⊕ Wall C) :=
      Finset.univ.filter fun v => cnum (roomOf C) num v ∈ geo col (input C)
    have key : ∀ x ∈ P, ∃ v ∈ G, segment ℝ (((places C).rev d).pc v) x ⊆ P := by
      refine hraw.guards_of hR.regular (hM.mono ?_).frequently
      rintro ε ⟨M, nm, f, h1, h2, -, h4⟩ x hx1 hx2
      obtain ⟨x0, h5⟩ := (shortest_cls h1 h4 h2 hi hj).1
      obtain ⟨E, A, R, L, a1, a2, a3, a4⟩ := M.cls_see h2 x0 x hx1 hx2
      refine ⟨E, A, R, L, a1, a2, a3, ?_⟩
      simpa only [G, Finset.mem_filter, Finset.mem_univ, true_and, geo_input, h5] using a4
    intro x hx
    obtain ⟨v, h1, h2⟩ := key x hx
    exact ⟨_, (Finset.mem_filter.1 h1).2, _, cnum_get hl v, h2⟩

end Algorithm.Geo
