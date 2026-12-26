module

public import RightAngle.RingRegion

/-!
# A region without cycle as a system of tracks

Not needed to read the final theorem.  The proof of Theorem 3 goes from a region of a complex to a tree of
quads with names for the tracks in several steps, with new names on the way.  The program works with the
tracks of the region itself.  Here a region of kind (T), or a single straight quad, becomes a tree with
names (`LTree`) in which the names *are* the tracks of the region (`Body.Trk`).

* `Lab c K s A L`: looking out of the side `s` one sees the quads `K` as the tree `A` (`Look`), and `L` is
  the same tree with the names.  A quad may have only one closed side in the theory of `Sys`; every other
  wall `s` becomes an exit with the name `s`.
* `TreeRep`: what the tree `L` knows about the region.  `exists_tree`: there is one.  `rb_tree`: the region
  with its links is a tree in the sense of `Body`.
* `Sys.restrict`, `Spine.restrict`: a system of tracks with fewer exits.
* `TreeRep.sys`: the system of tracks of the region with the exits `E0`; `TreeRep.exists_spine`: its spines.
* `Painted`: the coloring that belongs to colors (axes) of the tracks. `Painted.paints`: it has no breaks.
  `TreeRep.signs`, `TreeRep.track`, `TreeRep.goodS`: the sign rule for "the signed pairs are opposite", and
  a block that is good for the colors of the tracks is good for the painted region.
-/

@[expose] public section

namespace Algorithm.Colr.Bridge
open RightAngle

set_option synthInstance.maxHeartbeats 400000 in
theorem col_quad : ∀ a b u : Col, a ≠ 0 → b ≠ 0 → b ≠ a →
    [u, u + a, u + a + b, u + a + b + a].Nodup ∧ u + a + (u + a + b) = b := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
theorem col_all : ∀ a b u c : Col, a ≠ 0 → b ≠ 0 → b ≠ a →
    c ∈ [u, u + a, u + a + b, u + a + b + a] := by decide +kernel
theorem col_add2 : ∀ a b : Col, a + b + b = a := by decide +kernel

end Algorithm.Colr.Bridge

open Finset Classical RightAngle RightAngle.QuadComplex

set_option linter.unusedSectionVars false

noncomputable section

namespace Algorithm.Colr
namespace Bridge

variable {Q V : Type*} [Fintype Q] {S : QuadComplex Q} {tr : Sd Q → V}

/-! ## The tree with names that is seen from a side -/

/-- `L` is the tree `A` that is seen from the side `s`, with the names `tr` for the tracks. `c` is the
number of closed sides that the quad of `s` has before `s`: a wall stays closed only for `c = 0`. -/
inductive Lab (S : QuadComplex Q) (tr : Sd Q → V) :
    ℕ → Finset Q → Sd Q → Side (Sd Q) → LSide V (Sd Q) → Prop
  | stay (s : Sd Q) : S.glue s = none → Lab S tr 0 ∅ s .closed .closed
  | wall (c : ℕ) (s : Sd Q) : S.glue s = none → Lab S tr (c + 1) ∅ s .closed (.exit s)
  | exit (c : ℕ) (s : Sd Q) : S.lk s ≠ s → Lab S tr c ∅ s (.exit s) (.exit s)
  | quad (c : ℕ) (s t : Sd Q) {K1 K2 K3 : Finset Q} {A1 A2 A3 : Side (Sd Q)} {L1 L2 L3 : LSide V (Sd Q)} :
      S.HL s t → tr s = tr t → Lab S tr 0 K1 t.nx A1 L1 → Lab S tr (0 + A1.isClosed) K2 t.nx.nx A2 L2 →
      Lab S tr (0 + A1.isClosed + A2.isClosed) K3 t.nx.nx.nx A3 L3 → t.1 ∉ K1 → t.1 ∉ K2 → t.1 ∉ K3 →
      Disjoint K1 K2 → Disjoint K1 K3 → Disjoint K2 K3 →
      Lab S tr c (insert t.1 (K1 ∪ (K2 ∪ K3))) s (.quad A1 A2 A3) (.quad (tr t.nx) L1 L2 L3)

theorem exists_lab {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} (h : S.Look K s A) :
    (∀ x y, S.HL x y → x.1 ∈ K → tr y = tr x) → ∀ c, ∃ L, Lab S tr c K s A L := by
  induction h with
  | wall s h =>
    intro _ c
    cases c with
    | zero => exact ⟨_, .stay s h⟩
    | succ c => exact ⟨_, .wall c s h⟩
  | exit s h => intro _ c; exact ⟨_, .exit c s h⟩
  | @quad s t K1 K2 K3 A1 A2 A3 h1 h2 _ _ _ n1 n2 n3 d1 d2 d3 _ ih1 ih2 ih3 =>
    intro hl c
    obtain ⟨L1, l1⟩ := ih1 (fun x y h hx => hl x y h (by simp [hx])) 0
    obtain ⟨L2, l2⟩ := ih2 (fun x y h hx => hl x y h (by simp [hx])) (0 + A1.isClosed)
    obtain ⟨L3, l3⟩ := ih3 (fun x y h hx => hl x y h (by simp [hx])) (0 + A1.isClosed + A2.isClosed)
    have h3 : S.HL s t := ⟨h1, h2⟩
    exact ⟨_, .quad c s t h3 (hl t s h3.symm (by simp)) l1 l2 l3 n1 n2 n3 d1 d2 d3⟩

section Tracks
variable (hop : ∀ s : Sd Q, tr (op s) = tr s)
include hop

theorem tr_nx2 (t : Sd Q) : tr t.nx.nx = tr t := by rw [nx_nx, hop]
theorem tr_nx3 (t : Sd Q) : tr t.nx.nx.nx = tr t.nx := by rw [nx_nx, hop]

end Tracks

/-! ### Closed sides and four-ways -/

theorem Lab.isClosed {c : ℕ} {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} {L : LSide V (Sd Q)}
    (h : Lab S tr c K s A L) : L.forget.isClosed = if c = 0 then A.isClosed else 0 := by
  cases h <;> simp [LSide.forget]

theorem side_le {ι : Type*} (A : Side ι) : A.isClosed ≤ 1 := by cases A <;> simp [Side.isClosed]

section Quad
variable {d : ℕ} {t : Sd Q} {K1 K2 K3 : Finset Q} {A1 A2 A3 : Side (Sd Q)} {L1 L2 L3 : LSide V (Sd Q)}

theorem quad_isClosed (hd : d ≤ 1) (l1 : Lab S tr d K1 t.nx A1 L1)
    (l2 : Lab S tr (d + A1.isClosed) K2 t.nx.nx A2 L2)
    (l3 : Lab S tr (d + A1.isClosed + A2.isClosed) K3 t.nx.nx.nx A3 L3) :
    d + L1.forget.isClosed + L2.forget.isClosed + L3.forget.isClosed ≤ 1 ∧
      (d + L1.forget.isClosed + L2.forget.isClosed + L3.forget.isClosed = 0 ↔
        d + A1.isClosed + A2.isClosed + A3.isClosed = 0) := by
  rw [l1.isClosed, l2.isClosed, l3.isClosed]
  have h1 := side_le A1
  have h2 := side_le A2
  have h3 := side_le A3
  split_ifs <;> omega

theorem quad_closed (hd : d ≤ 1) (l1 : Lab S tr d K1 t.nx A1 L1)
    (l2 : Lab S tr (d + A1.isClosed) K2 t.nx.nx A2 L2)
    (l3 : Lab S tr (d + A1.isClosed + A2.isClosed) K3 t.nx.nx.nx A3 L3)
    (c1 : L1.forget.AtMostOneClosed 0) (c2 : L2.forget.AtMostOneClosed 0)
    (c3 : L3.forget.AtMostOneClosed 0) (y : V) :
    (LSide.quad y L1 L2 L3).forget.AtMostOneClosed d :=
  ⟨(quad_isClosed hd l1 l2 l3).1, c1, c2, c3⟩

theorem quad_fourWays (hd : d ≤ 1) (l1 : Lab S tr d K1 t.nx A1 L1)
    (l2 : Lab S tr (d + A1.isClosed) K2 t.nx.nx A2 L2)
    (l3 : Lab S tr (d + A1.isClosed + A2.isClosed) K3 t.nx.nx.nx A3 L3)
    (c1 : L1.forget.fourWays 0 = A1.fourWays 0) (c2 : L2.forget.fourWays 0 = A2.fourWays 0)
    (c3 : L3.forget.fourWays 0 = A3.fourWays 0) (y : V) :
    (LSide.quad y L1 L2 L3).forget.fourWays d = (Side.quad A1 A2 A3).fourWays d := by
  simp only [LSide.forget, Side.fourWays, c1, c2, c3, (quad_isClosed hd l1 l2 l3).2]

end Quad

theorem Lab.closed {c : ℕ} {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} {L : LSide V (Sd Q)}
    (h : Lab S tr c K s A L) : L.forget.AtMostOneClosed 0 := by
  induction h with
  | stay s h => trivial
  | wall c s h => trivial
  | exit c s h => trivial
  | quad c s t _ _ l1 l2 l3 _ _ _ _ _ _ ih1 ih2 ih3 =>
    exact quad_closed (Nat.zero_le _) l1 l2 l3 ih1 ih2 ih3 _

theorem Lab.fourWays {c : ℕ} {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} {L : LSide V (Sd Q)}
    (h : Lab S tr c K s A L) : L.forget.fourWays 0 = A.fourWays 0 := by
  induction h with
  | stay s h => rfl
  | wall c s h => rfl
  | exit c s h => rfl
  | quad c s t _ _ l1 l2 l3 _ _ _ _ _ _ ih1 ih2 ih3 =>
    exact quad_fourWays (Nat.zero_le _) l1 l2 l3 ih1 ih2 ih3 _

/-! ### The names -/

/-- The names `l` are the tracks of the quads `K`, without the track `r` of the entry. -/
structure Names (tr : Sd Q → V) (K : Finset Q) (r : V) (l : List V) : Prop where
  len : l.length = K.card
  sub : ∀ t ∈ l, ∃ x : Sd Q, x.1 ∈ K ∧ tr x = t
  mem : ∀ x : Sd Q, x.1 ∈ K → tr x = r ∨ tr x ∈ l

theorem quad_names (hop : ∀ s : Sd Q, tr (op s) = tr s) {t : Sd Q} {K1 K2 K3 : Finset Q}
    {L1 L2 L3 : LSide V (Sd Q)} (n1 : t.1 ∉ K1) (n2 : t.1 ∉ K2) (n3 : t.1 ∉ K3)
    (d1 : Disjoint K1 K2) (d2 : Disjoint K1 K3) (d3 : Disjoint K2 K3)
    (h1 : Names tr K1 (tr t.nx) L1.labels) (h2 : Names tr K2 (tr t.nx.nx) L2.labels)
    (h3 : Names tr K3 (tr t.nx.nx.nx) L3.labels) :
    Names tr (insert t.1 (K1 ∪ (K2 ∪ K3))) (tr t) (LSide.quad (tr t.nx) L1 L2 L3).labels where
  len := by
    rw [card_insert_of_notMem (by simp [n1, n2, n3]), card_union_of_disjoint
      (disjoint_union_right.2 ⟨d1, d2⟩), card_union_of_disjoint d3]
    simp only [LSide.labels, List.length_cons, List.length_append, h1.len, h2.len, h3.len]
  sub := by
    intro u hu
    simp only [LSide.labels, List.mem_cons, List.mem_append] at hu
    simp only [mem_insert, mem_union]
    rcases hu with rfl | hu | hu | hu
    · exact ⟨t.nx, Or.inl rfl, rfl⟩
    · obtain ⟨x, hx, h⟩ := h1.sub u hu; exact ⟨x, by tauto, h⟩
    · obtain ⟨x, hx, h⟩ := h2.sub u hu; exact ⟨x, by tauto, h⟩
    · obtain ⟨x, hx, h⟩ := h3.sub u hu; exact ⟨x, by tauto, h⟩
  mem := by
    intro x hx
    have e2 := tr_nx2 hop t
    have e3 := tr_nx3 hop t
    simp only [LSide.labels, List.mem_cons, List.mem_append]
    simp only [mem_insert, mem_union] at hx
    rcases hx with hx | hx | hx | hx
    · rcases side_cases t x hx with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl e2
      · exact Or.inr (Or.inl e3)
    · rcases h1.mem x hx with h | h <;> tauto
    · rcases h2.mem x hx with h | h
      · exact Or.inl (h.trans e2)
      · tauto
    · rcases h3.mem x hx with h | h
      · exact Or.inr (Or.inl (h.trans e3))
      · tauto

theorem Lab.names {c : ℕ} {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} {L : LSide V (Sd Q)}
    (h : Lab S tr c K s A L) (hop : ∀ s : Sd Q, tr (op s) = tr s) : Names tr K (tr s) L.labels := by
  induction h with
  | stay s h => exact ⟨rfl, by simp [LSide.labels], by simp⟩
  | wall c s h => exact ⟨rfl, by simp [LSide.labels], by simp⟩
  | exit c s h => exact ⟨rfl, by simp [LSide.labels], by simp⟩
  | quad c s t _ hst _ _ _ n1 n2 n3 d1 d2 d3 ih1 ih2 ih3 =>
    rw [hst]; exact quad_names hop n1 n2 n3 d1 d2 d3 ih1 ih2 ih3

/-! ### The tracks of the exits -/

theorem quad_ends (hop : ∀ s : Sd Q, tr (op s) = tr s) {t : Sd Q} {L1 L2 L3 : LSide V (Sd Q)}
    (h1 : ∀ e ∈ L1.ends (tr t.nx), e.2 = tr e.1) (h2 : ∀ e ∈ L2.ends (tr t.nx.nx), e.2 = tr e.1)
    (h3 : ∀ e ∈ L3.ends (tr t.nx.nx.nx), e.2 = tr e.1) :
    ∀ e ∈ (LSide.quad (tr t.nx) L1 L2 L3).ends (tr t), e.2 = tr e.1 := by
  rw [tr_nx2 hop] at h2
  rw [tr_nx3 hop] at h3
  intro e he
  simp only [LSide.ends, List.mem_append] at he
  rcases he with he | he | he
  · exact h1 e he
  · exact h2 e he
  · exact h3 e he

theorem Lab.ends {c : ℕ} {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} {L : LSide V (Sd Q)}
    (h : Lab S tr c K s A L) (hop : ∀ s : Sd Q, tr (op s) = tr s) :
    ∀ e ∈ L.ends (tr s), e.2 = tr e.1 := by
  induction h with
  | stay s h => simp [LSide.ends]
  | wall c s h => simp [LSide.ends]
  | exit c s h => simp [LSide.ends]
  | quad c s t _ hst _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 => rw [hst]; exact quad_ends hop ih1 ih2 ih3

/-! ### The crossings -/

/-- The junctions `l` are the crossings in the quads `K`. -/
structure Crosses (tr : Sd Q → V) (K : Finset Q) (l : List (V × V × Option Bool)) : Prop where
  sub : ∀ j ∈ l, ∃ x : Sd Q, x.1 ∈ K ∧ tr x = j.1 ∧ tr x.nx = j.2.1
  mem : ∀ x : Sd Q, x.1 ∈ K → ∃ st, (tr x, tr x.nx, st) ∈ l ∨ (tr x.nx, tr x, st) ∈ l

theorem quad_crosses (hop : ∀ s : Sd Q, tr (op s) = tr s) {t : Sd Q} {K1 K2 K3 : Finset Q}
    {L1 L2 L3 : LSide V (Sd Q)} (h1 : Crosses tr K1 (L1.juncs 0 (tr t.nx)))
    (h2 : Crosses tr K2 (L2.juncs 0 (tr t.nx.nx))) (h3 : Crosses tr K3 (L3.juncs 0 (tr t.nx.nx.nx)))
    (d : ℕ) : Crosses tr (insert t.1 (K1 ∪ (K2 ∪ K3)))
      ((LSide.quad (tr t.nx) L1 L2 L3).juncs d (tr t)) := by
  have e2 := tr_nx2 hop t
  have e3 := tr_nx3 hop t
  rw [e2] at h2
  rw [e3] at h3
  constructor
  · intro j hj
    simp only [LSide.juncs, List.mem_cons, List.mem_append] at hj
    simp only [mem_insert, mem_union]
    rcases hj with rfl | hj | hj | hj
    · exact ⟨t, Or.inl rfl, rfl, rfl⟩
    · obtain ⟨x, hx, h⟩ := h1.sub j hj; exact ⟨x, by tauto, h⟩
    · obtain ⟨x, hx, h⟩ := h2.sub j hj; exact ⟨x, by tauto, h⟩
    · obtain ⟨x, hx, h⟩ := h3.sub j hj; exact ⟨x, by tauto, h⟩
  · intro x hx
    simp only [LSide.juncs, List.mem_cons, List.mem_append]
    simp only [mem_insert, mem_union] at hx
    rcases hx with hx | hx | hx | hx
    · rcases side_cases t x hx with rfl | rfl | rfl | rfl
      · exact ⟨_, Or.inl (Or.inl rfl)⟩
      · rw [e2]; exact ⟨_, Or.inr (Or.inl rfl)⟩
      · rw [e2, e3]; exact ⟨_, Or.inl (Or.inl rfl)⟩
      · rw [nx4, e3]; exact ⟨_, Or.inr (Or.inl rfl)⟩
    · obtain ⟨st, h⟩ := h1.mem x hx; exact ⟨st, by tauto⟩
    · obtain ⟨st, h⟩ := h2.mem x hx; exact ⟨st, by tauto⟩
    · obtain ⟨st, h⟩ := h3.mem x hx; exact ⟨st, by tauto⟩

theorem Lab.crosses {c : ℕ} {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} {L : LSide V (Sd Q)}
    (h : Lab S tr c K s A L) (hop : ∀ s : Sd Q, tr (op s) = tr s) :
    ∀ d, Crosses tr K (L.juncs d (tr s)) := by
  induction h with
  | stay s h => intro d; exact ⟨by simp [LSide.juncs], by simp⟩
  | wall c s h => intro d; exact ⟨by simp [LSide.juncs], by simp⟩
  | exit c s h => intro d; exact ⟨by simp [LSide.juncs], by simp⟩
  | quad c s t _ hst _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 =>
    rw [hst]; exact quad_crosses hop (ih1 0) (ih2 0) (ih3 0)

/-! ### The exits -/

theorem Lab.exit_mem {c : ℕ} {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} {L : LSide V (Sd Q)}
    (h : Lab S tr c K s A L) : ∀ e ∈ L.forget.exits, e = s ∧ K = ∅ ∨ e.1 ∈ K := by
  induction h with
  | stay s h => simp [LSide.forget, Side.exits]
  | wall c s h => simp [LSide.forget, Side.exits]
  | exit c s h => simp [LSide.forget, Side.exits]
  | quad c s t _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 =>
    intro e he
    simp only [LSide.forget, Side.exits, List.mem_append] at he
    simp only [mem_insert, mem_union]
    right
    rcases he with he | he | he
    · rcases ih1 e he with h | h
      · exact Or.inl (by rw [h.1]; rfl)
      · tauto
    · rcases ih2 e he with h | h
      · exact Or.inl (by rw [h.1]; rfl)
      · tauto
    · rcases ih3 e he with h | h
      · exact Or.inl (by rw [h.1]; rfl)
      · tauto

/-- Exits seen from different sides of a quad are different. -/
theorem lab_disj {c c' : ℕ} {q : Q} {K K' : Finset Q} {s s' : Sd Q} {A A' : Side (Sd Q)}
    {L L' : LSide V (Sd Q)} (h : Lab S tr c K s A L) (h' : Lab S tr c' K' s' A' L') (hs : s.1 = q)
    (hs' : s'.1 = q) (hss : s ≠ s') (hq : q ∉ K) (hq' : q ∉ K') (hd : Disjoint K K') :
    ∀ e ∈ L.forget.exits, ∀ e' ∈ L'.forget.exits, e ≠ e' := by
  rintro e he _ he' rfl
  rcases h.exit_mem e he with ⟨h1, _⟩ | h1 <;> rcases h'.exit_mem e he' with ⟨h2, _⟩ | h2
  · exact hss (h1.symm.trans h2)
  · rw [h1, hs] at h2; exact hq' h2
  · rw [h2, hs'] at h1; exact hq h1
  · exact Finset.disjoint_left.1 hd h1 h2

theorem nx_ne (t : Sd Q) : t.nx ≠ t.nx.nx ∧ t.nx ≠ t.nx.nx.nx ∧ t.nx.nx ≠ t.nx.nx.nx := by
  obtain ⟨h1, h2, h3⟩ := fin4_ne t.2
  exact ⟨fun h => h1 (congrArg Prod.snd h), fun h => h2 (congrArg Prod.snd h),
    fun h => h3 (congrArg Prod.snd h)⟩

theorem quad_nodup {c1 c2 c3 : ℕ} {t : Sd Q} {K1 K2 K3 : Finset Q} {A1 A2 A3 : Side (Sd Q)}
    {L1 L2 L3 : LSide V (Sd Q)} (l1 : Lab S tr c1 K1 t.nx A1 L1) (l2 : Lab S tr c2 K2 t.nx.nx A2 L2)
    (l3 : Lab S tr c3 K3 t.nx.nx.nx A3 L3) (n1 : t.1 ∉ K1) (n2 : t.1 ∉ K2) (n3 : t.1 ∉ K3)
    (d1 : Disjoint K1 K2) (d2 : Disjoint K1 K3) (d3 : Disjoint K2 K3) (h1 : L1.forget.exits.Nodup)
    (h2 : L2.forget.exits.Nodup) (h3 : L3.forget.exits.Nodup) (y : V) :
    (LSide.quad y L1 L2 L3).forget.exits.Nodup := by
  obtain ⟨e1, e2, e3⟩ := nx_ne t
  simp only [LSide.forget, Side.exits, List.nodup_append, List.mem_append]
  refine ⟨h1, ⟨h2, h3, lab_disj l2 l3 rfl rfl e3 n2 n3 d3⟩, ?_⟩
  rintro a ha b (hb | hb)
  · exact lab_disj l1 l2 rfl rfl e1 n1 n2 d1 a ha b hb
  · exact lab_disj l1 l3 rfl rfl e2 n1 n3 d2 a ha b hb

theorem Lab.nodup {c : ℕ} {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} {L : LSide V (Sd Q)}
    (h : Lab S tr c K s A L) : L.forget.exits.Nodup := by
  induction h with
  | stay s h => simp [LSide.forget, Side.exits]
  | wall c s h => simp [LSide.forget, Side.exits]
  | exit c s h => simp [LSide.forget, Side.exits]
  | quad c s t _ _ l1 l2 l3 n1 n2 n3 d1 d2 d3 ih1 ih2 ih3 =>
    exact quad_nodup l1 l2 l3 n1 n2 n3 d1 d2 d3 ih1 ih2 ih3 _

/-- Without the walls these are the exits of the piece, in the same order. -/
theorem Lab.soft {c : ℕ} {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} {L : LSide V (Sd Q)}
    (h : Lab S tr c K s A L) : L.forget.exits.filter (fun e => S.lk e ≠ e) = A.exits := by
  induction h with
  | stay s h => rfl
  | wall c s h => simp [LSide.forget, Side.exits, lk_none h]
  | exit c s h => simp [LSide.forget, Side.exits, h]
  | quad c s t _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 =>
    simp only [LSide.forget, Side.exits, List.filter_append, ih1, ih2, ih3]

/-! ### The painting -/

/-- What the painting of a quad has to fulfil. -/
def QuadFit (tr : Sd Q → V) (phi : V → Col) (w : Sd Q → Col) (q : Q) : Prop :=
  ∀ x : Sd Q, x.1 = q → phi (tr x) ≠ 0 ∧ phi (tr x.nx) ≠ phi (tr x) ∧ w x.nx = w x + phi (tr x)

/-- The pair of colors at a side. -/
def pr (w : Sd Q → Col) (e : Sd Q) : Finset Col := {w e, w e.nx}

theorem quad_rain (hop : ∀ s : Sd Q, tr (op s) = tr s) {t : Sd Q} {L1 L2 L3 : LSide V (Sd Q)}
    {phi : V → Col} {w : Sd Q → Col} (hq : QuadFit tr phi w t.1)
    (h1 : L1.Rain phi (pr w) (tr t.nx) (w t.nx.nx) (w t.nx))
    (h2 : L2.Rain phi (pr w) (tr t.nx.nx) (w t.nx.nx.nx) (w t.nx.nx))
    (h3 : L3.Rain phi (pr w) (tr t.nx.nx.nx) (w t.nx.nx.nx.nx) (w t.nx.nx.nx)) :
    (LSide.quad (tr t.nx) L1 L2 L3).Rain phi (pr w) (tr t) (w t) (w t.nx) := by
  have e2 := tr_nx2 hop t
  have e3 := tr_nx3 hop t
  obtain ⟨a1, a2, a3⟩ := hq t rfl
  obtain ⟨b1, _, b3⟩ := hq t.nx rfl
  obtain ⟨_, _, c3⟩ := hq t.nx.nx rfl
  rw [e2] at h2 c3
  rw [e3, nx4] at h3
  obtain ⟨k1, k2⟩ := col_quad _ _ (w t) a1 b1 a2
  rw [← a3, ← b3, ← c3] at k1
  rw [← a3, ← b3] at k2
  exact ⟨w t.nx.nx, w t.nx.nx.nx, k1, k2, h1, h2, h3⟩

theorem Lab.rain {c : ℕ} {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} {L : LSide V (Sd Q)}
    (h : Lab S tr c K s A L) (hop : ∀ s : Sd Q, tr (op s) = tr s) {phi : V → Col} {w : Sd Q → Col} :
    (∀ q ∈ K, QuadFit tr phi w q) → (∀ x y, S.HL x y → x.1 ∈ K → w y = w x + phi (tr x)) →
      w s.nx = w s + phi (tr s) → L.Rain phi (pr w) (tr s) (w s.nx) (w s) := by
  induction h with
  | stay s h => intro _ _ _; trivial
  | wall c s h => intro _ _ _; exact Finset.pair_comm _ _
  | exit c s h => intro _ _ _; exact Finset.pair_comm _ _
  | quad c s t hst htr _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 =>
    intro hf hl hs
    have hq := hf t.1 (by simp)
    have k1 := hl t s hst.symm (by simp)
    have e1 : w t.nx = w s := by rw [(hq t rfl).2.2, k1]
    have e2 : w s.nx = w t := by rw [hs, k1, htr, col_add2]
    rw [e2, ← e1, htr]
    exact quad_rain hop hq
      (ih1 (fun q h => hf q (by simp [h])) (fun x y h hx => hl x y h (by simp [hx]))
        (hq t.nx rfl).2.2)
      (ih2 (fun q h => hf q (by simp [h])) (fun x y h hx => hl x y h (by simp [hx]))
        (hq t.nx.nx rfl).2.2)
      (ih3 (fun q h => hf q (by simp [h])) (fun x y h hx => hl x y h (by simp [hx]))
        (hq t.nx.nx.nx rfl).2.2)

/-! ### Even and odd sides -/

/-- The parity of an exit counts the quads passed straight on the way from `s`. -/
def WayPar (z : ZMod 2) (A : Side (Sd Q)) : Prop := ∀ p n, A.Way p n → par p = z + n

theorem quad_wayPar {t : Sd Q} {A1 A2 A3 : Side (Sd Q)} (l1 : WayPar (par t.nx) A1)
    (l2 : WayPar (par t.nx.nx) A2) (l3 : WayPar (par t.nx.nx.nx) A3) :
    WayPar (par t + 1) (Side.quad A1 A2 A3) := by
  intro p n h
  cases h with
  | turn_a h => rw [l1 _ _ h]; simp only [par_nx]
  | @straight _ _ _ _ m h =>
    rw [l2 _ _ h]; simp only [par_nx, Nat.cast_add, Nat.cast_one]
    have : ∀ a b : ZMod 2, a + 1 + 1 + b = a + 1 + (b + 1) := by decide
    exact this _ _
  | turn_c h =>
    rw [l3 _ _ h]; simp only [par_nx]
    have : ∀ a b : ZMod 2, a + 1 + 1 + 1 + b = a + 1 + b := by decide
    exact this _ _

theorem Lab.way {c : ℕ} {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} {L : LSide V (Sd Q)}
    (h : Lab S tr c K s A L) : WayPar (par s) L.forget := by
  induction h with
  | stay s h => intro p n h; cases h
  | wall c s h => intro p n h; cases h; simp
  | exit c s h => intro p n h; cases h; simp
  | quad c s t hst _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 =>
    have e : par s = par t + 1 := par_glue hst.symm.1
    rw [e]
    exact quad_wayPar ih1 ih2 ih3

/-- The parities of two exits. -/
def BetPar (A : Side (Sd Q)) : Prop := ∀ p q n, A.Between p q n → par p + par q = n + 1

theorem quad_betPar {t : Sd Q} {A1 A2 A3 : Side (Sd Q)} (l1 : WayPar (par t.nx) A1)
    (l2 : WayPar (par t.nx.nx) A2) (l3 : WayPar (par t.nx.nx.nx) A3) (i1 : BetPar A1)
    (i2 : BetPar A2) (i3 : BetPar A3) : BetPar (Side.quad A1 A2 A3) := by
  intro p q n h
  cases h with
  | in_a h => exact i1 _ _ _ h
  | in_b h => exact i2 _ _ _ h
  | in_c h => exact i3 _ _ _ h
  | ab h h' =>
    rw [l1 _ _ h, l2 _ _ h']; simp only [par_nx, Nat.cast_add]
    have : ∀ a b c : ZMod 2, a + 1 + b + (a + 1 + 1 + c) = b + c + 1 := by decide
    exact this _ _ _
  | ba h h' =>
    rw [l2 _ _ h, l1 _ _ h']; simp only [par_nx, Nat.cast_add]
    have : ∀ a b c : ZMod 2, a + 1 + 1 + b + (a + 1 + c) = b + c + 1 := by decide
    exact this _ _ _
  | bc h h' =>
    rw [l2 _ _ h, l3 _ _ h']; simp only [par_nx, Nat.cast_add]
    have : ∀ a b c : ZMod 2, a + 1 + 1 + b + (a + 1 + 1 + 1 + c) = b + c + 1 := by decide
    exact this _ _ _
  | cb h h' =>
    rw [l3 _ _ h, l2 _ _ h']; simp only [par_nx, Nat.cast_add]
    have : ∀ a b c : ZMod 2, a + 1 + 1 + 1 + b + (a + 1 + 1 + c) = b + c + 1 := by decide
    exact this _ _ _
  | ac h h' =>
    rw [l1 _ _ h, l3 _ _ h']; simp only [par_nx, Nat.cast_add, Nat.cast_one]
    have : ∀ a b c : ZMod 2, a + 1 + b + (a + 1 + 1 + 1 + c) = b + c + 1 + 1 := by decide
    exact this _ _ _
  | ca h h' =>
    rw [l3 _ _ h, l1 _ _ h']; simp only [par_nx, Nat.cast_add, Nat.cast_one]
    have : ∀ a b c : ZMod 2, a + 1 + 1 + 1 + b + (a + 1 + c) = b + c + 1 + 1 := by decide
    exact this _ _ _

theorem Lab.between {c : ℕ} {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} {L : LSide V (Sd Q)}
    (h : Lab S tr c K s A L) : BetPar L.forget := by
  induction h with
  | stay s h => intro p q n h; cases h
  | wall c s h => intro p q n h; cases h
  | exit c s h => intro p q n h; cases h
  | quad c s t _ _ l1 l2 l3 _ _ _ _ _ _ ih1 ih2 ih3 =>
    exact quad_betPar l1.way l2.way l3.way ih1 ih2 ih3

end Bridge

/-! ## The whole region -/

open Bridge

variable {Q V : Type*} [Fintype Q] {S : QuadComplex Q} {tr : Sd Q → V}

variable (S) in
/-- The tree `L` shows the piece `K` with its links `B`, and the names in `L` are the tracks of `B`. -/
structure TreeRep (K : Finset Q) (B : Body Q) (L : LTree (Body.Trk Q) (Sd Q)) : Prop where
  bk : B.K = K
  ok : L.Ok
  four : L.forget.fourWays ≤ 1
  tracks : ∀ t, t ∈ L.tracks ↔ ∃ s : Sd Q, s.1 ∈ K ∧ B.tr s = t
  adj : ∀ t u, (∃ st, L.Jx t u st) ↔ B.Adj t u
  exits_mem : ∀ e : Sd Q, e.1 ∈ K → S.lk e ≠ e → e ∈ L.forget.exits
  trk : ∀ e ∈ L.forget.exits, L.trk e = B.tr e
  ord : L.forget.exits.filter (fun e => S.lk e ≠ e) = S.ords K
  rain : ∀ (phi : Body.Trk Q → Col) (w : Sd Q → Col), (∀ q ∈ K, QuadFit B.tr phi w q) →
    (∀ x, B.lk x ≠ x → w (B.lk x) = w x + phi (B.tr x)) → L.Rain phi (pr w)
  sign : ∀ p q n, L.forget.Between p q n → par p + par q = n + 1

namespace Bridge

theorem hs_tree {K : Finset Q} (h : S.Tr K) : S.hs K + 2 ≤ 2 * K.card := by
  obtain ⟨q', rfl, h⟩ := h
  rcases h with h | ⟨h, h5, _⟩
  · rw [hs_straight h, region_straight h, card_singleton]
  · rw [hs_region h]; omega

/-- A region without cycle has more tracks than quads. -/
theorem card_tracks {q : Q} (h : S.Tr (S.region q)) : (S.region q).card + 1 ≤
    ((S.rb q).tks (univ.filter fun s : Sd Q => s.1 ∈ S.region q)).card := by
  set K := S.region q with hK
  set X : Finset (Sd Q) := univ.filter fun s : Sd Q => s.1 ∈ K with hX
  have h1 := (S.rb q).ends_le X
  have h2 : X.card = K.card * 4 := by
    have : X = K ×ˢ (univ : Finset (Fin 4)) := by ext s; simp [hX]
    rw [this, card_product, card_univ, Fintype.card_fin]
  have h3 : (X.filter fun s => ¬ (S.rb q).lk s = s).card ≤ S.hs K := by
    rw [← card_LL (q := q) K subset_rfl]
    refine card_le_card fun s hs => ?_
    obtain ⟨h4, h5⟩ := mem_filter.1 hs
    have h6 : s.1 ∈ S.region q := (mem_filter.1 h4).2
    exact mem_LL.2 ⟨h5, h6, (S.rb q).lk_K h6⟩
  have h4 : S.hs K + 2 ≤ 2 * K.card := hs_tree h
  have h5 := card_filter_add_card_filter_not (s := X) (fun s => (S.rb q).lk s = s)
  unfold Body.en at h1
  omega

theorem names_tree {r : V} {K K0 : Finset Q} {l l0 : List V} (h : Names tr K r l) (h0 : Names tr K0 r l0)
    (hd : Disjoint K K0) {s0 : Sd Q} (hs : s0.1 ∈ K) (hr : tr s0 = r) :
    (r :: (l ++ l0)).length = (K ∪ K0).card + 1 ∧
      ∀ t, t ∈ r :: (l ++ l0) ↔ ∃ s : Sd Q, s.1 ∈ K ∪ K0 ∧ tr s = t := by
  constructor
  · rw [List.length_cons, List.length_append, h.len, h0.len, card_union_of_disjoint hd]
  · intro t
    simp only [List.mem_cons, List.mem_append, mem_union]
    constructor
    · rintro (rfl | ht | ht)
      · exact ⟨s0, Or.inl hs, hr⟩
      · obtain ⟨x, hx, h⟩ := h.sub t ht; exact ⟨x, Or.inl hx, h⟩
      · obtain ⟨x, hx, h⟩ := h0.sub t ht; exact ⟨x, Or.inr hx, h⟩
    · rintro ⟨x, hx | hx, rfl⟩
      · rcases h.mem x hx with h | h <;> tauto
      · rcases h0.mem x hx with h | h <;> tauto

theorem Crosses.append {K K0 : Finset Q} {l l0 : List (V × V × Option Bool)} (h : Crosses tr K l)
    (h0 : Crosses tr K0 l0) : Crosses tr (K ∪ K0) (l ++ l0) := by
  constructor
  · intro j hj
    rw [List.mem_append] at hj
    simp only [mem_union]
    rcases hj with hj | hj
    · obtain ⟨x, hx, h⟩ := h.sub j hj; exact ⟨x, Or.inl hx, h⟩
    · obtain ⟨x, hx, h⟩ := h0.sub j hj; exact ⟨x, Or.inr hx, h⟩
  · intro x hx
    simp only [List.mem_append]
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨st, h⟩ := h.mem x hx; exact ⟨st, by tauto⟩
    · obtain ⟨st, h⟩ := h0.mem x hx; exact ⟨st, by tauto⟩

theorem jx_iff {L : LTree (Body.Trk Q) (Sd Q)} {B : Body Q} (h : Crosses B.tr B.K L.juncs)
    (t u : Body.Trk Q) : (∃ st, L.Jx t u st) ↔ B.Adj t u := by
  constructor
  · rintro ⟨st, h1 | h1⟩
    · obtain ⟨x, hx, h2, h3⟩ := h.sub _ h1
      exact ⟨x, hx, h2, h3⟩
    · obtain ⟨x, hx, h2, h3⟩ := h.sub _ h1
      exact Body.Adj.symm ⟨x, hx, h2, h3⟩
  · rintro ⟨x, hx, rfl, rfl⟩
    obtain ⟨st, h1 | h1⟩ := h.mem x hx
    · exact ⟨st, Or.inl h1⟩
    · refine ⟨st.map not, Or.inr ?_⟩
      have : (st.map not).map not = st := by cases st <;> simp
      rw [this]; exact h1

theorem mem_sysT {ι : Type*} {L : LTree V ι} (h : L.Ok) (h1 : L.forget.fourWays ≤ 1) {t : V} :
    t ∈ (L.sys h h1).T ↔ t ∈ L.tracks := List.mem_toFinset

theorem mem_sysE {ι : Type*} {L : LTree V ι} (h : L.Ok) (h1 : L.forget.fourWays ≤ 1) {e : ι} :
    e ∈ (L.sys h h1).E ↔ e ∈ L.forget.exits := List.mem_toFinset

end Bridge

/-- A region without cycle is a tree in the sense of `Body`. -/
theorem rb_tree {q : Q} (h : S.Tr (S.region q)) : (S.rb q).Tree := by
  intro Y hY hne
  rw [card_LL Y hY]
  exact (region_cc q).sparse (hs_tree h) Y hY hne

/-- **A region without cycle is a tree with the tracks of the region as names.** -/
theorem exists_tree {q : Q} (h : S.Tr (S.region q)) :
    ∃ L : LTree (Body.Trk Q) (Sd Q), TreeRep S (S.region q) (S.rb q) L := by
  obtain ⟨T, hT, hord⟩ := S.ords_eq h
  have hcard := card_tracks h
  have hop : ∀ s : Sd Q, (S.rb q).tr (op s) = (S.rb q).tr s := fun s => Body.tr_op s
  have hl : ∀ x y, S.HL x y → x.1 ∈ S.region q → (S.rb q).tr y = (S.rb q).tr x := fun x y h hx => by
    rw [← rb_lk hx h]; exact Body.tr_lk x
  have h4 : T.fourWays ≤ 1 := by
    rw [hT.four]
    obtain ⟨q', hq', h⟩ := h
    rw [hq']
    rcases h with h | h
    · rw [region_straight h]
      exact (card_filter_le _ _).trans (by simp)
    · exact h.2.2
  have hmem := hT.mem
  obtain ⟨q0, K0, K1, K2, K3, A0, A1, A2, A3, l0, l1, l2, l3, n0, n1, n2, n3, d12, d13, d23, d01,
    d02, d03, hK, rfl⟩ := hT
  have hK' : S.region q = insert q0 (K1 ∪ (K2 ∪ K3)) ∪ K0 := by
    rw [hK]; ext x; simp only [mem_insert, mem_union]; tauto
  have hd : Disjoint (insert q0 (K1 ∪ (K2 ∪ K3))) K0 := by
    rw [disjoint_insert_left, disjoint_union_left, disjoint_union_left]
    exact ⟨n0, d01.symm, d02.symm, d03.symm⟩
  have s0 : ∀ x ∈ K0, x ∈ S.region q := fun x hx => by rw [hK]; simp [hx]
  have s1 : ∀ x ∈ K1, x ∈ S.region q := fun x hx => by rw [hK]; simp [hx]
  have s2 : ∀ x ∈ K2, x ∈ S.region q := fun x hx => by rw [hK]; simp [hx]
  have s3 : ∀ x ∈ K3, x ∈ S.region q := fun x hx => by rw [hK]; simp [hx]
  have sq : q0 ∈ S.region q := by rw [hK]; simp
  obtain ⟨t, ht⟩ : ∃ t : Sd Q, t = (q0, 0) := ⟨_, rfl⟩
  have t0 : t.1 = q0 := by rw [ht]
  have t1 : t.nx = (q0, 1) := by rw [ht]; rfl
  have t2 : t.nx.nx = (q0, 2) := by rw [ht]; rfl
  have t3 : t.nx.nx.nx = (q0, 3) := by rw [ht]; rfl
  obtain ⟨L0, m0⟩ := exists_lab (tr := (S.rb q).tr) l0 (fun x y h hx => hl x y h (s0 _ hx)) 0
  obtain ⟨L1, m1⟩ := exists_lab (tr := (S.rb q).tr) l1 (fun x y h hx => hl x y h (s1 _ hx)) A0.isClosed
  obtain ⟨L2, m2⟩ := exists_lab (tr := (S.rb q).tr) l2 (fun x y h hx => hl x y h (s2 _ hx))
    (A0.isClosed + A1.isClosed)
  obtain ⟨L3, m3⟩ := exists_lab (tr := (S.rb q).tr) l3 (fun x y h hx => hl x y h (s3 _ hx))
    (A0.isClosed + A1.isClosed + A2.isClosed)
  rw [← ht] at m0
  rw [← t1] at m1
  rw [← t2] at m2
  rw [← t3] at m3
  rw [← t0] at n0 n1 n2 n3 hK' hd sq
  have c0 : L0.forget.isClosed = A0.isClosed := by rw [m0.isClosed]; simp
  -- the names
  obtain ⟨len, htr⟩ := names_tree
    (quad_names hop n1 n2 n3 d12 d13 d23 (m1.names hop) (m2.names hop) (m3.names hop)) (m0.names hop)
    hd (mem_insert_self _ _) rfl
  rw [← hK'] at len htr
  set L : LTree (Body.Trk Q) (Sd Q) :=
    ⟨(S.rb q).tr t, .quad ((S.rb q).tr t.nx) L1 L2 L3, L0⟩ with hL
  have hnd : L.forget.exits.Nodup := by
    have e0 : ∀ i : Fin 4, i + 1 ≠ i ∧ i + 1 + 1 ≠ i ∧ i + 1 + 1 + 1 ≠ i := by decide
    obtain ⟨e1, e2, e3⟩ := e0 t.2
    have w1 := lab_disj m1 m0 rfl rfl (fun h => e1 (congrArg Prod.snd h)) n1 n0 d01.symm
    have w2 := lab_disj m2 m0 rfl rfl (fun h => e2 (congrArg Prod.snd h)) n2 n0 d02.symm
    have w3 := lab_disj m3 m0 rfl rfl (fun h => e3 (congrArg Prod.snd h)) n3 n0 d03.symm
    refine List.nodup_append.2 ⟨quad_nodup m1 m2 m3 n1 n2 n3 d12 d13 d23 m1.nodup m2.nodup m3.nodup
      ((S.rb q).tr t.nx), m0.nodup, ?_⟩
    intro a ha b hb
    have ha : a ∈ L1.forget.exits ++ (L2.forget.exits ++ L3.forget.exits) := ha
    simp only [List.mem_append] at ha
    rcases ha with ha | ha | ha
    · exact w1 a ha b hb
    · exact w2 a ha b hb
    · exact w3 a ha b hb
  have hd1 := side_le A0
  have hcl : L.forget.AtMostOneClosed := by
    refine ⟨?_, m0.closed⟩
    show (LSide.quad ((S.rb q).tr t.nx) L1 L2 L3).forget.AtMostOneClosed L0.forget.isClosed
    rw [c0]
    exact quad_closed hd1 m1 m2 m3 m1.closed m2.closed m3.closed _
  have hfour : L.forget.fourWays ≤ 1 := by
    refine le_trans (le_of_eq ?_) h4
    show (LSide.quad ((S.rb q).tr t.nx) L1 L2 L3).forget.fourWays L0.forget.isClosed +
      L0.forget.fourWays 0 = (Side.quad A1 A2 A3).fourWays A0.isClosed + A0.fourWays 0
    rw [c0, m0.fourWays, quad_fourWays hd1 m1 m2 m3 m1.fourWays m2.fourWays m3.fourWays]
  have hnt : L.tracks.Nodup := by
    rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup]
    refine le_antisymm (Multiset.toFinset_card_le _) ?_
    show L.tracks.length ≤ _
    refine (le_of_eq len).trans (hcard.trans (card_le_card ?_))
    intro u hu
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hu
    exact Multiset.mem_toFinset.2 ((htr _).2 ⟨s, (mem_filter.1 hs).2, rfl⟩)
  have ok : L.Ok := ⟨hnt, hnd, hcl⟩
  have hex : L.forget.exits.filter (fun e => S.lk e ≠ e) = S.ords (S.region q) := by
    rw [hord]
    show ((L1.forget.exits ++ (L2.forget.exits ++ L3.forget.exits)) ++ L0.forget.exits).filter
      (fun e => S.lk e ≠ e) = (A1.exits ++ (A2.exits ++ A3.exits)) ++ A0.exits
    simp only [List.filter_append, m0.soft, m1.soft, m2.soft, m3.soft]
  have hC : Crosses (S.rb q).tr (S.region q) L.juncs := by
    rw [hK']
    exact (quad_crosses hop (m1.crosses hop 0) (m2.crosses hop 0) (m3.crosses hop 0) _).append
      (m0.crosses hop _)
  have hE : ∀ e ∈ L.ends, e.2 = (S.rb q).tr e.1 := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact quad_ends hop (m1.ends hop) (m2.ends hop) (m3.ends hop) e he
    · exact m0.ends hop e he
  refine ⟨L, rfl, ok, hfour, htr, jx_iff hC, ?_, ?_, hex, ?_, ?_⟩
  · intro e he hl
    have h1 := (hmem e).2 ⟨hl, he⟩
    rw [← hord, ← hex] at h1
    exact (List.mem_filter.1 h1).1
  · exact fun e he => hE _ (LTree.trk_mem ok he)
  · intro phi w hf hlk
    have hl : ∀ x y, S.HL x y → x.1 ∈ S.region q → w y = w x + phi ((S.rb q).tr x) := by
      intro x y h hx
      have h1 := hlk x (rb_lk' hx h)
      rwa [rb_lk hx h] at h1
    have hq := hf t.1 sq
    have k1 := (hq t rfl).2.2
    have k2 : ∀ a b : Col, a + (a + b) = b := by decide +kernel
    have k3 : ∀ a b : Col, b ≠ 0 → a ≠ a + b := by decide +kernel
    refine ⟨w t, w t.nx, ?_, ?_, quad_rain hop hq ?_ ?_ ?_, ?_⟩
    · rw [k1]; exact k3 _ _ (hq t rfl).1
    · rw [k1]; exact k2 _ _
    · exact m1.rain hop (fun q h => hf q (s1 q h)) (fun x y h hx => hl x y h (s1 _ hx)) (hq t.nx rfl).2.2
    · exact m2.rain hop (fun q h => hf q (s2 q h)) (fun x y h hx => hl x y h (s2 _ hx))
        (hq t.nx.nx rfl).2.2
    · exact m3.rain hop (fun q h => hf q (s3 q h)) (fun x y h hx => hl x y h (s3 _ hx))
        (hq t.nx.nx.nx rfl).2.2
    · exact m0.rain hop (fun q h => hf q (s0 q h)) (fun x y h hx => hl x y h (s0 _ hx)) k1
  · have w1 := quad_wayPar m1.way m2.way m3.way
    have w0 := m0.way
    intro p p' n hb
    have k : ∀ z a b : ZMod 2, z + 1 + a + (z + b) = a + b + 1 := by decide
    cases hb with
    | in_one h =>
      exact quad_betPar m1.way m2.way m3.way m1.between m2.between m3.between _ _ _ h
    | in_two h => exact m0.between _ _ _ h
    | across h h' => rw [w1 _ _ h, w0 _ _ h', Nat.cast_add]; exact k _ _ _
    | back h h' =>
      rw [w0 _ _ h, w1 _ _ h', Nat.cast_add, add_comm, add_comm ((_ : ℕ) : ZMod 2)]; exact k _ _ _

/-! ## Fewer exits -/

section Restrict
variable {V ι β β' : Type*} {T : Sys V ι}

/-- The same system of tracks with the exits `E0`. -/
def _root_.RightAngle.Sys.restrict (T : Sys V ι) (E0 : Finset ι) (h : E0 ⊆ T.E) : Sys V ι :=
  { T with
    E := E0
    tr_mem := fun e he => T.tr_mem e (h he)
    ends := fun t ht =>
      (Nat.add_le_add_right (card_le_card (filter_subset_filter _ h)) _).trans (T.ends t ht) }

/-- The spine for the exits `E0`; the blocks may get other names. -/
def _root_.RightAngle.Spine.restrict {blk : ι → β} {s : V} (sp : Spine T blk s) (E0 : Finset ι)
    (h : E0 ⊆ T.E) (blk' : ι → β') (hb : ∀ e ∈ E0, ∀ e' ∈ E0, blk' e = blk' e' ↔ blk e = blk e') :
    Spine (T.restrict E0 h) blk' s where
  pos := sp.pos
  dep := sp.dep
  side := sp.side
  top := sp.top
  dep_lt e he := sp.dep_lt e (h he)
  pos_inj := sp.pos_inj
  dep_eq e he := sp.dep_eq e (h he)
  side_ne e he e' he' := sp.side_ne e (h he) e' (h he')
  dep_far y e he := sp.dep_far y e (h he)
  side_far y t h1 h2 h3 e he e' he' := sp.side_far y t h1 h2 h3 e (h he) e' (h he')
  extreme := sp.extreme
  nc p hp q hq r hr w hw h1 h2 h3 h4 k1 k2 k3 b1 b2 :=
    (hb p hp q hq).2 (sp.nc p (h hp) q (h hq) r (h hr) w (h hw) h1 h2 h3 h4 k1 k2 k3
      ((hb p hp r hr).1 b1) ((hb q hq w hw).1 b2))

theorem _root_.RightAngle.Spine.SignRule.restrict {blk : ι → β} {s : V} {sp : Spine T blk s}
    {phi : V → Col} {Rt : ι → ι → Prop} (hR : sp.SignRule phi Rt) {E0 : Finset ι} (h : E0 ⊆ T.E)
    {blk' : ι → β'} (hb : ∀ e ∈ E0, ∀ e' ∈ E0, blk' e = blk' e' ↔ blk e = blk e') :
    (sp.restrict E0 h blk' hb).SignRule phi Rt :=
  fun e he e' he' => hR e (h he) e' (h he')

theorem _root_.RightAngle.Spine.SignRule.mono {blk : ι → β} {s : V} {sp : Spine T blk s}
    {phi : V → Col} {Rt Rt' : ι → ι → Prop} (hR : sp.SignRule phi Rt)
    (h : ∀ e ∈ T.E, ∀ e' ∈ T.E, Rt e e' → Rt' e e') : sp.SignRule phi Rt' :=
  fun e he e' he' h1 h2 h3 h4 h5 h6 => h e he e' he' (hR e he e' he' h1 h2 h3 h4 h5 h6)

end Restrict

/-! ## Spines and signs -/

namespace TreeRep
variable {β : Type*} {K : Finset Q} {B : Body Q} {L : LTree (Body.Trk Q) (Sd Q)} (R : TreeRep S K B L)
include R

/-- The system of tracks of the piece with the exits `E0`. -/
def sys (E0 : Finset (Sd Q)) (h0 : ∀ e ∈ E0, e.1 ∈ K ∧ S.lk e ≠ e) : Sys (Body.Trk Q) (Sd Q) :=
  (L.sys R.ok R.four).restrict E0 fun e he =>
    (mem_sysE R.ok R.four).2 (R.exits_mem e (h0 e he).1 (h0 e he).2)

variable {E0 : Finset (Sd Q)} {h0 : ∀ e ∈ E0, e.1 ∈ K ∧ S.lk e ≠ e}

theorem sys_T {t : Body.Trk Q} : t ∈ (R.sys E0 h0).T ↔ ∃ s : Sd Q, s.1 ∈ K ∧ B.tr s = t := by
  rw [← R.tracks t]; exact mem_sysT R.ok R.four

theorem sys_mem {s : Sd Q} (hs : s.1 ∈ K) : B.tr s ∈ (R.sys E0 h0).T := R.sys_T.2 ⟨s, hs, rfl⟩

theorem sys_adj {t u : Body.Trk Q} : (R.sys E0 h0).Adj t u ↔ B.Adj t u := R.adj t u

theorem sys_tr {e : Sd Q} (he : e ∈ E0) : (R.sys E0 h0).tr e = B.tr e :=
  R.trk e (R.exits_mem e (h0 e he).1 (h0 e he).2)

/-- If the blocks do not cross, there is a spine for every track, and it gives the signs of the painting. -/
theorem exists_spine (blk : Sd Q → β) (hnc : ∀ a c b d, [a, c, b, d].Sublist (S.ords K) →
      blk a = blk b → blk c = blk d → blk a = blk c)
    (E0 : Finset (Sd Q)) (h0 : ∀ e ∈ E0, e.1 ∈ K ∧ S.lk e ≠ e) (s : Body.Trk Q) :
    ∃ sp : Spine (R.sys E0 h0) blk s, ∀ (phi : Body.Trk Q → Col) (g : Sd Q → Finset Col), L.Rain phi g →
      (∀ t ∈ L.tracks, phi t ≠ 0) → sp.SignRule phi (L.forget.RtPlus g) := by
  -- the walls get blocks of their own
  let bl : Sd Q → β ⊕ Sd Q := fun e => if S.lk e = e then .inr e else .inl (blk e)
  have b1 : ∀ e, S.lk e = e → bl e = .inr e := fun e h => ite_eq_left h
  have b2 : ∀ e, S.lk e ≠ e → bl e = .inl (blk e) := fun e h => ite_eq_right h
  have b3 : ∀ e e', bl e = bl e' → e ≠ e' → S.lk e ≠ e ∧ S.lk e' ≠ e' ∧ blk e = blk e' := by
    intro e e' h hne
    by_cases h1 : S.lk e = e <;> by_cases h2 : S.lk e' = e'
    · rw [b1 e h1, b1 e' h2] at h; exact absurd (Sum.inr.inj h) hne
    · rw [b1 e h1, b2 e' h2] at h; cases h
    · rw [b2 e h1, b1 e' h2] at h; cases h
    · rw [b2 e h1, b2 e' h2] at h; exact ⟨h1, h2, Sum.inl.inj h⟩
  have hnc' : L.forget.NonCrossing bl := by
    intro p p' r r' hs h1 h2
    have hnd := hs.nodup R.ok.exits
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd
    obtain ⟨⟨_, n2, _⟩, ⟨_, n5⟩, _⟩ := hnd
    obtain ⟨k1, k2, k3⟩ := b3 _ _ h1 n2
    obtain ⟨k4, k5, k6⟩ := b3 _ _ h2 n5
    have h3 := hs.filter (fun e => decide (S.lk e ≠ e))
    rw [R.ord] at h3
    have h4 : [p, p', r, r'].filter (fun e => decide (S.lk e ≠ e)) = [p, p', r, r'] := by
      simp [k1, k2, k4, k5]
    rw [h4] at h3
    rw [b2 _ k1, b2 _ k4, hnc _ _ _ _ h3 k3 k6]
  obtain ⟨sp, hsp⟩ := LTree.exists_spine R.ok R.four bl hnc' s
  have hb : ∀ e ∈ E0, ∀ e' ∈ E0, blk e = blk e' ↔ bl e = bl e' := by
    intro e he e' he'
    rw [b2 e (h0 e he).2, b2 e' (h0 e' he').2, Sum.inl.injEq]
  exact ⟨sp.restrict E0 _ blk hb, fun phi g h1 h2 => (hsp phi g h1 h2).restrict _ hb⟩

/-- `Rt = +1` says that the signed pairs are opposite. -/
theorem opp {w : Sd Q → Col} {f : Sd Q → Col × Col} {p q : Sd Q} (hp : f p = (w p, w p.nx))
    (hq : f q = (w q, w q.nx)) (hne : w p ≠ w p.nx) (h : L.forget.RtPlus (pr w) p q) :
    spS f q = neg (spS f p) := by
  obtain ⟨n, hbet, hrt⟩ := h
  have h1 := R.sign _ _ _ hbet
  unfold spS
  rw [even_par, even_par, hp, hq]
  unfold pr at hrt
  by_cases hn : Even n
  · rw [ite_eq_left hn] at hrt
    have h2 := pair_eq_sp _ _ _ _ hrt
    have h3 : ((n : ℕ) : ZMod 2) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact even_iff_two_dvd.1 hn
    rw [h3, zero_add] at h1
    have h5 := (z2_cases _ _).1 h1
    simp only [h2]
    by_cases h6 : par p = 0
    · rw [ite_eq_left h6, ite_eq_right (h5.1 h6)]
    · have h7 : par q = 0 := by by_contra h7; exact h6 (h5.2 h7)
      rw [ite_eq_right h6, ite_eq_left h7, neg_neg']
  · rw [ite_eq_right hn] at hrt
    have h2 := pair_compl_sp _ _ _ _ hne hrt
    have h3 : ((n : ℕ) : ZMod 2) = 1 := by
      rw [ZMod.natCast_eq_one_iff_odd]; exact Nat.not_even_iff_odd.1 hn
    rw [h3, show (1 : ZMod 2) + 1 = 0 by decide] at h1
    have h5 := (z2_cases _ _).2 h1
    simp only [h2]
    by_cases h6 : par p = 0
    · rw [ite_eq_left h6, ite_eq_left (h5.1 h6)]
    · rw [ite_eq_right h6, ite_eq_right fun h7 => h6 (h5.2 h7)]

end TreeRep

/-! ## The painted region -/

/-- The coloring `f` of the sides belongs to the axes `phi` of the tracks and the colors `w` of the corners
(`w s` is the color of the first end of `s`). -/
structure Painted (K : Finset Q) (B : Body Q) (phi : Body.Trk Q → Col) (w : Sd Q → Col)
    (f : Sd Q → Col × Col) : Prop where
  ne0 : ∀ s : Sd Q, s.1 ∈ K → phi (B.tr s) ≠ 0
  prop : ∀ s : Sd Q, s.1 ∈ K → phi (B.tr s.nx) ≠ phi (B.tr s)
  turn : ∀ s : Sd Q, s.1 ∈ K → w s.nx = w s + phi (B.tr s)
  link : ∀ s, B.lk s ≠ s → w (B.lk s) = w s + phi (B.tr s)
  eq : ∀ s : Sd Q, s.1 ∈ K → f s = (w s, w s + phi (B.tr s))

/-- "The signed pairs of `p` and `q` are opposite.". -/
def Op (f : Sd Q → Col × Col) (p q : Sd Q) : Prop := spS f q = neg (spS f p)

namespace Painted
variable {K : Finset Q} {B : Body Q} {phi : Body.Trk Q → Col} {w : Sd Q → Col} {f : Sd Q → Col × Col}
  (P : Painted K B phi w f)
include P

theorem eq_nx {s : Sd Q} (hs : s.1 ∈ K) : f s = (w s, w s.nx) := by rw [P.eq s hs, P.turn s hs]

theorem axis {s : Sd Q} (hs : s.1 ∈ K) : (spS f s).1 = phi (B.tr s) := by
  have k : ∀ a b : Col, a + (a + b) = b := by decide +kernel
  rw [spS_axis, P.eq s hs]; exact k _ _

theorem ne {s : Sd Q} (hs : s.1 ∈ K) : w s ≠ w s.nx := by
  have k : ∀ a b : Col, b ≠ 0 → a ≠ a + b := by decide +kernel
  rw [P.turn s hs]; exact k _ _ (P.ne0 s hs)

theorem rain {L : LTree (Body.Trk Q) (Sd Q)} (R : TreeRep S K B L) : L.Rain phi (pr w) := by
  refine R.rain phi w (fun q hq x hx => ?_) P.link
  subst hx
  exact ⟨P.ne0 x hq, P.prop x hq, P.turn x hq⟩

end Painted

/-- The painted region has all colors at every quad, equal colors at its links, and no breaks. -/
theorem Painted.paints {q : Q} {phi : Body.Trk Q → Col} {w : Sd Q → Col} {f : Sd Q → Col × Col}
    (P : Painted (S.region q) (S.rb q) phi w f) :
    S.Paints (S.region q) f ∧ brk (S.region q) f = 0 := by
  have hnx : ∀ s : Sd Q, s.1 ∈ S.region q → (f s).2 = (f s.nx).1 := fun s hs => by
    rw [P.eq_nx hs, P.eq_nx (s := s.nx) hs]
  refine ⟨⟨fun s hs => ?_, fun s t hst hs => ?_, fun x hx c => ?_, fun x hx _ i => hnx (x, i) hx⟩, ?_⟩
  · rw [P.eq_nx hs]; exact P.ne hs
  · have ht : t.1 ∈ S.region q := region_out s t hst hs
    have h1 := P.link s (rb_lk' hs hst)
    have h2 := P.link t (rb_lk' ht hst.symm)
    rw [rb_lk hs hst] at h1
    rw [rb_lk ht hst.symm] at h2
    rw [P.eq s hs, P.eq t ht, ← h1, ← h2]
  · have e0 := P.turn (x, 0) hx
    have e1 := P.turn (x, 1) hx
    have e2 := P.turn (x, 2) hx
    have t2 : (S.rb q).tr (x, 2) = (S.rb q).tr (x, 0) := Body.tr_op (x, 0)
    rw [t2] at e2
    have hf : ∀ i, (f (x, i)).1 = w (x, i) := fun i => by rw [P.eq (x, i) hx]
    have e0 : w (x, 1) = w (x, 0) + phi ((S.rb q).tr (x, 0)) := e0
    have e1 : w (x, 2) = w (x, 1) + phi ((S.rb q).tr (x, 1)) := e1
    have e2 : w (x, 3) = w (x, 2) + phi ((S.rb q).tr (x, 0)) := e2
    have hc := col_all _ _ (w (x, 0)) c (P.ne0 (x, 0) hx) (P.ne0 (x, 1) hx) (P.prop (x, 0) hx)
    simp only [List.mem_cons, List.not_mem_nil, or_false, eq_comm (a := c)] at hc
    rcases hc with h | h | h | h
    · exact ⟨0, Or.inl ((hf 0).trans h)⟩
    · exact ⟨1, Or.inl ((hf 1).trans (e0.trans h))⟩
    · exact ⟨2, Or.inl ((hf 2).trans (by rw [e1, e0]; exact h))⟩
    · exact ⟨3, Or.inl ((hf 3).trans (by rw [e2, e1, e0]; exact h))⟩
  · unfold brk
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro s _ ⟨h1, h2⟩
    exact h2 (hnx s h1)

/-- From the colors of the entries to signed pairs. -/
theorem goodS_of_goodB {V ι β : Type*} {D : Occ V ι β} {g : ι → SP} {phi : V → Col} {b : β}
    (hax : ∀ e ∈ D.E, (g e).1 = phi (D.tr e)) (h : D.GoodB (fun p q => g q = neg (g p)) phi b) :
    GoodS g (D.E.filter fun e => D.blk e = b) := by
  rcases h with h1 | ⟨p, h1, q, h2, h3, h4, h5, h6, h7, h8⟩
  · left
    by_contra hc
    push Not at hc
    apply h1
    unfold Occ.S
    have h2 : ∑ e ∈ D.E.filter (fun e => D.blk e = b), phi (D.tr e) =
        ∑ a : Col, ((D.E.filter fun e => D.blk e = b).filter fun p => (g p).1 = a).card • a := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := univ) (g := fun e => (g e).1)
        (fun _ _ => mem_univ _)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_const]
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨h3, h4⟩ := mem_filter.1 he
      rw [← h4]; exact (hax e (mem_filter.1 h3).1).symm
    rw [h2]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [col_nsmul, ite_eq_right (Nat.not_odd_iff_even.2 (hc a))]
  · right
    refine ⟨p, mem_filter.2 ⟨h1, h4⟩, q, mem_filter.2 ⟨h2, h5⟩, h3, h8, fun r hr hr2 => ?_⟩
    obtain ⟨h9, h10⟩ := mem_filter.1 hr
    exact h7 r h9 h10 (by rw [← hax r h9, ← hax p h1]; exact hr2)

namespace TreeRep
variable {β : Type*} {K : Finset Q} {B : Body Q} {L : LTree (Body.Trk Q) (Sd Q)} (R : TreeRep S K B L)
  {E0 : Finset (Sd Q)} {h0 : ∀ e ∈ E0, e.1 ∈ K ∧ S.lk e ≠ e} {phi : Body.Trk Q → Col} {w : Sd Q → Col}
  {f : Sd Q → Col × Col}
include R

/-- Colors of the tracks (as in `GoodOn`) and colors of the corners give a painting. -/
theorem painted (h1 : ∀ t ∈ (R.sys E0 h0).T, phi t ≠ 0)
    (h2 : ∀ t ∈ (R.sys E0 h0).T, ∀ u ∈ (R.sys E0 h0).T, (R.sys E0 h0).Adj t u → phi t ≠ phi u)
    (h3 : ∀ s : Sd Q, s.1 ∈ K → w s.nx = w s + phi (B.tr s))
    (h4 : ∀ s, B.lk s ≠ s → w (B.lk s) = w s + phi (B.tr s))
    (h5 : ∀ s : Sd Q, s.1 ∈ K → f s = (w s, w s + phi (B.tr s))) : Painted K B phi w f where
  ne0 s hs := h1 _ (R.sys_mem hs)
  prop s hs := (h2 _ (R.sys_mem hs) _ (R.sys_mem (s := s.nx) hs)
    (R.sys_adj.2 ⟨s, by rw [R.bk]; exact hs, rfl, rfl⟩)).symm
  turn := h3
  link := h4
  eq := h5

/-- **The sign rule for the painted region**: if the blocks do not cross, there is for every track a spine
which gives opposite signed pairs. -/
theorem signs (blk : Sd Q → β) (hnc : ∀ a c b d, [a, c, b, d].Sublist (S.ords K) →
      blk a = blk b → blk c = blk d → blk a = blk c)
    (E0 : Finset (Sd Q)) (h0 : ∀ e ∈ E0, e.1 ∈ K ∧ S.lk e ≠ e) (s : Body.Trk Q) :
    ∃ sp : Spine (R.sys E0 h0) blk s, ∀ (phi : Body.Trk Q → Col) (w : Sd Q → Col)
      (f : Sd Q → Col × Col), Painted K B phi w f → sp.SignRule phi (Op f) := by
  obtain ⟨sp, hsp⟩ := R.exists_spine blk hnc E0 h0 s
  refine ⟨sp, fun phi w f P => (hsp phi _ (P.rain R) fun t ht => ?_).mono fun e he e' he' h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (R.tracks t).1 ht
    exact P.ne0 x hx
  · have h1 := (h0 e he).1
    exact R.opp (P.eq_nx h1) (P.eq_nx (h0 e' he').1) (P.ne h1) h

/-- **(2.1)** The two ends of one track have opposite signed pairs. -/
theorem track (P : Painted K B phi w f) : ∀ p ∈ (R.sys E0 h0).E, ∀ q ∈ (R.sys E0 h0).E, p ≠ q →
    (R.sys E0 h0).tr p = (R.sys E0 h0).tr q → Op f p q := by
  intro p hp q hq hne h
  have hp' := h0 p hp
  have hq' := h0 q hq
  have h1 := LTree.trk_mem R.ok (R.exits_mem p hp'.1 hp'.2)
  have h2 := LTree.trk_mem R.ok (R.exits_mem q hq'.1 hq'.2)
  have h3 : L.trk p = L.trk q := h
  rw [← h3] at h2
  exact R.opp (P.eq_nx hp'.1) (P.eq_nx hq'.1) (P.ne hp'.1) (LTree.rtPlus_track R.ok (P.rain R) h1 h2 hne)

/-- A block that is good for the colors of the tracks is good for the painted region. -/
theorem goodS (P : Painted K B phi w f) {blk : Sd Q → β} {b : β}
    (h : ((R.sys E0 h0).occ blk).GoodB (Op f) phi b) :
    GoodS (spS f) (E0.filter fun e => blk e = b) := by
  refine goodS_of_goodB (D := (R.sys E0 h0).occ blk) (fun e he => ?_) h
  have he : e ∈ E0 := he
  exact (P.axis (h0 e he).1).trans (congrArg phi (R.sys_tr (h0 := h0) he).symm)

end TreeRep

end Algorithm.Colr
