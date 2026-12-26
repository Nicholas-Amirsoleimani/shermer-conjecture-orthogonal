module

public import Algorithm.Colr.Names
public import RightAngle.RingPaint

/-!
# From the colors of the tracks to the colors of the corners

Not needed to read the final theorem.  `potL_ok`: on a tree of links the function `potL` finds corner
colors that belong to the axes `χ`.  It is the proof of `offset` and `pot` in `RightAngle/RingPaint.lean`,
followed on the lists: a quad with at most one link into the rest is taken away, the rest gets its offsets,
and the link gives the offset of the quad.
-/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace Algorithm.Colr
open RightAngle

namespace Pot

variable {Q : Type*} [Fintype Q] {nm : Q → ℕ}

/-! ## The colors inside one quad -/

/-- `wsN` as the function `ws` in the proof of `pot`. -/
def ws (χ : Sd Q → Col) (s : Sd Q) : Col := if s.2 = 0 then 0 else if s.2 = 1 then χ (s.1, 0) else
  if s.2 = 2 then χ (s.1, 0) + χ (s.1, 1) else χ (s.1, 1)

theorem wsN_num {χ : Sd Q → Col} {chi : List Col} (hchi : ∀ s : Sd Q, clr chi (num nm s) = χ s) (s : Sd Q) :
    wsN chi (num nm s) = ws χ s := by
  have e0 : clr chi (4 * nm s.1) = χ (s.1, 0) := hchi (s.1, 0)
  have e1 : clr chi (4 * nm s.1 + 1) = χ (s.1, 1) := hchi (s.1, 1)
  unfold wsN ws
  rw [num_div, num_mod, e0, e1]
  clear e0 e1
  obtain ⟨x, i⟩ := s
  revert i
  refine fin4_all ?_ ?_ ?_ ?_ <;> rfl

theorem ws_nx {B : Body Q} {χ : Sd Q → Col} (h1 : ∀ s, s.1 ∈ B.K → χ (op s) = χ s) :
    ∀ s : Sd Q, s.1 ∈ B.K → ws χ s.nx = ws χ s + χ s := by
  rintro ⟨q, i⟩ hq
  have e2 : χ (q, 2) = χ (q, 0) := h1 (q, 0) hq
  have e3 : χ (q, 3) = χ (q, 1) := h1 (q, 1) hq
  have c1 : ∀ x : Col, x = 0 + x := by decide
  have c2 : ∀ x y : Col, y = x + y + x := by decide
  have c3 : ∀ x : Col, 0 = x + x := by decide
  clear hq
  revert i
  refine fin4_all ?_ ?_ ?_ ?_
  · exact c1 _
  · exact rfl
  · show χ (q, 1) = χ (q, 0) + χ (q, 1) + χ (q, 2)
    rw [e2]; exact c2 _ _
  · show (0 : Col) = χ (q, 1) + χ (q, 3)
    rw [e3]; exact c3 _

/-! ## The offsets of the quads -/

/-- `L` lists the numbers of the quads in `Y`. -/
def Lst (nm : Q → ℕ) (L : List ℕ) (Y : Finset Q) : Prop := L.Nodup ∧ ∀ y, y ∈ L ↔ ∃ x ∈ Y, nm x = y

section Offset
variable {q : ℕ} {B : Body Q} {lk L : List ℕ} {Y : Finset Q}

theorem Lst.mem (h : Lst nm L Y) (hn : Function.Injective nm) {x : Q} : nm x ∈ L ↔ x ∈ Y := by
  rw [h.2]
  exact ⟨fun ⟨y, hy, e⟩ => hn e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

theorem Lst.erase (h : Lst nm L Y) (hn : Function.Injective nm) (x : Q) :
    Lst nm (L.erase (nm x)) (Y.erase x) := by
  refine ⟨h.1.erase _, fun y => ?_⟩
  rw [h.1.mem_erase_iff, h.2]
  constructor
  · rintro ⟨h1, z, hz, rfl⟩
    exact ⟨z, mem_erase.2 ⟨fun e => h1 (by rw [e]), hz⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fun e => (mem_erase.1 hz).1 (hn e), z, (mem_erase.1 hz).2, rfl⟩

/-- The list `into` holds the numbers of the links from `x` into `Y`. -/
theorem mem_into (hn : Function.Injective nm) (hq : ∀ x, nm x < q)
    (hlk : ∀ s : Sd Q, lk.getD (num nm s) (num nm s) = num nm (B.lk s)) (h : Lst nm L Y) {x : Q} (hx : x ∈ Y)
    {a : ℕ} : a ∈ into q lk L (nm x) ↔ ∃ s ∈ LL Prod.fst B.lk Y, s.1 = x ∧ num nm s = a := by
  unfold into
  rw [List.mem_filter, List.mem_range, decide_eq_true_iff]
  constructor
  · rintro ⟨_, h2, h3, h4⟩
    have e : num nm (x, (⟨a % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4)) = a := by
      show 4 * nm x + a % 4 = a
      omega
    generalize (⟨a % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = i at e
    subst e
    rw [hlk] at h3 h4
    rw [num_div, h.mem hn] at h4
    exact ⟨(x, i), mem_LL.2 ⟨fun e => h3 (by rw [e]), hx, h4⟩, rfl, rfl⟩
  · rintro ⟨s, hs, rfl, rfl⟩
    obtain ⟨h1, h2, h3⟩ := mem_LL.1 hs
    refine ⟨?_, num_div s, ?_, ?_⟩
    · have := hq s.1; have := s.2.isLt; unfold num; omega
    · rw [hlk]; exact fun e => h1 (num_inj hn e)
    · rw [hlk, num_div, h.mem hn]; exact h3

theorem nodup_into (q : ℕ) (lk L : List ℕ) (x : ℕ) : (into q lk L x).Nodup := List.nodup_range.filter _

theorem length_into (hn : Function.Injective nm) (hq : ∀ x, nm x < q)
    (hlk : ∀ s : Sd Q, lk.getD (num nm s) (num nm s) = num nm (B.lk s)) (h : Lst nm L Y) {x : Q} (hx : x ∈ Y) :
    (into q lk L (nm x)).length = ((LL Prod.fst B.lk Y).filter fun s => s.1 = x).card := by
  rw [← List.toFinset_card_of_nodup (nodup_into _ _ _ _),
    ← card_image_of_injective _ (num_inj hn)]
  congr 1
  ext a
  rw [List.mem_toFinset, mem_into hn hq hlk h hx, mem_image]
  exact ⟨fun ⟨s, h1, h2, h3⟩ => ⟨s, mem_filter.2 ⟨h1, h2⟩, h3⟩,
    fun ⟨s, h1, h3⟩ => ⟨s, (mem_filter.1 h1).1, (mem_filter.1 h1).2, h3⟩⟩

/-- In a tree every non-empty part has a quad with at most one link into the part. -/
theorem exists_leaf (hB : B.Tree) (hY : Y ⊆ B.K) (h0 : Y.Nonempty) :
    ∃ x ∈ Y, ((LL Prod.fst B.lk Y).filter fun s => s.1 = x).card ≤ 1 := by
  have h1 := hB Y hY h0
  by_contra hc
  push Not at hc
  have h3 : (LL Prod.fst B.lk Y).card =
      ∑ q ∈ Y, ((LL Prod.fst B.lk Y).filter fun s => s.1 = q).card :=
    card_eq_sum_card_fiberwise fun s hs => (mem_LL.1 hs).2.1
  have h4 := Finset.sum_le_sum fun q hq => Nat.succ_le_of_lt (hc q hq)
  rw [Finset.sum_const, smul_eq_mul] at h4
  omega

/-- **The offsets**: down and up again, `m` rounds for `m` quads. -/
theorem offset_ok (hn : Function.Injective nm) (hq : ∀ x, nm x < q) (hB : B.Tree)
    (hlk : ∀ s : Sd Q, lk.getD (num nm s) (num nm s) = num nm (B.lk s)) {chi : List Col} {δ : Sd Q → Col}
    (hδ : ∀ s, δ (B.lk s) = δ s)
    (hd : ∀ s, wsN chi (num nm s) + wsN chi (num nm (B.lk s)) + clr chi (num nm s) = δ s) :
    ∀ (m : ℕ) (Y : Finset Q) (L : List ℕ), Y ⊆ B.K → Lst nm L Y → L.length = m →
      ∀ s ∈ LL Prod.fst B.lk Y,
        clr (ud (pdn q lk) (pup q lk chi) (fun _ => List.replicate q 0) m L) (nm (B.lk s).1) =
          clr (ud (pdn q lk) (pup q lk chi) (fun _ => List.replicate q 0) m L) (nm s.1) + δ s := by
  intro m
  induction m with
  | zero =>
    intro Y L _ hL hm s hs
    rw [List.length_eq_zero_iff] at hm
    subst hm
    exact absurd ((hL.mem hn).2 (mem_LL.1 hs).2.1) List.not_mem_nil
  | succ m ih =>
    intro Y L hYK hL hm
    have hY : Y.Nonempty := by
      cases L with
      | nil => simp at hm
      | cons a L => obtain ⟨x, hx, -⟩ := (hL.2 a).1 List.mem_cons_self; exact ⟨x, hx⟩
    -- the leaf that is found
    obtain ⟨y, hy⟩ : ∃ y, pleaf q lk L = some y := by
      cases e : pleaf q lk L with
      | some y => exact ⟨y, rfl⟩
      | none =>
        obtain ⟨x, hx, h1⟩ := exists_leaf hB hYK hY
        refine absurd ?_ (List.find?_eq_none.1 e (nm x) ((hL.mem hn).2 hx))
        rw [length_into hn hq hlk hL hx]
        exact decide_eq_true h1
    obtain ⟨x, hx, rfl⟩ := (hL.2 y).1 (List.mem_of_find?_eq_some hy)
    have h2 : (into q lk L (nm x)).length ≤ 1 := by
      have := List.find?_some (p := fun x => decide ((into q lk L x).length ≤ 1)) hy
      exact of_decide_eq_true this
    have hself : ∀ s ∈ LL Prod.fst B.lk Y, s.1 = x → (B.lk s).1 ≠ x := by
      intro s hs h3 h4
      have h5 := hB {x} (singleton_subset_iff.2 (hYK hx)) (singleton_nonempty _)
      have h6 := card_pos.2 ⟨s, mem_LL.2 ⟨(mem_LL.1 hs).1, mem_singleton.2 h3, mem_singleton.2 h4⟩⟩
      rw [card_singleton] at h5
      omega
    have hback : ∀ s ∈ LL Prod.fst B.lk Y, B.lk s ∈ LL Prod.fst B.lk Y := by
      intro s hs
      obtain ⟨h3, h4, h5⟩ := mem_LL.1 hs
      exact mem_LL.2 ⟨by rw [B.inv]; exact h3.symm, h5, by rw [B.inv]; exact h4⟩
    have ho := ih (Y.erase x) (L.erase (nm x)) ((erase_subset _ _).trans hYK) (hL.erase hn x) (by
      rw [List.length_erase_of_mem ((hL.mem hn).2 hx), hm]; rfl)
    have hlen : (ud (pdn q lk) (pup q lk chi) (fun _ => List.replicate q 0) m (L.erase (nm x))).length = q :=
      ud_ind (J := fun r : List Col => r.length = q) (fun _ => List.length_replicate)
        (fun a r h => (length_pup _ _ _ _ _).trans h) _ _
    have e1 : pdn q lk L = L.erase (nm x) := by simp only [pdn, hy]
    rw [ud_succ, e1]
    generalize ud (pdn q lk) (pup q lk chi) (fun _ => List.replicate q 0) m (L.erase (nm x)) = o at ho hlen
    have hrest : ∀ s ∈ LL Prod.fst B.lk Y, s.1 ≠ x → (B.lk s).1 ≠ x →
        clr o (nm (B.lk s).1) = clr o (nm s.1) + δ s := by
      intro s hs h3 h4
      obtain ⟨h5, h6, h7⟩ := mem_LL.1 hs
      exact ho s (mem_LL.2 ⟨h5, mem_erase.2 ⟨h3, h6⟩, mem_erase.2 ⟨h4, h7⟩⟩)
    cases e2 : (into q lk L (nm x)).head? with
    | none =>
      have e3 : pup q lk chi L o = o := by simp only [pup, hy, e2]
      rw [e3]
      have h3 : ∀ s ∈ LL Prod.fst B.lk Y, s.1 ≠ x := fun s hs h4 => by
        have := (mem_into hn hq hlk hL hx).2 ⟨s, hs, h4, rfl⟩
        rw [List.head?_eq_none_iff.1 e2] at this
        exact List.not_mem_nil this
      exact fun s hs => hrest s hs (h3 s hs) (h3 _ (hback s hs))
    | some a =>
      have ha := List.mem_of_mem_head? e2
      obtain ⟨s0, h4, h5, rfl⟩ := (mem_into hn hq hlk hL hx).1 ha
      have e3 : pup q lk chi L o = o.set (nm x) (clr o (nm (B.lk s0).1) + δ s0) := by
        simp only [pup, hy, e2, hlk, num_div, hd]
      have huniq : ∀ s ∈ LL Prod.fst B.lk Y, s.1 = x → s = s0 := fun s hs h6 => by
        have h7 := (mem_into hn hq hlk hL hx).2 ⟨s, hs, h6, rfl⟩
        obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 (le_antisymm h2 (List.length_pos_of_mem ha))
        rw [hb, List.mem_singleton] at h7 ha
        exact num_inj hn (h7.trans ha.symm)
      have u1 : ∀ c, clr (o.set (nm x) c) (nm x) = c := clr_set_self (by rw [hlen]; exact hq x)
      have u2 : ∀ c {y}, y ≠ x → clr (o.set (nm x) c) (nm y) = clr o (nm y) := fun c y hyx =>
        clr_set_ne (fun e => hyx (hn e).symm) _ _
      have hcc : ∀ x y : Col, x + y + y = x := by decide
      rw [e3]
      intro s hs
      by_cases h6 : s.1 = x
      · obtain rfl := huniq s hs h6
        rw [u2 _ (hself s hs h6), h6, u1, hcc]
      · by_cases h7 : (B.lk s).1 = x
        · have h8 := huniq _ (hback s hs) h7
          rw [h7, u1, u2 _ h6, ← h8, B.inv, hδ]
        · rw [u2 _ h6, u2 _ h7]; exact hrest s hs h6 h7

end Offset

end Pot

open Pot in
/-- **The colors that `potL` finds** belong to the axes `χ`: `w s` is the color at the first end of `s`. -/
theorem potL_ok {Q : Type*} [Fintype Q] {nm : Q → ℕ} (hn : Function.Injective nm)
    {q : ℕ} (hq : ∀ x, nm x < q) {B : Body Q} (hB : B.Tree) {χ : Sd Q → Col}
    (h1 : ∀ s, s.1 ∈ B.K → χ (op s) = χ s) (h2 : ∀ s, χ (B.lk s) = χ s)
    {K lk : List ℕ} {chi : List Col} (hK : K.Nodup) (hK' : ∀ y, y ∈ K ↔ ∃ x ∈ B.K, nm x = y)
    (hlk : ∀ s : Sd Q, lk.getD (num nm s) (num nm s) = num nm (B.lk s))
    (hchi : ∀ s : Sd Q, clr chi (num nm s) = χ s) :
    ∃ w : Sd Q → Col, (∀ s, s.1 ∈ B.K → w s.nx = w s + χ s) ∧
      (∀ s, B.lk s ≠ s → w (B.lk s) = w s + χ s) ∧
      ∀ s, clr (potL q K lk chi) (num nm s) = w s := by
  have ho := offset_ok hn hq hB hlk (chi := chi) (δ := fun s => ws χ s + ws χ (B.lk s) + χ s)
    (fun s => by
      show ws χ (B.lk s) + ws χ (B.lk (B.lk s)) + χ (B.lk s) = _
      rw [B.inv, h2, add_comm (ws χ (B.lk s))])
    (fun s => by rw [wsN_num hchi, wsN_num hchi, hchi]) K.length B.K K Subset.rfl ⟨hK, hK'⟩ rfl
  refine ⟨fun s => clr (ud (pdn q lk) (pup q lk chi) (fun _ => List.replicate q 0) K.length K) (nm s.1) +
    ws χ s, fun s hs => ?_, fun s hs => ?_, fun s => ?_⟩
  · beta_reduce
    rw [ws_nx h1 s hs, ← add_assoc]; rfl
  · beta_reduce
    rw [ho s (mem_LL.2 ⟨hs, B.mem s hs, B.lk_K (B.mem s hs)⟩)]
    have : ∀ x y z t : Col, x + (y + z + t) + z = x + y + t := by decide +kernel
    exact this _ _ _ _
  · have h3 : num nm s < 4 * q := by have := hq s.1; have := s.2.isLt; unfold num; omega
    exact (clr_map_range _ h3).trans (by rw [num_div, wsN_num hchi])

end Algorithm.Colr
