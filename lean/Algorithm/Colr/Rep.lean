module

public import Algorithm.Colr.Names
public import Algorithm.Colr.NetRound
public import RightAngle.RingRegion

/-!
# What the lists of a piece and of the net mean

* `rd nm F`: the coloring of the sides that the table `F` holds; `nm` numbers the quads, `num nm s` is the
  number of the side `s`.
* `tracks_iff`: `tracksN` gives two sides the same number iff they lie on one track.
* `hl S s`: the side to which `s` has a hard link, `s` if there is none.
* `PcRep S nm M K P`: the lists of `P` are the tables of the piece `K` of the net `M`.
* `Fine nm M K G`: the list `G` is an answer for the piece `K`: one coloring (`E1`) or a pair (`E2`).
-/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace Algorithm.Colr
open RightAngle RightAngle.QuadComplex

variable {Q : Type} [Fintype Q]

/-- The coloring that the table `F` holds. -/
def rd (nm : Q → ℕ) (F : List CC) (s : Sd Q) : CC := fg F (num nm s)

/-- The other side of a hard link (`s` itself if there is none). -/
def hl (S : QuadComplex Q) (s : Sd Q) : Sd Q := if S.lk s = s then (S.glue s).getD s else s

/-- The lists of `P` are the tables of the piece `K` of the net `M`. -/
structure PcRep (S : QuadComplex Q) (nm : Q → ℕ) (M : Net S.nd) (K : Finset Q) (P : Pc) : Prop where
  inj : Function.Injective nm
  lt : ∀ x, nm x < P.q
  surj : ∀ a < P.q, ∃ x, nm x = a
  nodup : P.K.Nodup
  mem_lt : ∀ a ∈ P.K, a < P.q
  mem : ∀ x, nm x ∈ P.K ↔ x ∈ K
  lk : ∀ s, P.lk.getD (num nm s) (num nm s) = num nm (hl S s)
  soft : ∀ s, P.soft.getD (num nm s) (num nm s) = num nm (M.lk s)
  soft0 : ∀ s, P.soft0.getD (num nm s) (num nm s) = num nm (S.lk s)
  stx : ∀ x, P.stx.getD (nm x) false = true ↔ S.Straight x

/-- `G` is an answer for the piece `K` of the net `M`. -/
def Fine {S : QuadComplex Q} (nm : Q → ℕ) (M : Net S.nd) (K : Finset Q) (G : List (List CC)) : Prop :=
  (∃ F, G = [F] ∧ E1 M K (rd nm F)) ∨ ∃ F F', G = [F, F'] ∧ E2 M K (rd nm F) (rd nm F')

/-! ## Numbers of sides -/

section Num
variable {nm : Q → ℕ}

theorem num_nx (s : Sd Q) : num nm s.nx = Algorithm.Geo.nxs (num nm s) :=
  (Algorithm.Geo.nxs_side nm s).symm

theorem op_nx (s : Sd Q) : op s = s.nx.nx := by
  obtain ⟨x, i⟩ := s
  exact Prod.ext rfl ((by decide : ∀ i : Fin 4, i + 2 = i + 1 + 1) i)

theorem num_op (s : Sd Q) : num nm (op s) = opN (num nm s) := by
  rw [op_nx, num_nx, num_nx]; rfl

/-- Even sides have even numbers. -/
theorem num_even (s : Sd Q) : num nm s % 2 = 0 ↔ s.Even := Algorithm.Geo.side_even nm s

end Num

/-! ## Tracks -/

/-- Two sides have the same number in the table of tracks iff they lie on one track. -/
theorem tracks_iff {nm : Q → ℕ} {N : ℕ} (hi : Function.Injective nm) (lt : ∀ s, num nm s < N)
    (surj : ∀ a < N, ∃ s, num nm s = a) {B : Body Q} {lk : List ℕ}
    (hlk : ∀ s, lk.getD (num nm s) (num nm s) = num nm (B.lk s)) (s t : Sd Q) :
    (tracksN N lk).getD (num nm s) 0 = (tracksN N lk).getD (num nm t) 0 ↔ B.tr s = B.tr t := by
  rw [tracksN, classes_ok ?_ (lt s) (lt t)]
  · constructor
    · intro h
      let F : ℕ → Body.Trk Q := fun x => if h : ∃ s, num nm s = x then B.tr h.choose else (∅ : Finset (Sd Q))
      have hF : ∀ s, F (num nm s) = B.tr s := fun s => by
        have h1 : ∃ s', num nm s' = num nm s := ⟨s, rfl⟩
        have h2 : F (num nm s) = B.tr h1.choose := dite_eq_left h1
        rw [h2, num_inj hi h1.choose_spec]
      have key : ∀ x y, Relation.EqvGen (fun a b => (a, b) ∈ (List.range N).flatMap fun s =>
          [(s, opN s), (s, lk.getD s s)]) x y → F x = F y := by
        intro x y h
        induction h with
        | rel x y h =>
          obtain ⟨z, hz, hxy⟩ := List.mem_flatMap.1 h
          obtain ⟨u, rfl⟩ := surj z (List.mem_range.1 hz)
          simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hxy
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [← num_op, hF, hF, Body.tr_op]
          · rw [hlk, hF, hF, Body.tr_lk]
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
      rw [← hF s, ← hF t]; exact key _ _ h
    · intro h
      have h1 := Body.mem_tk.1 (Body.tr_eq.1 h.symm)
      clear h
      induction h1 with
      | refl => exact .refl _
      | @tail b c _ hbc ih =>
        refine .trans _ _ _ ih (.rel _ _ (List.mem_flatMap.2 ⟨num nm b, List.mem_range.2 (lt b), ?_⟩))
        rcases hbc with rfl | rfl
        · rw [num_op]; simp
        · rw [← hlk]; simp
  · intro p hp
    obtain ⟨z, hz, hxy⟩ := List.mem_flatMap.1 hp
    obtain ⟨u, rfl⟩ := surj z (List.mem_range.1 hz)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy
    rcases hxy with rfl | rfl
    · exact ⟨lt u, by rw [← num_op]; exact lt _⟩
    · exact ⟨lt u, by rw [hlk]; exact lt _⟩

/-! ## The hard links -/

section Hard
variable {S : QuadComplex Q}

theorem hl_of_HL {s t : Sd Q} (h : S.HL s t) : hl S s = t := by
  unfold hl; rw [ite_eq_left h.2, h.1]; rfl

theorem hl_ne {s : Sd Q} (h : hl S s ≠ s) : S.HL s (hl S s) := by
  by_cases h1 : S.lk s = s
  · cases h2 : S.glue s with
    | none => exact absurd (by unfold hl; rw [ite_eq_left h1, h2]; rfl) h
    | some t => rw [hl_of_HL ⟨h2, h1⟩]; exact ⟨h2, h1⟩
  · exact absurd (by unfold hl; rw [ite_eq_right h1]) h

theorem HL.ne {s t : Sd Q} (h : S.HL s t) : s ≠ t := S.glue_ne h.1

/-- In a region these are the links of the body of the region. -/
theorem hl_eq_rb {q : Q} {s : Sd Q} (hs : s.1 ∈ S.region q) : hl S s = (S.rb q).lk s := by
  by_cases h : (S.rb q).lk s = s
  · rw [h]
    by_contra h1
    exact rb_lk' hs (hl_ne h1) h
  · exact hl_of_HL (rb_ne h).2

end Hard

/-! ## Reading the tables -/

section Read
variable {S : QuadComplex Q} {nm : Q → ℕ} {M : Net S.nd} {K : Finset Q} {P : Pc}

theorem PcRep.num_lt (h : PcRep S nm M K P) (s : Sd Q) : num nm s < 4 * P.q := by
  have := h.lt s.1; have := s.2.isLt; unfold num; omega

theorem PcRep.num_surj (h : PcRep S nm M K P) {a : ℕ} (ha : a < 4 * P.q) : ∃ s, num nm s = a := by
  obtain ⟨x, hx⟩ := h.surj (a / 4) (by omega)
  exact ⟨(x, ⟨a % 4, Nat.mod_lt _ (by norm_num)⟩), by simp only [num, hx]; omega⟩

theorem PcRep.mem_Sd (h : PcRep S nm M K P) (s : Sd Q) : num nm s ∈ P.Sd ↔ s.1 ∈ K := by
  rw [Pc.mem_Sd, num_div, h.mem]
  exact ⟨fun h => h.2, fun h' => ⟨h.num_lt s, h'⟩⟩

theorem PcRep.mem_ex (h : PcRep S nm M K P) (s : Sd Q) :
    num nm s ∈ P.ex ↔ s.1 ∈ K ∧ S.lk s ≠ s := by
  rw [Pc.mem_ex, h.mem_Sd, h.soft0, (num_inj h.inj).ne_iff]

/-- `K` is a piece: the sides of `K` are the sides `s` with `nd s = K`. -/
theorem nd_eq_iff (hK : ∃ q, K = S.region q) (s : Sd Q) : S.nd s = K ↔ s.1 ∈ K := by
  obtain ⟨q, rfl⟩ := hK; exact nd_iff

theorem PcRep.mem_T (h : PcRep S nm M K P) (hK : ∃ q, K = S.region q) (s : Sd Q) :
    num nm s ∈ P.T ↔ s ∈ TT M K := by
  rw [Pc.mem_T, h.mem_Sd, h.soft, (num_inj h.inj).ne_iff, num_div, h.mem, mem_TT]
  simp only [ne_eq, nd_eq_iff hK]
  tauto

theorem PcRep.mem_KK (h : PcRep S nm M K P) (hK : ∃ q, K = S.region q) (s : Sd Q) :
    num nm s ∈ P.KK ↔ s ∈ KKs M K := by
  rw [Pc.mem_KK, h.mem_Sd, h.soft, (num_inj h.inj).ne_iff, num_div, h.mem, mem_KKs]
  simp only [ne_eq, nd_eq_iff hK]
  tauto

/-- The signed pair of a side. -/
theorem sg_num (F : List CC) (s : Sd Q) : sg F (num nm s) = spS (rd nm F) s := by
  unfold sg spS rd
  by_cases h : s.Even
  · rw [ite_eq_left h, ite_eq_left (num_even s |>.2 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((num_even s).1 h')]

/-- A sum over a list of numbers is a sum over the sides with these numbers. -/
theorem PcRep.sum_num (h : PcRep S nm M K P) {α : Type*} [AddCommMonoid α] {L : List ℕ} (hn : L.Nodup)
    (hL : ∀ a ∈ L, a < 4 * P.q) {Z : Finset (Sd Q)} (hZ : ∀ s, num nm s ∈ L ↔ s ∈ Z) (g : ℕ → α) :
    (L.map g).sum = ∑ s ∈ Z, g (num nm s) := by
  have h1 : L.toFinset = Z.map ⟨num nm, num_inj h.inj⟩ := by
    ext a
    rw [List.mem_toFinset, mem_map]
    constructor
    · intro ha
      obtain ⟨s, rfl⟩ := h.num_surj (hL a ha)
      exact ⟨s, (hZ s).1 ha, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact (hZ s).2 hs
  rw [← List.sum_toFinset g hn, h1, sum_map]
  rfl

/-- The length of such a list. -/
theorem PcRep.length_num (h : PcRep S nm M K P) {L : List ℕ} (hn : L.Nodup)
    (hL : ∀ a ∈ L, a < 4 * P.q) {Z : Finset (Sd Q)} (hZ : ∀ s, num nm s ∈ L ↔ s ∈ Z) :
    L.length = Z.card := by
  have := h.sum_num hn hL hZ fun _ => 1
  simpa using this

theorem PcRep.lt_of_Sd {a : ℕ} (ha : a ∈ P.Sd) : a < 4 * P.q := (Pc.mem_Sd.1 ha).1
theorem PcRep.lt_of_T {a : ℕ} (ha : a ∈ P.T) : a < 4 * P.q := lt_of_Sd (Pc.mem_T.1 ha).1
theorem PcRep.lt_of_KK {a : ℕ} (ha : a ∈ P.KK) : a < 4 * P.q := lt_of_Sd (Pc.mem_KK.1 ha).1
theorem PcRep.lt_of_ex {a : ℕ} (ha : a ∈ P.ex) : a < 4 * P.q := lt_of_Sd (Pc.mem_ex.1 ha).1

/-- A sum over the quads of the piece. -/
theorem PcRep.sum_K (h : PcRep S nm M K P) {α : Type*} [AddCommMonoid α] (g : ℕ → α) :
    (P.K.map g).sum = ∑ x ∈ K, g (nm x) := by
  have h1 : P.K.toFinset = K.map ⟨nm, h.inj⟩ := by
    ext a
    rw [List.mem_toFinset, mem_map]
    constructor
    · intro ha
      obtain ⟨x, rfl⟩ := h.surj a (h.mem_lt a ha)
      exact ⟨x, (h.mem x).1 ha, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (h.mem x).2 hx
  rw [← List.sum_toFinset g h.nodup, h1, sum_map]
  rfl

theorem PcRep.length_K (h : PcRep S nm M K P) : P.K.length = K.card := by
  have := h.sum_K fun _ => 1
  simpa using this

/-! ### The blocks -/

/-- **Two sides have the same block number iff they have the same block.** -/
theorem PcRep.bk_eq_iff (h : PcRep S nm M K P) (hK : ∃ q, K = S.region q) (s t : Sd Q) (d d' : ℕ) :
    P.bk.getD (num nm s) d = P.bk.getD (num nm t) d' ↔ Paint.blk M K s = Paint.blk M K t := by
  have hi := num_inj (nm := nm) h.inj
  have hin : ∀ u : Sd Q, P.inn (num nm u) = true ↔ S.nd u = K := fun u => by
    rw [Pc.inn_iff, num_div, h.mem, nd_eq_iff hK]
  have key : ∀ u : Sd Q, ∀ d, P.bk.getD (num nm u) d = if M.lk u = u then num nm u
      else if S.nd (M.lk u) = K then min (num nm u) (num nm (M.lk u)) else 4 * P.q := fun u d => by
    rw [Pc.getD_bk (h.num_lt u), h.soft]
    simp only [hi.eq_iff, hin]
  have l1 := h.num_lt s
  have l2 := h.num_lt t
  have l3 := h.num_lt (M.lk s)
  have l4 := h.num_lt (M.lk t)
  constructor
  · intro h1
    by_cases hst : s = t
    · rw [hst]
    rw [key, key] at h1
    have n1 : num nm s ≠ num nm t := fun h => hst (hi h)
    have aux : num nm s = num nm (M.lk t) → M.lk s = t := fun h => by rw [hi h, M.inv]
    have aux' : num nm (M.lk s) = num nm t → M.lk s = t := fun h => hi h
    have aux2 : num nm (M.lk s) = num nm (M.lk t) → s = t := fun h => by
      rw [← M.inv s, hi h, M.inv]
    unfold Paint.blk
    by_cases s1 : M.lk s = s
    · rw [ite_eq_left s1] at h1
      by_cases t1 : M.lk t = t
      · rw [ite_eq_left t1] at h1; exact absurd h1 n1
      · rw [ite_eq_right t1] at h1
        split_ifs at h1
        · rcases min_choice (num nm t) (num nm (M.lk t)) with h2 | h2
          · exact absurd (h1.trans h2) n1
          · exact absurd ((s1.symm.trans (aux (h1.trans h2)))) hst
        · omega
    · rw [ite_eq_right s1] at h1
      by_cases s2 : S.nd (M.lk s) = K
      · rw [ite_eq_left s2] at h1
        have hlt : M.lk s = t := by
          split_ifs at h1 with t1
          · rcases min_choice (num nm s) (num nm (M.lk s)) with h2 | h2
            · exact absurd (h2.symm.trans h1) n1
            · exact aux' (h2.symm.trans h1)
          · rcases min_choice (num nm s) (num nm (M.lk s)) with h2 | h2 <;>
            rcases min_choice (num nm t) (num nm (M.lk t)) with h3 | h3 <;> rw [h2, h3] at h1
            · exact absurd h1 n1
            · exact aux h1
            · exact aux' h1
            · exact absurd (aux2 h1) hst
          · have := min_le_left (num nm s) (num nm (M.lk s)); omega
        have hlt' : M.lk t = s := by rw [← hlt, M.inv]
        have t1 : M.lk t ≠ t := by rw [hlt']; exact hst
        by_cases s3 : S.nd s = K
        · rw [ite_eq_right s1, ite_eq_left s2, ite_eq_right t1, hlt', ite_eq_left s3, hlt]
          ext r
          simp only [mem_insert, mem_singleton, or_comm]
        · rw [ite_eq_right t1, hlt', ite_eq_right s3, hlt] at h1
          rw [hlt] at l3
          have := min_le_left (num nm s) (num nm t); omega
      · rw [ite_eq_right s2] at h1
        split_ifs at h1 with t1 t2
        · omega
        · have := min_le_left (num nm t) (num nm (M.lk t)); omega
        · rw [ite_eq_right s1, ite_eq_right s2, ite_eq_right t1, ite_eq_right t2]
  · intro h1
    by_cases hst : s = t
    · rw [hst, key, key]
    rw [key, key]
    rcases Paint.blk_eq hst h1 with h2 | ⟨⟨s1, s2⟩, t1, t2⟩
    · have h3 : M.lk t = s := by rw [← h2, M.inv]
      have s1 : M.lk s ≠ s := by rw [h2]; exact Ne.symm hst
      have t1 : M.lk t ≠ t := by rw [h3]; exact hst
      by_cases s2 : S.nd t = K <;> by_cases t2 : S.nd s = K
      · rw [ite_eq_right s1, ite_eq_right t1, h2, h3, ite_eq_left s2, ite_eq_left t2, min_comm]
      · exfalso
        unfold Paint.blk at h1
        rw [ite_eq_right s1, ite_eq_right t1, h2, h3, ite_eq_left s2, ite_eq_right t2] at h1
        simp at h1
      · exfalso
        unfold Paint.blk at h1
        rw [ite_eq_right s1, ite_eq_right t1, h2, h3, ite_eq_right s2, ite_eq_left t2] at h1
        exact absurd h1.symm (by simp)
      · rw [ite_eq_right s1, ite_eq_right t1, h2, h3, ite_eq_right s2, ite_eq_right t2]
    · rw [ite_eq_right s1, ite_eq_right s2, ite_eq_right t1, ite_eq_right t2]

/-- Block numbers are at most `4 q`. -/
theorem PcRep.bk_le (h : PcRep S nm M K P) (s : Sd Q) (d : ℕ) : P.bk.getD (num nm s) d ≤ 4 * P.q := by
  have := h.num_lt s
  rw [Pc.getD_bk this]
  split_ifs
  · exact this.le
  · exact (min_le_left _ _).trans this.le
  · exact le_rfl

/-- **The numbers of the blocks of a tree do not cross.** -/
theorem PcRep.noCross (h : PcRep S nm M K P) (hM : NetOk M) (hcR : M.Conn (M.del K).X) (hT : S.Tr K) :
    ∀ a c b d, [a, c, b, d].Sublist (S.ords K) → P.bk.getD (num nm a) 0 = P.bk.getD (num nm b) 0 →
      P.bk.getD (num nm c) 0 = P.bk.getD (num nm d) 0 →
      P.bk.getD (num nm a) 0 = P.bk.getD (num nm c) 0 := by
  have hK : ∃ q, K = S.region q := by obtain ⟨q, h, _⟩ := hT; exact ⟨q, h⟩
  intro a c b d hs h1 h2
  rw [h.bk_eq_iff hK] at h1 h2 ⊢
  exact hM.noCross_blk hcR hT a c b d hs h1 h2

end Read

/-! ## The tests and the answer of `piece` -/

section Tests
variable {S : QuadComplex Q} {nm : Q → ℕ} {M : Net S.nd} {K : Finset Q} {P : Pc}

theorem piece_kind (hK : S.Tr K ∨ S.Rg K) : ∃ q, K = S.region q := by
  rcases hK with ⟨q, h, _⟩ | ⟨q, h, _⟩ <;> exact ⟨q, h⟩

theorem PcRep.length_hard (h : PcRep S nm M K P) (hK : ∃ q, K = S.region q) :
    (P.Sd.filter fun s => decide (P.lk.getD s s ≠ s)).length = S.hs K := by
  unfold QuadComplex.hs
  refine h.length_num (P.nodup_Sd.filter _) (fun a ha => lt_of_Sd (List.mem_filter.1 ha).1) fun s => ?_
  rw [List.mem_filter, h.mem_Sd, decide_eq_true_iff, h.lk, (num_inj h.inj).ne_iff, mem_filter]
  obtain ⟨q, rfl⟩ := hK
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mem_univ _, h1, _, hl_ne h2, region_out _ _ (hl_ne h2) h1⟩
  · rintro ⟨_, h1, w, h2, _⟩
    exact ⟨h1, by rw [hl_of_HL h2]; exact (HL.ne h2).symm⟩

/-- The cycle test on the lists. -/
theorem PcRep.h1_iff (h : PcRep S nm M K P) (hK : S.Tr K ∨ S.Rg K) : P.h1 = true ↔ S.Rg K := by
  unfold Pc.h1
  rw [decide_eq_true_iff, h.length_hard (piece_kind hK), h.length_K]
  constructor
  · intro h1
    refine hK.resolve_left ?_
    rintro ⟨q, rfl, h2 | ⟨h2, h3⟩⟩
    · have h4 : S.hs (S.region q) = 0 := by
        unfold QuadComplex.hs
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro u _ ⟨h5, w, h6, _⟩
        rw [region_straight h2, mem_singleton] at h5
        have h7 := lk_soft h6.1 (Or.inl (h5 ▸ h2))
        exact HL.ne h6 (h6.2.symm.trans h7)
      rw [h4, region_straight h2] at h1
      simp at h1
    · rw [hs_region h2] at h1
      have := h3.1
      omega
  · rintro ⟨q, rfl, h2, h3⟩
    rw [hs_region h2, h3.1]
    omega

theorem PcRep.h2_eq (h : PcRep S nm M K P) (hK : S.Tr K ∨ S.Rg K) : (P.h2 : ℤ) = 2 * S.paint.h K := by
  have h1 := h.h1_iff hK
  show ((if P.h1 then 2 else 0 : ℕ) : ℤ) = 2 * (if S.Rg K then 1 else 0 : ℤ)
  by_cases h2 : S.Rg K
  · rw [ite_eq_left h2, ite_eq_left (h1.2 h2)]; rfl
  · rw [ite_eq_right h2, ite_eq_right fun h3 => h2 (h1.1 h3)]; rfl

/-- The breaks in one quad. -/
theorem bqL_num (F : List CC) (x : Q) : bqL F (nm x) = bq fun j => rd nm F (x, j) := by
  have key : ∀ (p : ℕ → Prop) [DecidablePred p], ((List.range 4).filter fun i => decide (p i)).length =
      ∑ j : Fin 4, if p j then 1 else 0 := fun p _ => by
    rw [Fin.sum_univ_four]
    by_cases h0 : p 0 <;> by_cases h1 : p 1 <;> by_cases h2 : p 2 <;> by_cases h3 : p 3 <;>
      simp [List.range_succ, h0, h1, h2, h3]
  unfold bqL bq
  rw [key]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : 4 * nm x + (j + 1 : ℕ) % 4 = num nm (x, j + 1) := by
    unfold num; simp [Fin.val_add]
  rw [h1]
  exact if_congr Iff.rfl rfl rfl

theorem PcRep.brk_eq (h : PcRep S nm M K P) (F : List CC) :
    (P.K.map fun x => bqL F x).sum = brk K (rd nm F) := by
  rw [h.sum_K, QuadComplex.brk_eq]
  exact Finset.sum_congr rfl fun x _ => bqL_num F x

theorem PcRep.cost_eq (h : PcRep S nm M K P) (hK : ∃ q, K = S.region q) (F : List CC) :
    (P.cost F : ℤ) = 2 * (brk K (rd nm F) : ℤ) +
      ∑ p ∈ KKs M K, (1 + ip (spS (rd nm F) p) (spS (rd nm F) (M.lk p))) := by
  unfold Pc.cost
  rw [h.brk_eq, h.sum_num P.nodup_KK (fun a => lt_of_KK) (h.mem_KK hK)]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ip1_eq, h.soft, sg_num, sg_num]

theorem PcRep.length_KK (h : PcRep S nm M K P) (hK : ∃ q, K = S.region q) :
    P.KK.length = (KKs M K).card := h.length_num P.nodup_KK (fun _ => lt_of_KK) (h.mem_KK hK)

theorem PcRep.length_T (h : PcRep S nm M K P) (hK : ∃ q, K = S.region q) :
    P.T.length = (TT M K).card := h.length_num P.nodup_T (fun _ => lt_of_T) (h.mem_T hK)

/-- `f` paints the piece. -/
theorem PcRep.paints_iff (h : PcRep S nm M K P) (F : List CC) :
    P.paints F = true ↔ S.Paints K (rd nm F) := by
  have e1 : ∀ s, fg F (num nm s) = rd nm F s := fun _ => rfl
  have e2 : ∀ (x : Q) (i : Fin 4), 4 * nm x + (i : ℕ) = num nm (x, i) := fun _ _ => rfl
  have e3 : ∀ x : Q, bqL F (nm x) = 0 ↔ ∀ i, (rd nm F (x, i)).2 = (rd nm F (x, i + 1)).1 := fun x => by
    rw [bqL_num]
    unfold bq
    rw [Finset.sum_eq_zero_iff]
    refine ⟨fun h1 i => ?_, fun h1 i _ => by simp [h1 i]⟩
    have := h1 i (mem_univ _)
    by_contra h2
    simp [h2] at this
  unfold Pc.paints
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ∀ s : Sd Q, s.1 ∈ K → (rd nm F s).1 ≠ (rd nm F s).2 ∧
        (hl S s = s ∨ rd nm F (hl S s) = ((rd nm F s).2, (rd nm F s).1)) := fun s hs => by
      have := of_decide_eq_true (h1 _ ((h.mem_Sd s).2 hs))
      rwa [h.lk, (num_inj h.inj).eq_iff] at this
    have h2' := fun x (hx : x ∈ K) => h2 _ ((h.mem x).2 hx)
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_iff,
      Bool.or_eq_true, Bool.not_eq_true'] at h2'
    refine ⟨fun s hs => (h1' s hs).1, fun s t hst hs => ?_, fun x hx c => ?_, fun x hx hst => ?_⟩
    · have h3 := (h1' s hs).2
      rw [hl_of_HL hst] at h3
      exact h3.resolve_left (HL.ne hst).symm
    · obtain ⟨i, hi, h3⟩ := (h2' x hx).1 c (mem_cols c)
      exact ⟨⟨i, hi⟩, h3⟩
    · rw [← e3]
      exact (h2' x hx).2.resolve_left fun h3 => by rw [(h.stx x).2 hst] at h3; cases h3
  · intro hP
    constructor
    · intro a ha
      obtain ⟨s, rfl⟩ := h.num_surj (lt_of_Sd ha)
      have hs := (h.mem_Sd s).1 ha
      rw [decide_eq_true_iff, h.lk, (num_inj h.inj).eq_iff]
      refine ⟨hP.ne s hs, ?_⟩
      by_cases h3 : hl S s = s
      · exact Or.inl h3
      · exact Or.inr (hP.hard _ _ (hl_ne h3) hs)
    · intro a ha
      obtain ⟨x, rfl⟩ := h.surj a (h.mem_lt a ha)
      have hx := (h.mem x).1 ha
      simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
        decide_eq_true_iff, Bool.or_eq_true, Bool.not_eq_true']
      constructor
      · intro c _
        obtain ⟨i, hi⟩ := hP.all x hx c
        exact ⟨i, i.isLt, hi⟩
      · by_cases h3 : S.Straight x
        · exact Or.inr ((e3 x).2 (hP.str x hx h3))
        · left
          by_contra h4
          exact h3 ((h.stx x).1 (by simpa using h4))

/-- A pair found by `twin`. -/
theorem PcRep.twin_some (h : PcRep S nm M K P) (hK : ∃ q, K = S.region q) {F : List CC} {e : ℕ × ℕ}
    (he : twin F P.T = some e) :
    ∃ p q, e = (num nm p, num nm q) ∧ Twn (spS (rd nm F)) (TT M K) p q := by
  have h1 := List.mem_of_find?_eq_some he
  have h2 := List.find?_some he
  simp only [List.mem_flatMap, List.mem_map] at h1
  obtain ⟨a, ha, b, hb, rfl⟩ := h1
  obtain ⟨p, rfl⟩ := h.num_surj (lt_of_T ha)
  obtain ⟨q, rfl⟩ := h.num_surj (lt_of_T hb)
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h2
  obtain ⟨⟨h3, h4⟩, h5⟩ := h2
  rw [sg_num, sg_num] at h4
  refine ⟨p, q, rfl, (h.mem_T hK p).1 ha, (h.mem_T hK q).1 hb, fun h6 => h3 (by rw [h6]), h4,
    fun r hr hax => ?_⟩
  have h6 := of_decide_eq_true (h5 _ ((h.mem_T hK r).2 hr))
  simp only [sg_num, (num_inj h.inj).eq_iff] at h6
  rcases h6 with h6 | h6 | h6
  · exact Or.inl h6
  · exact Or.inr h6
  · exact absurd hax h6

theorem PcRep.twin_none (h : PcRep S nm M K P) (hK : ∃ q, K = S.region q) {F : List CC}
    (he : twin F P.T = none) (p q : Sd Q) : ¬ Twn (spS (rd nm F)) (TT M K) p q := by
  intro ht
  have h1 := List.find?_eq_none.1 he (num nm p, num nm q) (List.mem_flatMap.2
    ⟨_, (h.mem_T hK p).2 ht.hp, List.mem_map.2 ⟨_, (h.mem_T hK q).2 ht.hq, rfl⟩⟩)
  apply h1
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  refine ⟨⟨fun h2 => ht.ne (num_inj h.inj h2), by rw [sg_num, sg_num]; exact ht.neg⟩, fun a ha => ?_⟩
  obtain ⟨r, rfl⟩ := h.num_surj (lt_of_T ha)
  rw [decide_eq_true_iff]
  simp only [sg_num, (num_inj h.inj).eq_iff]
  by_cases h2 : (spS (rd nm F) r).1 = (spS (rd nm F) p).1
  · rcases ht.only r ((h.mem_T hK r).1 ha) h2 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr h2)

/-- The block of the links to other pieces is good. -/
theorem PcRep.goodL_iff (h : PcRep S nm M K P) (hK : ∃ q, K = S.region q) (F : List CC) :
    goodL F P.T = true ↔ GoodS (spS (rd nm F)) (TT M K) := by
  have h1 : ∀ c, (P.T.filter fun p => decide ((sg F p).1 = c)).length =
      ((TT M K).filter fun p => (spS (rd nm F) p).1 = c).card := fun c => by
    refine h.length_num (P.nodup_T.filter _) (fun a ha => lt_of_T (List.mem_filter.1 ha).1) fun s => ?_
    rw [List.mem_filter, h.mem_T hK, decide_eq_true_iff, sg_num, mem_filter]
  unfold goodL GoodS
  rw [Bool.or_eq_true, List.any_eq_true]
  refine or_congr ⟨?_, ?_⟩ ⟨fun h2 => ?_, ?_⟩
  · rintro ⟨c, _, h2⟩
    refine ⟨c, ?_⟩
    rw [Nat.odd_iff, ← h1]
    exact of_decide_eq_true h2
  · rintro ⟨c, h2⟩
    refine ⟨c, mem_cols c, ?_⟩
    rw [Nat.odd_iff, ← h1] at h2
    exact decide_eq_true h2
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h2
    obtain ⟨p, q, _, ht⟩ := h.twin_some hK he
    exact ⟨p, ht.hp, q, ht.hq, ht.ne, ht.neg, ht.only⟩
  · rintro ⟨p, hp, q, hq, a1, a2, a3⟩
    rw [Option.isSome_iff_ne_none]
    exact fun he => h.twin_none hK he p q ⟨hp, hq, a1, a2, a3⟩

/-- The test for one coloring. -/
theorem PcRep.fine1_iff (h : PcRep S nm M K P) (hK : S.Tr K ∨ S.Rg K) (F : List CC) :
    P.fine1 F = true ↔ E1 M K (rd nm F) := by
  have hK' := piece_kind hK
  unfold Pc.fine1 E1
  rw [Bool.and_eq_true, h.paints_iff, decide_eq_true_iff]
  refine and_congr_right fun _ => ?_
  have h1 := h.cost_eq hK' F
  have h2 := h.h2_eq hK
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← h.length_KK hK'] at h1
  have h3 : (0 < P.T.length ∧ goodL F P.T = false) ↔
      (TT M K).Nonempty ∧ ¬ GoodS (spS (rd nm F)) (TT M K) := by
    rw [h.length_T hK', card_pos, ← h.goodL_iff hK' F, Bool.not_eq_true]
  by_cases h4 : (TT M K).Nonempty ∧ ¬ GoodS (spS (rd nm F)) (TT M K)
  · rw [ite_eq_left h4, ite_eq_left (h3.2 h4)]; omega
  · rw [ite_eq_right h4, ite_eq_right fun h5 => h4 (h3.1 h5)]; omega

/-- The test for a pair. -/
theorem PcRep.fine2_iff (h : PcRep S nm M K P) (hK : S.Tr K ∨ S.Rg K) (F F' : List CC) :
    P.fine2 F F' = true ↔ E2 M K (rd nm F) (rd nm F') := by
  have hK' := piece_kind hK
  have h1 := h.cost_eq hK' F
  have h1' := h.cost_eq hK' F'
  have h2 := h.h2_eq hK
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← h.length_KK hK'] at h1 h1'
  unfold Pc.fine2 E2
  simp only [Bool.and_eq_true, decide_eq_true_iff, h.paints_iff]
  constructor
  · rintro ⟨⟨⟨h3, h4⟩, h5⟩, h6, h7, h8, h9⟩
    obtain ⟨a, b, hab⟩ := List.length_eq_two.1 h3
    have ha : a ∈ P.T := by rw [hab]; simp
    have hb : b ∈ P.T := by rw [hab]; simp
    have hn : a ≠ b := by have := P.nodup_T; rw [hab] at this; simpa using this
    obtain ⟨p, rfl⟩ := h.num_surj (lt_of_T ha)
    obtain ⟨q, rfl⟩ := h.num_surj (lt_of_T hb)
    simp only [hab, List.getD_cons_zero, List.getD_cons_succ, sg_num] at h6 h7
    refine ⟨p, q, fun h => hn (by rw [h]), ?_, h4, h5, h6, h7, by omega, by omega⟩
    ext r
    rw [← h.mem_T hK', hab]
    simp [(num_inj h.inj).eq_iff]
  · rintro ⟨p, q, hpq, hT, h4, h5, h6, h7, h8, h9⟩
    have h3 : P.T.length = 2 := by rw [h.length_T hK', hT, card_pair hpq]
    obtain ⟨a, b, hab⟩ := List.length_eq_two.1 h3
    have ha : a ∈ P.T := by rw [hab]; simp
    have hb : b ∈ P.T := by rw [hab]; simp
    have hn : a ≠ b := by have := P.nodup_T; rw [hab] at this; simpa using this
    obtain ⟨r, rfl⟩ := h.num_surj (lt_of_T ha)
    obtain ⟨r', rfl⟩ := h.num_surj (lt_of_T hb)
    rw [h.mem_T hK', hT] at ha hb
    simp only [mem_insert, mem_singleton] at ha hb
    simp only [hab, List.getD_cons_zero, List.getD_cons_succ, sg_num]
    refine ⟨⟨⟨rfl, h4⟩, h5⟩, ?_, ?_, by omega, by omega⟩
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hn
      · exact h6
      · exact h6.symm
      · exact absurd rfl hn
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hn
      · exact h7
      · rw [h7, neg_neg']
      · exact absurd rfl hn

/-- **If one of the candidates is an answer, `piece` finds one.** -/
theorem PcRep.piece_ok (h : PcRep S nm M K P) (hK : S.Tr K ∨ S.Rg K)
    (hc : ∃ c ∈ cands P, E1 M K (rd nm c.1) ∨ E1 M K (rd nm c.2) ∨ E2 M K (rd nm c.1) (rd nm c.2)) :
    Fine nm M K (piece P) := by
  obtain ⟨c, h1, h2⟩ := hc
  unfold piece
  cases e : (cands P).find? fun c => P.fine1 c.1 || P.fine1 c.2 || P.fine2 c.1 c.2 with
  | none =>
    refine absurd ?_ (List.find?_eq_none.1 e c h1)
    rw [Bool.or_eq_true, Bool.or_eq_true, h.fine1_iff hK, h.fine1_iff hK, h.fine2_iff hK]
    tauto
  | some d =>
    have h3 := List.find?_some e
    rw [Bool.or_eq_true, Bool.or_eq_true] at h3
    dsimp only
    by_cases h4 : P.fine1 d.1 = true
    · rw [ite_eq_left h4]
      exact Or.inl ⟨_, rfl, (h.fine1_iff hK _).1 h4⟩
    · rw [ite_eq_right h4]
      by_cases h5 : P.fine1 d.2 = true
      · rw [ite_eq_left h5]
        exact Or.inl ⟨_, rfl, (h.fine1_iff hK _).1 h5⟩
      · rw [ite_eq_right h5]
        exact Or.inr ⟨_, _, rfl, (h.fine2_iff hK _ _).1 ((h3.resolve_left fun h6 => h6.elim h4 h5))⟩

end Tests

end Algorithm.Colr
