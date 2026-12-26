module

public import Algorithm.Colr.Rep

/-!
# The loop over the pieces of the net

`Nt.net` takes one piece after the other out of the net, and puts them back with colors.

* `NtRep S nm C`: the lists of `C` are the tables of the complex `S`: names of the pieces, hard links, links
  of the net at the start, straight quads.
* `NetRep C nm M st`: the state `st` = (names of the pieces, table of links) stands for the net `M`.
* `NtRep.top_some`, `NtRep.top_none`: the piece that `Nt.top` finds can be taken out, and it finds one.
* `NtRep.dn_rep`: a round down leads to the net that is colored next (`Nxt`).
* `NtRep.up_solves`: a round up makes a solution of the net from one of the next net (`net_round_min`).
* **`NtRep.net_ok`**: the colors of `Nt.net` paint all pieces, with a cost at most the bound of the net.

What the pieces without and with a cycle do is asked for as `TreeOk` and `RingOk`.
-/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace Algorithm.Colr
open RightAngle RightAngle.QuadComplex

variable {Q : Type} [Fintype Q] {S : QuadComplex Q} {nm : Q → ℕ} {C : Nt}

/-- The lists of `C` are the tables of the complex. -/
structure NtRep (S : QuadComplex Q) (nm : Q → ℕ) (C : Nt) : Prop where
  inj : Function.Injective nm
  lt : ∀ x, nm x < C.q
  surj : ∀ a < C.q, ∃ x, nm x = a
  pcs : ∀ x y, C.pcs.getD (nm x) 0 = C.pcs.getD (nm y) 0 ↔ S.region x = S.region y
  pcs_lt : ∀ x, C.pcs.getD (nm x) 0 < C.q
  hard : ∀ s, C.hard.getD (num nm s) (num nm s) = num nm (hl S s)
  soft0 : ∀ s, C.soft0.getD (num nm s) (num nm s) = num nm (S.lk s)
  stx : ∀ x, C.stx.getD (nm x) false = true ↔ S.Straight x
  len_pcs : C.pcs.length = C.q
  len_soft0 : C.soft0.length = 4 * C.q

/-- The state `st`: the names of the pieces of the net `M`, and the table of its links. -/
structure NetRep (C : Nt) (nm : Q → ℕ) (M : Net S.nd) (st : List ℕ × List ℕ) : Prop where
  nodup : st.1.Nodup
  mem : ∀ x, C.pcs.getD (nm x) 0 ∈ st.1 ↔ S.region x ∈ M.X
  sub : ∀ a ∈ st.1, ∃ x, C.pcs.getD (nm x) 0 = a
  len : st.2.length = 4 * C.q
  lk : ∀ s, st.2.getD (num nm s) (num nm s) = num nm (M.lk s)

/-- What the loop asks of the candidates for a piece without cycle. -/
def TreeOk (S : QuadComplex Q) (nm : Q → ℕ) : Prop :=
  ∀ (M : Net S.nd) (K : Finset Q) (P : Pc), PcRep S nm M K P → NetOk M → M.Conn (M.del K).X → S.Tr K →
    ∃ c ∈ treeC P, E1 M K (rd nm c.1) ∨ E1 M K (rd nm c.2) ∨ E2 M K (rd nm c.1) (rd nm c.2)

/-- What the loop asks of the candidates for a piece with one cycle. -/
def RingOk (S : QuadComplex Q) (nm : Q → ℕ) : Prop :=
  ∀ (M : Net S.nd) (K : Finset Q) (P : Pc), PcRep S nm M K P → NetOk M → S.Rg K →
    ∃ f ∈ ringC P, E1 M K (rd nm f)

/-- **One piece:** `piece` gives an answer. -/
theorem piece_fine (htree : TreeOk S nm) (hring : RingOk S nm) {M : Net S.nd} {K : Finset Q} {P : Pc}
    (h : PcRep S nm M K P) (hM : NetOk M) (hcR : M.Conn (M.del K).X)
    (hk : S.Tr K ∨ S.Rg K) : Fine nm M K (piece P) := by
  refine h.piece_ok hk ?_
  by_cases h1 : S.Rg K
  · obtain ⟨f, hf, h2⟩ := hring M K P h hM h1
    refine ⟨(f, f), ?_, Or.inl h2⟩
    unfold cands
    rw [ite_eq_left ((h.h1_iff hk).2 h1)]
    exact List.mem_map.2 ⟨f, hf, rfl⟩
  · have := htree M K P h hM hcR (hk.resolve_right h1)
    unfold cands
    rwa [ite_eq_right fun h2 => h1 ((h.h1_iff hk).1 h2)]

/-- In a complex of the class C every piece is a tree or a ring. -/
theorem kind_of_inC (hC : S.InC) {K : Finset Q} (hK : ∃ q, K = S.region q) : S.Tr K ∨ S.Rg K := by
  obtain ⟨q, rfl⟩ := hK
  by_cases h : S.Straight q
  · exact Or.inl ⟨q, rfl, Or.inl h⟩
  · rcases hC q h with h1 | h1
    · exact Or.inl ⟨q, rfl, Or.inr ⟨h, h1⟩⟩
    · exact Or.inr ⟨q, rfl, h, h1⟩

namespace NtRep
variable (hC : NtRep S nm C)
include hC

theorem num_lt (s : Sd Q) : num nm s < 4 * C.q := by
  have := hC.lt s.1; have := s.2.isLt; unfold num; omega

theorem num_surj {a : ℕ} (ha : a < 4 * C.q) : ∃ s, num nm s = a := by
  obtain ⟨x, hx⟩ := hC.surj (a / 4) (by omega)
  exact ⟨(x, ⟨a % 4, Nat.mod_lt _ (by norm_num)⟩), by simp only [num, hx]; omega⟩

/-- The lists of one piece. -/
theorem pc_rep {M : Net S.nd} {st : List ℕ × List ℕ} (h : NetRep C nm M st) (x : Q) :
    PcRep S nm M (S.region x) (C.pc (C.pcs.getD (nm x) 0) st.2) where
  inj := hC.inj
  lt := hC.lt
  surj := hC.surj
  nodup := List.nodup_range.filter _
  mem_lt a ha := List.mem_range.1 (List.mem_filter.1 ha).1
  mem y := by
    show nm y ∈ (List.range C.q).filter _ ↔ _
    rw [List.mem_filter, List.mem_range, decide_eq_true_iff, hC.pcs]
    exact ⟨fun h1 => h1.2 ▸ region_self y, fun h1 => ⟨hC.lt y, region_eq h1⟩⟩
  lk := hC.hard
  soft := h.lk
  soft0 := hC.soft0
  stx := hC.stx

/-- The state without the piece of `x`. -/
theorem del_rep {M : Net S.nd} {st : List ℕ × List ℕ} (h : NetRep C nm M st) (x : Q) :
    NetRep C nm (M.del (S.region x))
      (st.1.erase (C.pcs.getD (nm x) 0), C.dl (C.pcs.getD (nm x) 0) st.2) where
  nodup := h.nodup.erase _
  mem y := by
    show _ ∈ st.1.erase _ ↔ _
    rw [h.nodup.mem_erase_iff, mem_del, h.mem, Ne, hC.pcs]
  sub a ha := h.sub a (List.mem_of_mem_erase ha)
  len := Nt.length_dl _ _ _
  lk s := by
    show (C.dl _ st.2).getD _ _ = _
    rw [Nt.getD_dl (hC.num_lt s), h.lk, num_div, num_div]
    simp only [hC.pcs]
    by_cases h1 : S.region s.1 = S.region x ∨ S.region (M.lk s).1 = S.region x
    · rw [ite_eq_left h1, del_lk_self h1]
    · rw [ite_eq_right h1, Net.del_lk (M := M) (K := S.region x) (p := s)
        (fun h2 => h1 (Or.inl h2)) (fun h2 => h1 (Or.inr h2))]

/-- **The test for "connected".** -/
theorem conn_iff {M : Net S.nd} {st : List ℕ × List ℕ} (h : NetRep C nm M st)
    (hX : ∀ K ∈ M.X, ∃ x, K = S.region x) :
    C.conn st.1 st.2 = true ↔ M.Conn M.X := by
  have hL : ∀ p ∈ (List.range (4 * C.q)).map (fun s =>
      (C.pcs.getD (s / 4) 0, C.pcs.getD (st.2.getD s s / 4) 0)), ∃ s : Sd Q,
        p = (C.pcs.getD (nm s.1) 0, C.pcs.getD (nm (M.lk s).1) 0) := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
    obtain ⟨s, rfl⟩ := hC.num_surj (List.mem_range.1 ha)
    exact ⟨s, by rw [h.lk, num_div, num_div]⟩
  have hL' : ∀ s : Sd Q, (C.pcs.getD (nm s.1) 0, C.pcs.getD (nm (M.lk s).1) 0) ∈
      (List.range (4 * C.q)).map (fun s =>
        (C.pcs.getD (s / 4) 0, C.pcs.getD (st.2.getD s s / 4) 0)) := fun s =>
    List.mem_map.2 ⟨num nm s, List.mem_range.2 (hC.num_lt s), by rw [h.lk, num_div, num_div]⟩
  have hcl := fun x y : Q => classes_ok (L := (List.range (4 * C.q)).map (fun s =>
      (C.pcs.getD (s / 4) 0, C.pcs.getD (st.2.getD s s / 4) 0))) (n := C.q)
    (fun p hp => by obtain ⟨s, rfl⟩ := hL p hp; exact ⟨hC.pcs_lt _, hC.pcs_lt _⟩)
    (hC.pcs_lt x) (hC.pcs_lt y)
  unfold Nt.conn
  simp only [List.all_eq_true, decide_eq_true_iff]
  constructor
  · intro h1 Z hZ ⟨K, hK⟩ hne
    obtain ⟨K', hK', hn⟩ : ∃ K' ∈ M.X, K' ∉ Z := by
      by_contra h2
      push Not at h2
      exact hne (subset_antisymm hZ h2)
    by_contra h2
    push Not at h2
    -- the names of `Z` are closed under the links
    let W : ℕ → Prop := fun a => ∃ x, C.pcs.getD (nm x) 0 = a ∧ S.region x ∈ Z
    have hW : ∀ x, W (C.pcs.getD (nm x) 0) ↔ S.region x ∈ Z := fun x =>
      ⟨fun ⟨y, h3, h4⟩ => (hC.pcs y x).1 h3 ▸ h4, fun h3 => ⟨x, rfl, h3⟩⟩
    have key : ∀ a b, Relation.EqvGen (fun a b => (a, b) ∈ (List.range (4 * C.q)).map (fun s =>
        (C.pcs.getD (s / 4) 0, C.pcs.getD (st.2.getD s s / 4) 0))) a b → (W a ↔ W b) := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        obtain ⟨s, hs⟩ := hL _ hab
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
        rw [hW, hW]
        by_cases h3 : M.lk s = s
        · rw [h3]
        · constructor
          · exact fun h4 => h2 s h4 (M.mem' h3)
          · intro h4
            have h5 := h2 (M.lk s) h4
            rw [M.inv] at h5
            exact h5 (M.mem s h3)
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h3 h4 => exact h3.trans h4
    obtain ⟨x, rfl⟩ := hX K (hZ hK)
    obtain ⟨y, rfl⟩ := hX K' hK'
    have h3 := (hcl x y).1 (h1 _ ((h.mem x).2 (hZ hK)) _ ((h.mem y).2 hK'))
    exact hn ((hW y).1 ((key _ _ h3).1 ((hW x).2 hK)))
  · intro h1 a ha b hb
    obtain ⟨x, rfl⟩ := h.sub a ha
    obtain ⟨y, rfl⟩ := h.sub b hb
    rw [hcl]
    let Z : Finset (Finset Q) := M.X.filter fun K => ∀ z, K = S.region z →
      Relation.EqvGen (fun a b => (a, b) ∈ (List.range (4 * C.q)).map (fun s =>
        (C.pcs.getD (s / 4) 0, C.pcs.getD (st.2.getD s s / 4) 0))) (C.pcs.getD (nm x) 0) (C.pcs.getD (nm z) 0)
    have hZ : Z = M.X := by
      by_contra hne
      obtain ⟨p, h2, h3, h4⟩ := h1 Z (filter_subset _ _) ⟨S.region x, mem_filter.2 ⟨(h.mem x).1 ha,
        fun z hz => by rw [(hC.pcs x z).2 hz]; exact .refl _⟩⟩ hne
      refine h4 (mem_filter.2 ⟨h3, fun z hz => ?_⟩)
      have h5 := (mem_filter.1 h2).2 p.1 rfl
      rw [← (hC.pcs (M.lk p).1 z).2 hz]
      exact .trans _ _ _ h5 (.rel _ _ (hL' p))
    have h2 : S.region y ∈ Z := hZ ▸ (h.mem y).1 hb
    exact (mem_filter.1 h2).2 y rfl

/-! ## One round -/

/-- What `Nt.top` finds: a piece that can be taken out. -/
theorem top_some {M : Net S.nd} {st : List ℕ × List ℕ} (h : NetRep C nm M st) (hM : NetOk M) {a : ℕ}
    (ha : C.top st = some a) :
    ∃ x, a = C.pcs.getD (nm x) 0 ∧ S.region x ∈ M.X ∧ M.Conn (M.del (S.region x)).X := by
  have h1 := List.mem_of_find?_eq_some ha
  have h2 := List.find?_some ha
  obtain ⟨x, rfl⟩ := h.sub a h1
  refine ⟨x, rfl, (h.mem x).1 h1, ?_⟩
  rw [← conn_del_iff]
  exact (hC.conn_iff (hC.del_rep h x) fun K hK => mem_reg hM (mem_del.1 hK).2).1 h2

/-- `Nt.top` finds a piece if there is one. -/
theorem top_none {M : Net S.nd} {st : List ℕ × List ℕ} (h : NetRep C nm M st) (hM : NetOk M)
    (ha : C.top st = none) : M.X = ∅ := by
  by_contra h1
  obtain ⟨K, hK, h2⟩ := hM.exists_end (ne_empty_iff_nonempty.1 h1)
  obtain ⟨x, rfl⟩ := mem_reg hM hK
  refine List.find?_eq_none.1 ha _ ((h.mem x).2 hK) ?_
  exact (hC.conn_iff (hC.del_rep h x) fun K hK => mem_reg hM (mem_del.1 hK).2).2 (conn_del_iff.2 h2)

/-- Two partners are linked: the table of the links. -/
theorem sew_rep {M : Net S.nd} {st : List ℕ × List ℕ} (h : NetRep C nm M st) (x : Q) {p q : Sd Q}
    (hp : p ∈ TT M (S.region x)) (hq : q ∈ TT M (S.region x)) (hpq : p ≠ q) :
    NetRep C nm (sewT M (S.region x) p q hp hq hpq) (st.1.erase (C.pcs.getD (nm x) 0),
      ((C.dl (C.pcs.getD (nm x) 0) st.2).set (st.2.getD (num nm p) 0) (st.2.getD (num nm q) 0)).set
        (st.2.getD (num nm q) 0) (st.2.getD (num nm p) 0)) := by
  have h0 := hC.del_rep h x
  have hl : ∀ s, st.2.getD (num nm s) 0 = num nm (M.lk s) := fun s => by
    rw [← h.lk]; exact getD_congr (by rw [h.len]; exact hC.num_lt s) _ _
  refine ⟨h0.nodup, h0.mem, h0.sub, by simp, fun s => ?_⟩
  have hi := num_inj (nm := nm) hC.inj
  have hlen : ∀ s, num nm s < (C.dl (C.pcs.getD (nm x) 0) st.2).length := fun s => by
    rw [Nt.length_dl]; exact hC.num_lt s
  have hne : M.lk p ≠ M.lk q := fun h1 => hpq (by rw [← M.inv p, h1, M.inv])
  rw [hl, hl]
  show (((C.dl _ st.2).set _ _).set _ _).getD _ _ = _
  by_cases h2 : s = M.lk q
  · subst h2
    rw [getD_set_self (by rw [List.length_set]; exact hlen _), sewT_lk_right]
  · rw [getD_set_ne (fun h3 => h2 (hi h3).symm)]
    by_cases h1 : s = M.lk p
    · subst h1
      rw [getD_set_self (hlen _), sewT_lk_left]
    · rw [getD_set_ne (fun h3 => h1 (hi h3).symm), sewT_lk_ne hp hq hpq h1 h2]
      exact h0.lk s

/-- **A round down** leads to the net that is colored next. -/
theorem dn_rep {M : Net S.nd} {st : List ℕ × List ℕ} (h : NetRep C nm M st) (x : Q)
    (hf : Fine nm M (S.region x) (piece (C.pc (C.pcs.getD (nm x) 0) st.2))) :
    ∃ R, Nxt M (S.region x) {f | ∃ F ∈ piece (C.pc (C.pcs.getD (nm x) 0) st.2), rd nm F = f} R ∧
      NetRep C nm R (st.1.erase (C.pcs.getD (nm x) 0), C.nxt (C.pcs.getD (nm x) 0) st.2) := by
  have hP := hC.pc_rep h x
  unfold Nt.nxt
  rcases hf with ⟨F, hG, hE⟩ | ⟨F, F', hG, hE⟩
  · have hA : {f | ∃ F ∈ piece (C.pc (C.pcs.getD (nm x) 0) st.2), rd nm F = f} = {rd nm F} := by
      rw [hG]; ext f; simp [eq_comm]
    rw [hA]
    simp only [hG, List.length_singleton, List.getD_cons_zero, ite_true]
    cases he : twin F (C.pc (C.pcs.getD (nm x) 0) st.2).T with
    | none => exact ⟨_, .none _ hE (hP.twin_none ⟨x, rfl⟩ he), hC.del_rep h x⟩
    | some e =>
      obtain ⟨p, q, rfl, ht⟩ := hP.twin_some ⟨x, rfl⟩ he
      exact ⟨_, .twin _ hE p q ht, hC.sew_rep h x ht.hp ht.hq ht.ne⟩
  · have hA : {f | ∃ F ∈ piece (C.pc (C.pcs.getD (nm x) 0) st.2), rd nm F = f} = {rd nm F, rd nm F'} := by
      rw [hG]; ext f; simp [eq_comm]
    rw [hA]
    simp only [hG, List.length_cons, List.length_nil]
    exact ⟨_, .two _ _ hE, hC.del_rep h x⟩

/-- The turned table. -/
theorem rd_turned {F : List CC} (hF : F.length = 4 * C.q) (y : Fin 3 × Col) (s : Sd Q) :
    rd nm (F.map fun c => tu2 y c) s = turned y (rd nm F) s := by
  have h1 : num nm s < F.length := by rw [hF]; exact hC.num_lt s
  show (F.map fun c => tu2 y c).getD (num nm s) (0, 0) = tu2 y (F.getD (num nm s) (0, 0))
  exact (getD_congr (by rw [List.length_map]; exact h1) _ _).trans
    (getD_map (fun c => tu2 y c) F (num nm s) (0, 0))

/-- The value that `Nt.up` makes small. -/
theorem val_eq {M : Net S.nd} {K : Finset Q} {P : Pc} (hP : PcRep S nm M K P)
    (hK : ∃ q, K = S.region q) {F : List CC} (hF : F.length = 4 * C.q)
    (y : List CC × (Fin 3 × Col)) : (P.val F y : ℤ) = val M K (rd nm F) (rd nm y.1) y.2 := by
  unfold Pc.val val
  rw [hP.sum_num P.nodup_T (fun _ => PcRep.lt_of_T) (hP.mem_T hK)]
  push_cast
  rw [hP.cost_eq hK]
  congr 2
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ip1_eq, hP.soft, sg_num, sg_num]
  have h1 : rd nm (F.map fun c => tu2 y.2 c) = turned y.2 (rd nm F) := funext (hC.rd_turned hF y.2)
  rw [h1]

/-- The pasted table. -/
theorem rd_glue {M : Net S.nd} {K : Finset Q} {P : Pc} (hP : PcRep S nm M K P)
    (hK : ∃ q, K = S.region q) (F : List CC) (y : List CC × (Fin 3 × Col)) :
    rd nm (P.glue F y) = paste S K (rd nm y.1) (rd nm F) y.2 := by
  funext s
  show fg ((List.range (4 * P.q)).map _) (num nm s) = _
  rw [fg_map_range _ (hP.num_lt s)]
  have h1 : P.inn (num nm s) = true ↔ S.nd s = K := by
    rw [Pc.inn_iff, num_div, hP.mem, nd_eq_iff hK]
  unfold paste
  by_cases h2 : S.nd s = K
  · rw [ite_eq_left h2, ite_eq_left (h1.2 h2)]; rfl
  · rw [ite_eq_right h2, ite_eq_right fun h3 => h2 (h1.1 h3)]; rfl

/-- **A round up:** from a solution of the next net to one of this net. -/
theorem up_solves {M : Net S.nd} {st : List ℕ × List ℕ} (h : NetRep C nm M st) (hM : NetOk M) (x : Q)
    (hx : S.region x ∈ M.X) (ha : C.top st = some (C.pcs.getD (nm x) 0)) {R : Net S.nd}
    (hR : Nxt M (S.region x) {f | ∃ F ∈ piece (C.pc (C.pcs.getD (nm x) 0) st.2), rd nm F = f} R)
    {F : List CC} (hF : F.length = 4 * C.q) (hs : Solves R (rd nm F)) :
    Solves M (rd nm (C.up st F)) := by
  have hP := hC.pc_rep h x
  have hK : ∃ q, S.region x = S.region q := ⟨x, rfl⟩
  unfold Nt.up
  simp only [ha]
  cases he : ((piece (C.pc (C.pcs.getD (nm x) 0) st.2)).flatMap fun f => turns.map fun x => (f, x)).argmin
      fun y => (C.pc (C.pcs.getD (nm x) 0) st.2).val F y with
  | none =>
    exfalso
    have h1 := List.argmin_eq_none.1 he
    obtain ⟨G, hG⟩ := List.exists_mem_of_ne_nil _ (piece_ne_nil (C.pc (C.pcs.getD (nm x) 0) st.2))
    have h2 : (G, ((0, 0) : Fin 3 × Col)) ∈ ([] : List (List CC × (Fin 3 × Col))) :=
      h1 ▸ List.mem_flatMap.2 ⟨G, hG, List.mem_map.2 ⟨_, mem_turns _, rfl⟩⟩
    exact List.not_mem_nil h2
  | some y =>
    have h1 := List.argmin_mem he
    obtain ⟨G, hG, h2⟩ := List.mem_flatMap.1 h1
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 h2
    dsimp only
    rw [hC.rd_glue hP hK]
    refine net_round_min hM hx hR hs ⟨G, hG, rfl⟩ ?_
    rintro f' ⟨G', hG', rfl⟩ t'
    have h6 : (G', t') ∈ (piece (C.pc (C.pcs.getD (nm x) 0) st.2)).flatMap fun f =>
        turns.map fun x => (f, x) :=
      List.mem_flatMap.2 ⟨G', hG', List.mem_map.2 ⟨t', mem_turns t', rfl⟩⟩
    have h3 := List.le_of_mem_argmin h6 he
    have h4 := hC.val_eq hP hK hF (G, t)
    have h5 := hC.val_eq hP hK hF (G', t')
    rw [← h4, ← h5]
    exact_mod_cast h3

/-! ## All rounds -/

/-- **The loop.**  After at least as many rounds as there are pieces, the net is solved. -/
theorem loop_ok (htree : TreeOk S nm) (hring : RingOk S nm) (hk : S.InC) :
    ∀ (m : ℕ) (M : Net S.nd) (st : List ℕ × List ℕ), NetRep C nm M st → NetOk M → M.X.card ≤ m →
      Solves M (rd nm (ud C.dn C.up (fun _ => List.replicate (4 * C.q) (0, 0)) m st)) := by
  intro m
  induction m with
  | zero => exact fun M st _ _ hm => solves_empty (card_eq_zero.1 (Nat.le_zero.1 hm)) _
  | succ m ih =>
    intro M st h hM hm
    cases ha : C.top st with
    | none => exact solves_empty (hC.top_none h hM ha) _
    | some a =>
      obtain ⟨x, rfl, hx, hcR⟩ := hC.top_some h hM ha
      have hf := piece_fine htree hring (hC.pc_rep h x) hM hcR (kind_of_inC hk ⟨x, rfl⟩)
      obtain ⟨R, hR, h1⟩ := hC.dn_rep h x hf
      have h2 : C.dn st = (st.1.erase (C.pcs.getD (nm x) 0), C.nxt (C.pcs.getD (nm x) 0) st.2) := by
        simp only [Nt.dn, ha]
      rw [ud_succ, h2]
      refine hC.up_solves h hM x hx ha hR ?_ (ih R _ h1 (hR.netOk hM hx hcR) ?_)
      · exact ud_ind (J := fun r : List CC => r.length = 4 * C.q) (fun _ => List.length_replicate)
          (fun a _ h => C.length_up a h) _ _
      · rw [hR.X]
        have h3 : (M.del (S.region x)).X.card < M.X.card :=
          card_lt_card ⟨fun K hK => (mem_del.1 hK).2, fun h4 => (mem_del.1 (h4 hx)).1 rfl⟩
        omega

/-- The state at the start stands for the net of the complex. -/
theorem net_rep : NetRep C nm S.net (C.pcs.dedup, C.soft0) where
  nodup := List.nodup_dedup _
  mem x := by
    refine iff_of_true (List.mem_dedup.2 (getD_mem ?_ 0)) (mem_image_of_mem _ (mem_univ _))
    rw [hC.len_pcs]; exact hC.lt x
  sub a ha := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (List.mem_dedup.1 ha)
    obtain ⟨x, rfl⟩ := hC.surj i (hC.len_pcs ▸ hi)
    exact ⟨x, List.getD_eq_getElem _ _ hi⟩
  len := hC.len_soft0
  lk := hC.soft0

/-- **The colors of `Nt.net` paint all pieces of the complex, with a cost at most the bound.** -/
theorem net_ok (htree : TreeOk S nm) (hring : RingOk S nm) (h1 : S.Connected) (h2 : S.InC)
    (h3 : S.Planar) : Solves S.net (rd nm C.net) := by
  refine hC.loop_ok htree hring h2 _ _ _ hC.net_rep (netOk_net h1 h3) ?_
  -- as many names as pieces
  have h4 := hC.net_rep
  have h5 : S.net.X ⊆ (C.pcs.dedup.toFinset).image fun a =>
      if h : ∃ x, C.pcs.getD (nm x) 0 = a then S.region h.choose else ∅ := by
    intro K hK
    obtain ⟨x, rfl⟩ := mem_reg (netOk_net h1 h3) hK
    refine mem_image.2 ⟨C.pcs.getD (nm x) 0, List.mem_toFinset.2 ((h4.mem x).2 hK), ?_⟩
    have h6 : ∃ y, C.pcs.getD (nm y) 0 = C.pcs.getD (nm x) 0 := ⟨x, rfl⟩
    rw [dite_eq_left h6]
    exact (hC.pcs _ _).1 h6.choose_spec
  exact (card_le_card h5).trans (card_image_le.trans (List.toFinset_card_le _))

end NtRep

end Algorithm.Colr
