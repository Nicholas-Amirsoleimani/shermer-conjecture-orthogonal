module

public import Algorithm.Geo.Defs

/-!
# From the polygons to the guards: the functions are polynomial

Not needed to read the final theorem.  `geo_poly`: if the coloring part `col` is `Poly`, then so is
`geo col`.  The functions without loops are done by the tactic `poly`.  For the five loops (`walk`,
`comp`, `cstep`, `cutL`, `modelL`) the size of the state is bounded here, for every input, also for tables
that belong to no polygons.  In the last three a step copies entries of the state into the state, so the
invariants bound the numbers in the lists and the lengths of the lists, not only the size.

Everything except `geo_poly` stands in the namespace `Algorithm.Geo.PolyGeo`.
-/

@[expose] public section

namespace Algorithm.Geo
namespace PolyGeo

/-! ## A. Tables and direction -/

@[fun_prop] theorem poly_rankT : Poly rankT := by poly [rankT]

@[fun_prop] theorem poly_nxtL : Poly nxtL := by poly [nxtL, blk]

@[fun_prop] theorem poly_prvL : Poly prvL := by poly [prvL, blk]

@[fun_prop] theorem poly_wallsL : Poly fun p : List ℕ × List ℕ => wallsL p.1 p.2 := by poly [wallsL]

@[fun_prop]
theorem poly_under : Poly fun p : List ℕ × List ℕ × List ℕ × ℕ × ℕ =>
    under p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by poly [under]

@[fun_prop]
theorem poly_lft : Poly fun p : List ℕ × List ℕ × List ℕ × List ℕ × ℕ =>
    lft p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by poly [lft]

@[fun_prop]
theorem poly_room : Poly fun p : List ℕ × List ℕ × List ℕ => room p.1 p.2.1 p.2.2 := by poly [room]

/-! ## Lists of bounded numbers -/

/-- All numbers in `l` are at most `B`. -/
def Le (B : ℕ) (l : List ℕ) : Prop := ∀ a ∈ l, a ≤ B

/-- All four numbers of the quad are at most `B`. -/
def QLe (B : ℕ) (e : Quad) : Prop := e.1 ≤ B ∧ e.2.1 ≤ B ∧ e.2.2.1 ≤ B ∧ e.2.2.2 ≤ B

section Small
variable {B B' L : ℕ} {l l' : List ℕ}

theorem Le.entry (h : Le B l) (i : ℕ) : gt l i ≤ B := gt_le h i

theorem Le.set (h : Le B l) {x : ℕ} (hx : x ≤ B) (i : ℕ) : Le B (l.set i x) := fun a ha => by
  rcases List.mem_or_eq_of_mem_set ha with h' | rfl
  · exact h a h'
  · exact hx

theorem Le.append (h : Le B l) (h' : Le B l') : Le B (l ++ l') := fun a ha =>
  (List.mem_append.1 ha).elim (h a) (h' a)

theorem Le.mono (h : Le B l) (hB : B ≤ B') : Le B' l := fun a ha => (h a ha).trans hB

theorem Le.sublist (h : Le B l) (h' : l'.Sublist l) : Le B l' := fun a ha => h a (h'.subset ha)

theorem le_size (l : List ℕ) : Le (size l) l := fun _ ha => (lt_size_of_mem ha).le

theorem gt_le_size (l : List ℕ) (i : ℕ) : gt l i ≤ size l := (le_size l).entry i

theorem size_quad_le {e : Quad} (h : QLe B e) : size e ≤ 4 * B + 7 := by
  obtain ⟨a, b, c, d⟩ := e
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [size_pair, size_nat] at *
  omega

theorem qle_size (e : Quad) : QLe (size e) e := by
  obtain ⟨a, b, c, d⟩ := e
  simp only [QLe, size_pair, size_nat]
  omega

theorem QLe.mono {e : Quad} (h : QLe B e) (hB : B ≤ B') : QLe B' e :=
  ⟨h.1.trans hB, h.2.1.trans hB, h.2.2.1.trans hB, h.2.2.2.trans hB⟩

end Small

/-! ## C. The cutting -/

@[fun_prop]
theorem poly_walk : Poly fun p : Rm × ℕ × List ℕ × ℕ => walk p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold walk
  refine Poly.snd (.iterate_grow' (fun p => 3 * (size p.2.2.1 + 1)) fun p s => ?_)
  have h1 := gt_le_size p.2.2.1 s.1
  have h2 := size_append s.2 [gt p.2.2.1 s.1]
  split_ifs
  · simp only [size_pair, size_prod s, size_nat, size_cons, size_nil] at *
    omega
  · omega

@[fun_prop]
theorem poly_fits : Poly fun p : Rm × ℕ × List ℕ × ℕ × ℕ =>
    fits p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by poly [fits]

@[fun_prop]
theorem poly_chain : Poly fun p : Rm × ℕ × List ℕ × ℕ => chain p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  poly [chain]

@[fun_prop] theorem poly_topIdx : Poly fun p : List ℕ × List ℕ => topIdx p.1 p.2 := by poly [topIdx]

@[fun_prop] theorem poly_cstep : Poly fun p : Rm × Cst => cstep p.1 p.2 := by poly [cstep]

/-- A state of the inner loop with a table of the length `N`, at most `K` quads and at most `T` ceilings, each
with at most `L` walls, all numbers at most `B`. -/
structure CInv (B N L K T : ℕ) (s : Cst) : Prop where
  len : s.1.length = N
  ent : Le B s.1
  acl : s.2.1.length ≤ K
  acc : ∀ e ∈ s.2.1, QLe B e
  tsl : s.2.2.length ≤ T
  ts : ∀ p ∈ s.2.2, p.1 ≤ B ∧ Le B p.2 ∧ p.2.length ≤ L

section Cut
variable {B N L K T : ℕ} {R : Rm}

theorem CInv.step {s : Cst} (h : CInv B N L K T s) : CInv B N L (K + 1) (T + 1) (cstep R s) := by
  obtain ⟨SL, acc, ts⟩ := s
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6
  cases ts with
  | nil => exact ⟨h1, h2, h3.trans (Nat.le_succ _), h4, by simp [cstep], by simp [cstep]⟩
  | cons p ts =>
    obtain ⟨E, l⟩ := p
    obtain ⟨hE, hl, hL⟩ := h6 (E, l) (by simp)
    dsimp only at hE hl hL
    have h6' : ∀ p ∈ ts, p.1 ≤ B ∧ Le B p.2 ∧ p.2.length ≤ L := fun p hp => h6 p (by simp [hp])
    rw [List.length_cons] at h5
    have h0 : CInv B N L (K + 1) (T + 1) (SL, acc, ts) :=
      ⟨h1, h2, h3.trans (Nat.le_succ _), h4, by dsimp only; omega, h6'⟩
    simp only [cstep]
    split_ifs
    · split
      · exact h0
      · rename_i j _
        refine ⟨by simp [h1], (h2.set (h2.entry _) _).set (h2.entry _) _, by simpa using h3, ?_,
          by simp only [List.length_cons]; omega, ?_⟩
        · intro e he
          rcases List.mem_append.1 he with he | he
          · exact h4 e he
          · rw [List.mem_singleton.1 he]
            exact ⟨hl.entry _, h2.entry _, hE, h2.entry _⟩
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨hl.entry _, hl.sublist (List.take_sublist _ _),
              (List.take_sublist _ _).length_le.trans hL⟩
          rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨hE, hl.sublist (List.drop_sublist _ _),
              (List.drop_sublist _ _).length_le.trans hL⟩
          · exact h6' p hp
    · exact h0

theorem CInv.iterate {s : Cst} (h : CInv B N L K T s) (i : ℕ) :
    CInv B N L (K + i) (T + i) ((cstep R)^[i] s) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.step

theorem CInv.mono {s : Cst} (h : CInv B N L K T s) {K' T' : ℕ} (hK : K ≤ K') (hT : T ≤ T') :
    CInv B N L K' T' s := ⟨h.len, h.ent, h.acl.trans hK, h.acc, h.tsl.trans hT, h.ts⟩

theorem CInv.size_le {s : Cst} (h : CInv B N L K T s) :
    size s ≤ ((B + 2) * N + 1) + (K * (4 * B + 7 + 1) + 1) +
      (T * (B + ((B + 2) * L + 1) + 2 + 1) + 1) + 2 := by
  have h1 := size_nat_list_le h.ent h.len.le
  have h2 := size_list_le' (fun e he => size_quad_le (h.acc e he)) h.acl
  have h3 := size_list_le' (l := s.2.2) (K := B + ((B + 2) * L + 1) + 2) (fun p hp => by
    obtain ⟨a, b, c⟩ := h.ts p hp
    have := size_nat_list_le b c
    rw [size_prod, size_nat]
    omega) h.tsl
  rw [size_prod, size_prod s.2]
  omega

/-- Every state is small in this sense. -/
theorem cinv_size (s : Cst) : CInv (size s) s.1.length (size s) s.2.1.length s.2.2.length s := by
  have h0 : size s = size s.1 + (size s.2.1 + size s.2.2 + 1) + 1 := rfl
  refine ⟨rfl, (le_size _).mono (by omega), le_rfl, fun e he => (qle_size e).mono ?_, le_rfl,
    fun p hp => ?_⟩
  · have := size_le_of_mem he
    omega
  · have h1 := size_le_of_mem hp
    have h2 := length_lt_size p.2
    rw [size_prod p, size_nat] at h1
    exact ⟨by omega, (le_size _).mono (by omega), by omega⟩

/-- The inner loop as a function. -/
def cuts (R : Rm) (s : Cst) : Cst := (cstep R)^[2 * R.n] s

@[fun_prop]
theorem poly_cuts : Poly fun p : Rm × Cst => cuts p.1 p.2 := by
  unfold cuts
  exact .iterate' (fun p => ((size p.2 + 2) * p.2.1.length + 1) +
      ((p.2.2.1.length + 2 * p.1.n) * (4 * size p.2 + 7 + 1) + 1) +
      ((p.2.2.2.length + 2 * p.1.n) * (size p.2 + ((size p.2 + 2) * size p.2 + 1) + 2 + 1) + 1) + 2)
    fun p i hi => (((cinv_size p.2).iterate i).mono (by omega) (by omega)).size_le

theorem sweep1_eq (R : Rm) (st : List ℕ × List Quad) (i : ℕ) : sweep1 R st i =
    match R.Ws.find? fun k => gt R.KY k = i with
    | none => st
    | some E =>
      if gt R.KX (gt st.1 E) < gt R.KX E then
        ((cuts R (st.1, st.2, [(E, chain R i st.1 E)])).1,
          (cuts R (st.1, st.2, [(E, chain R i st.1 E)])).2.1)
      else st := rfl

@[fun_prop]
theorem poly_sweep1 : Poly fun p : Rm × (List ℕ × List Quad) × ℕ => sweep1 p.1 p.2.1 p.2.2 := by
  simp only [sweep1_eq]
  poly

/-- A chain is short, and its numbers come from the table. -/
theorem walk_le {SL : List ℕ} (h : Le B SL) (i : ℕ) {H : ℕ} (hH : H ≤ B) :
    Le B (walk R i SL H) ∧ (walk R i SL H).length ≤ R.n + 1 := by
  have key : ∀ m, let s := (fun s : ℕ × List ℕ =>
      if gt R.KY s.1 < i then (gt SL s.1, s.2 ++ [gt SL s.1]) else s)^[m] (H, [H])
      Le B s.2 ∧ s.2.length ≤ m + 1 := by
    intro m
    induction m with
    | zero => exact ⟨fun a ha => by rw [List.mem_singleton.1 ha]; exact hH, by simp⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      dsimp only at ih ⊢
      split_ifs
      · refine ⟨ih.1.append fun a ha => ?_, by simpa using ih.2⟩
        rw [List.mem_singleton.1 ha]; exact h.entry _
      · exact ⟨ih.1, ih.2.trans (Nat.le_succ _)⟩
  exact key R.n

theorem chain_le {SL : List ℕ} (h : Le B SL) (hW : Le B R.Ws) (i E : ℕ) :
    Le B (chain R i SL E) ∧ (chain R i SL E).length ≤ R.n + 1 := by
  unfold chain
  cases e : R.Ws.find? fun H => fits R i SL E H with
  | none => exact ⟨fun a ha => by simp at ha, by simp⟩
  | some H => exact walk_le h i (hW H (List.mem_of_find?_eq_some e))

/-- A state of the outer loop with a table of the length `N` and at most `K` quads, all numbers at most
`B`. -/
structure SInv (B N K : ℕ) (s : List ℕ × List Quad) : Prop where
  len : s.1.length = N
  ent : Le B s.1
  acl : s.2.length ≤ K
  acc : ∀ e ∈ s.2, QLe B e

theorem SInv.mono {s : List ℕ × List Quad} (h : SInv B N K s) {K' : ℕ} (hK : K ≤ K') : SInv B N K' s :=
  ⟨h.len, h.ent, h.acl.trans hK, h.acc⟩

theorem SInv.size_le {s : List ℕ × List Quad} (h : SInv B N K s) :
    size s ≤ ((B + 2) * N + 1) + (K * (4 * B + 7 + 1) + 1) + 1 := by
  have h1 := size_nat_list_le h.ent h.len.le
  have h2 := size_list_le' (fun e he => size_quad_le (h.acc e he)) h.acl
  rw [size_prod]
  omega

theorem SInv.step {s : List ℕ × List Quad} (h : SInv B N K s) (hW : Le B R.Ws) (i : ℕ) :
    SInv B N (K + 2 * R.n) (sweep1 R s i) := by
  have h0 := h.mono (Nat.le_add_right K (2 * R.n))
  rw [sweep1_eq]
  split
  · exact h0
  · rename_i E e
    split_ifs
    · have hc := chain_le h.ent hW i E
      have h1 : CInv B N (R.n + 1) K 1 (s.1, s.2, [(E, chain R i s.1 E)]) :=
        ⟨h.len, h.ent, h.acl, h.acc, le_rfl, fun p hp => by
          rw [List.mem_singleton.1 hp]
          exact ⟨hW E (List.mem_of_find?_eq_some e), hc⟩⟩
      have h2 := h1.iterate (R := R) (2 * R.n)
      exact ⟨h2.len, h2.ent, h2.acl, h2.acc⟩
    · exact h0

theorem SInv.foldl (hW : Le B R.Ws) (l : List ℕ) : ∀ {K : ℕ} {s : List ℕ × List Quad}, SInv B N K s →
    SInv B N (K + 2 * R.n * l.length) (l.foldl (sweep1 R) s) := by
  induction l with
  | nil => exact fun h => h
  | cons i l ih =>
    intro K s h
    refine (ih (h.step hW i)).mono (le_of_eq ?_)
    rw [List.length_cons]; ring

end Cut

@[fun_prop]
theorem poly_cutL : Poly cutL := by
  unfold cutL
  refine Poly.snd (.foldl' (fun R => ((size R + 2) * R.SG.length + 1) +
    ((0 + 2 * R.n * ((R.n + 1) * (R.n + 1))) * (4 * size R + 7 + 1) + 1) + 1) fun R l hl => ?_)
  have e : size R = size R.n + (size R.Ws + (size R.SG + (size R.SI + (size R.BL + (size R.WH +
    (size R.KX + size R.KY + 1) + 1) + 1) + 1) + 1) + 1) + 1 := rfl
  have h1 : Le (size R) R.Ws := (le_size _).mono (by omega)
  have h0 : Le (size R) R.SG := (le_size _).mono (by omega)
  have h2 : SInv (size R) R.SG.length 0 (R.SG, []) := ⟨rfl, h0, le_rfl, fun e he => by simp at he⟩
  have h3 := hl.length_le
  rw [List.length_range] at h3
  exact ((h2.foldl h1 l).mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ h3) _)).size_le

/-! ## D. The complex -/

@[fun_prop] theorem poly_mstep : Poly fun p : Quad × Mst => mstep p.1 p.2 := by poly [mstep]

/-- A complex of `q` quads whose tables have the right lengths and small entries. -/
structure MInv (n B q : ℕ) (m : Mst) : Prop where
  q_eq : m.q = q
  ul : m.U.length = n
  u : Le (4 * q) m.U
  gl : m.Gl.length = 4 * q
  g : Le (4 * q) m.Gl
  cl : m.CW.length = 4 * q
  c : Le B m.CW

section Model
variable {n B q : ℕ}

theorem MInv.step {m : Mst} (h : MInv n B q m) {e : Quad} (he : QLe B e) :
    MInv n B (q + 1) (mstep e m) := by
  obtain ⟨q, U, Gl, CW⟩ := m
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  dsimp only at h0 h1 h2 h3 h4 h5 h6
  subst h0
  have h2' : Le (4 * (q + 1)) U := h2.mono (by omega)
  have hu : ∀ i, gt U i ≤ 4 * (q + 1) := h2'.entry
  have hg : Le (4 * (q + 1)) (Gl ++ [0, gt U e.2.2.1, 0, gt U e.1]) := by
    refine (h4.mono (by omega)).append fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    exacts [Nat.zero_le _, hu _, Nat.zero_le _, hu _]
  have a1 : 4 * q + 1 ≤ 4 * (q + 1) := by omega
  have a3 : 4 * q + 3 ≤ 4 * (q + 1) := by omega
  refine ⟨rfl, by simp [mstep, h1], (h2'.set a1 _).set a3 _, ?_, ?_, ?_, ?_⟩
  · simp only [mstep]
    split_ifs <;> simp only [List.length_set, List.length_append, h3, List.length_cons,
      List.length_nil] <;> omega
  · simp only [mstep]
    split_ifs
    · exact hg
    · exact hg.set (by omega) _
    · exact hg.set (by omega) _
    · exact (hg.set (by omega) _).set (by omega) _
  · simp only [mstep, List.length_append, h5, List.length_cons, List.length_nil]
    omega
  · refine h6.append fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    obtain ⟨e1, e2, e3, e4⟩ := he
    rcases ha with rfl | rfl | rfl | rfl <;> assumption

theorem minv_modelL (n : ℕ) {S : List Quad} (h : ∀ e ∈ S, QLe B e) :
    MInv n B S.length (modelL n S) := by
  induction S with
  | nil =>
    refine ⟨rfl, by simp [modelL], fun a ha => ?_, rfl, fun a ha => by simp [modelL] at ha, rfl,
      fun a ha => by simp [modelL] at ha⟩
    rw [List.eq_of_mem_replicate ha]
    exact Nat.zero_le _
  | cons e S ih => exact (ih fun e he => h e (by simp [he])).step (h e (by simp))

theorem MInv.size_le {m : Mst} (h : MInv n B q m) : size m ≤ (q + 1) + ((4 * q + 2) * n + 1) +
    ((4 * q + 2) * (4 * q) + 1) + ((B + 2) * (4 * q) + 1) + 3 := by
  have h1 := size_nat_list_le h.u h.ul.le
  have h2 := size_nat_list_le h.g h.gl.le
  have h3 := size_nat_list_le h.c h.cl.le
  have e : size m = size m.q + (size m.U + (size m.Gl + size m.CW + 1) + 1) + 1 := rfl
  rw [e, size_nat, h.q_eq]
  omega

end Model

@[fun_prop]
theorem poly_modelL : Poly fun p : ℕ × List Quad => modelL p.1 p.2 := by
  unfold modelL
  refine .foldr' (fun p => (p.2.length + 1) + ((4 * p.2.length + 2) * p.1 + 1) +
    ((4 * p.2.length + 2) * (4 * p.2.length) + 1) + ((size p.2 + 2) * (4 * p.2.length) + 1) + 3)
    fun p S hS => ?_
  have h1 : ∀ e ∈ S, QLe (size p.2) e := fun e he =>
    (qle_size e).mono (size_le_of_mem (hS.subset he))
  have h2 := hS.length_le
  refine (minv_modelL p.1 h1).size_le.trans ?_
  gcongr

/-! ## E. Connected parts -/

@[fun_prop] theorem poly_adj : Poly fun p : List ℕ × ℕ × ℕ => adj p.1 p.2.1 p.2.2 := by poly [adj]

@[fun_prop]
theorem poly_grow : Poly fun p : ℕ × List ℕ × List ℕ => grow p.1 p.2.1 p.2.2 := by poly [grow]

/-- The table of the quads that are reached from `x`. -/
def reached (q : ℕ) (Gl : List ℕ) (x : ℕ) : List ℕ :=
  (grow q Gl)^[q] ((List.range q).map fun b => if b = x then 1 else 0)

@[fun_prop]
theorem poly_reached : Poly fun p : ℕ × List ℕ × ℕ => reached p.1 p.2.1 p.2.2 := by
  unfold reached
  refine .iterate_inv' (fun p _ M => Le 1 M ∧ M.length ≤ p.1) (fun p => (1 + 2) * p.1 + 1)
    (fun p => ⟨fun a ha => ?_, by simp⟩) (fun p i M _ _ => ⟨fun a ha => ?_, by simp [grow]⟩)
    fun p i M _ h => size_nat_list_le h.1 h.2
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    split_ifs <;> simp
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    split_ifs <;> simp

theorem comp_eq (q : ℕ) (Gl : List ℕ) (x : ℕ) :
    comp q Gl x = (List.range q).filter fun b => gt (reached q Gl x) b = 1 := rfl

@[fun_prop]
theorem poly_comp : Poly fun p : ℕ × List ℕ × ℕ => comp p.1 p.2.1 p.2.2 := by
  simp only [comp_eq]
  poly

@[fun_prop] theorem poly_place : Poly fun p : List ℕ × ℕ => place p.1 p.2 := by poly [place]

@[fun_prop] theorem poly_sub : Poly fun p : List ℕ × List ℕ => sub p.1 p.2 := by poly [sub]

@[fun_prop]
theorem poly_colorAll {col : ℕ → List ℕ → List (ℕ × ℕ)}
    (hp : Poly fun x : ℕ × List ℕ => col x.1 x.2) :
    Poly fun p : ℕ × List ℕ => colorAll col p.1 p.2 := by poly [colorAll]

/-! ## F. Guards -/

@[fun_prop]
theorem poly_cn : Poly fun p : List ℕ × List ℕ × List ℕ × ℕ => cn p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  poly [cn]

@[fun_prop] theorem poly_nxs : Poly nxs := by poly [nxs]

@[fun_prop]
theorem poly_cls : Poly fun p : Rm × List ℕ × List (ℕ × ℕ) × ℕ =>
    cls p.1 p.2.1 p.2.2.1 p.2.2.2 := by poly [cls]

theorem poly_shortest {α : Type} [Enc α] {C : α → ℕ → List ℕ} (h : Poly fun p : α × ℕ => C p.1 p.2) :
    Poly fun a => shortest (C a) := by
  unfold shortest
  refine .foldl_inv' (fun a s => size s ≤ size (C a 0) + size (C a 1) + size (C a 2) + size (C a 3))
    (fun a => size (C a 0) + size (C a 1) + size (C a 2) + size (C a 3)) (fun a => by omega)
    (fun a s x hx hs => ?_) fun a s h => h
  have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by have := List.mem_range.1 hx; omega
  split_ifs
  · rcases this with rfl | rfl | rfl | rfl <;> omega
  · exact hs

end PolyGeo

open PolyGeo in
/-- **The function `geo col` is polynomial**, if `col` is. -/
theorem geo_poly {col : ℕ → List ℕ → List (ℕ × ℕ)} (hp : Poly fun x : ℕ × List ℕ => col x.1 x.2) :
    Poly (geo col) := by
  have h1 : Poly fun i : Input => room i.1 (rankT i.2.1) (rankT i.2.2) := by poly
  have h2 : Poly fun i : Input => modelL (room i.1 (rankT i.2.1) (rankT i.2.2)).n
      (cutL (room i.1 (rankT i.2.1) (rankT i.2.2))) := by poly
  have h3 := poly_colorAll hp
  unfold geo
  exact poly_shortest (by poly)

end Algorithm.Geo
