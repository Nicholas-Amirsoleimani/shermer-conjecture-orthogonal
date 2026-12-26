module

public import Algorithm.Colr.Greedy
public import Algorithm.Colr.Solve
public import Algorithm.Colr.Pot
public import Algorithm.Colr.Rep
public import Algorithm.Colr.Flip
public import Algorithm.Colr.Systems

/-!
# A piece with one cycle: some candidate of `ringC` is an answer

`RingTab R nm P blk`: the lists of the piece `P` are the tables of the ring region `R`.  At level `i` (the
region cut at the side `a i`) the lists of section 9 of `Defs.lean` name the tracks `(R.L i).tr s` by the
numbers `vt R nm P i`, and `lD`, `lA`, `lAP`, `lH`, `lD4` are named copies of `R.D`, `(R.L i).Adj`, `R.AdjP`,
`R.Hh`, `R.D4` (`Nm`).

The proof follows only the triple of sides that `exists_ring` gives (`mem_triples`).  Every coloring of the
tracks is closed by `shut` (`mem_shut_of`), so `close_loop`, `close_level`, `close_common` of `RingDone` give
a member of `shut` that is `Fit`.  The stages: `stage0` (the ring track comes back), `stageA` (arm and rest of
the core), `stageB` (`msolve`), `stageC` (the common coloring).  At the end the numbers of the blocks are
exchanged for the blocks of the net, and `Fit` for the answer `E1` (`ring_ok`).
-/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace Algorithm.Colr
open RightAngle
open RightAngle.Body (Trk)
open Algorithm.Geo (nxs)

namespace RingC

variable {Q : Type} [Fintype Q] {nm : Q → ℕ}

section Names
variable {V ι β : Type*} {O : Occ V ι β} {Adj : V → V → Prop} {T0 : Finset V} {D : Oc}
  {A : List (ℕ × ℕ)} {v : V → ℕ} {n : ι → ℕ} {bn : β → ℕ}

/-- A part of a list of names (`Rl.filter` for any way to decide). -/
theorem rl_filter {Z : List ℕ} {Zs : Finset V} (h : Rl v Z Zs) (p : ℕ → Bool) (p' : V → Prop)
    [DecidablePred p'] (hp : ∀ t ∈ Zs, (p (v t) = true ↔ p' t)) : Rl v (Z.filter p) (Zs.filter p') := by
  convert h.filter hp

/-- `fill_ok` without forbidden colors. -/
theorem fill0 (N : Nm O Adj T0 D A v n bn)
    (hs : ∀ t u, Adj t u → Adj u t) (hi : ∀ t, ¬ Adj t t) {k : List Kd} {keep Z : List ℕ} {phi0 : List Col}
    {Ks Zs : Finset V} (hKZ : Ks ⊆ Zs) (hZ : Zs ⊆ T0) (h1 : Rl v keep Ks) (h2 : Rl v Z Zs)
    (hl : ∀ t ∈ T0, v t < phi0.length) (h0 : O.GoodOn Adj (KK k bn) Ks fun t => clr phi0 (v t))
    (hk : ∀ Y, Ks ⊆ Y → Y ⊆ Zs → Y ≠ Ks → ∃ t ∈ Y, t ∉ Ks ∧
      (Y.filter (Adj t)).card + (O.rel (KK k bn) Y t).card ≤ 2) :
    O.GoodOn Adj (KK k bn) Zs (fun t => clr (fill A D k [] keep phi0 Z) (v t)) ∧
      ∀ t ∈ Ks, clr (fill A D k [] keep phi0 Z) (v t) = clr phi0 (v t) := by
  obtain ⟨a, b, _⟩ := N.fill_ok (F := []) hs hi hKZ hZ h1 h2 hl h0 (by simpa using hk)
  exact ⟨a, b⟩

end Names

/-! ## The tables of a ring region -/

/-- The lists of `P` are the tables of the ring region `R`; `blk` = the names of the blocks. -/
structure RingTab (R : RightAngle.Ring Q) (nm : Q → ℕ) (P : Pc) (blk : Sd Q → ℕ) : Prop where
  inj : Function.Injective nm
  lt : ∀ s, num nm s < 4 * P.q
  surj : ∀ a < 4 * P.q, ∃ s, num nm s = a
  nodup : P.K.Nodup
  memK : ∀ y, y ∈ P.K ↔ ∃ x ∈ R.B.K, nm x = y
  lk : ∀ s, P.lkK.getD (num nm s) (num nm s) = num nm (R.B.lk s)
  ex : ∀ s, num nm s ∈ P.ex ↔ s ∈ R.ex
  bk : ∀ s, P.bk.getD (num nm s) 0 = blk s
  le : ∀ s, blk s ≤ 4 * P.q
  arm : ∀ i s, s ∈ R.arm i ↔ s = (R.a i).nx ∨ s = op (R.a i).nx ∨ (R.B.lk (R.a i).nx ≠ (R.a i).nx ∧
    Relation.EqvGen (R.B.StepOff (R.a i).1) (R.B.lk (R.a i).nx).1 s.1)

/-- The number of a track of level `i`. -/
def vt (R : RightAngle.Ring Q) (nm : Q → ℕ) (P : Pc) (i : Fin 3) (t : Trk Q) : ℕ :=
  if h : ∃ s, (R.L i).tr s = t then (ltr P (num nm (R.a i))).getD (num nm h.choose) 0 else 0

/-- The colors of the corners at the cut `j`, for the colors `phi` of the tracks of level `i`. -/
def wt (R : RightAngle.Ring Q) (nm : Q → ℕ) (P : Pc) (i j : Fin 3) (phi : List Col) (s : Sd Q) :
    Col := clr (potL P.q P.K (cutN P.lkK (num nm (R.a j)))
      (axes (4 * P.q) (ltr P (num nm (R.a i))) phi)) (num nm s)

/-- `U` is the set of tracks with the names `lU`. -/
structure Core (R : RightAngle.Ring Q) (nm : Q → ℕ) (P : Pc) (blk : Sd Q → ℕ)
    (i : Fin 3) (U : Finset (Trk Q)) : Prop where
  sub : U ⊆ (R.L i).tks R.all
  rl : Rl (vt R nm P i) (lU P (num nm (R.a i))) U
  k3 : ∀ t ∈ U, 3 ≤ (U.filter (R.AdjP i t)).card + ((R.D blk i).rel (R.kd blk i) U t).card
  k2 : ∀ Y, U ⊆ Y → Y ⊆ (R.L i).tks R.all → Y ≠ U → ∃ t ∈ Y, t ∉ U ∧
    (Y.filter (R.AdjP i t)).card + ((R.D blk i).rel (R.kd blk i) Y t).card ≤ 2

/-- The names of the blocks of `D4`. -/
def bn4 : Option ℕ → ℕ
  | none => 0
  | some b => b + 1

namespace RingTab
variable {R : RightAngle.Ring Q} {P : Pc} {blk : Sd Q → ℕ} (T : RingTab R nm P blk)
include T

theorem num_eq {s t : Sd Q} : num nm s = num nm t ↔ s = t := (num_inj T.inj).eq_iff

theorem lkd (s : Sd Q) (d : ℕ) : P.lkK.getD (num nm s) d = num nm (R.B.lk s) :=
  (getD_congr (by simpa using T.lt s) _ _).trans (T.lk s)

theorem mem_Sd (s : Sd Q) : num nm s ∈ P.Sd ↔ s.1 ∈ R.B.K := by
  rw [Pc.mem_Sd, num_div, T.memK]
  constructor
  · rintro ⟨_, x, hx, h⟩; rwa [← T.inj h]
  · exact fun h => ⟨T.lt s, s.1, h, rfl⟩

theorem of_Sd {y : ℕ} (h : y ∈ P.Sd) : ∃ s : Sd Q, num nm s = y ∧ s.1 ∈ R.B.K := by
  obtain ⟨s, rfl⟩ := T.surj y (Pc.mem_Sd.1 h).1
  exact ⟨s, rfl, (T.mem_Sd s).1 h⟩

theorem cut_lk (i : Fin 3) (s : Sd Q) (d : ℕ) :
    (cutN P.lkK (num nm (R.a i))).getD (num nm s) d = num nm ((R.L i).lk s) := by
  rw [getD_cutN (by simpa using T.lt s), T.lkd, T.lkd, Ring.L_lk]
  simp only [T.num_eq]
  split_ifs <;> rfl

theorem ltr_iff (i : Fin 3) (s t : Sd Q) : (ltr P (num nm (R.a i))).getD (num nm s) 0 =
    (ltr P (num nm (R.a i))).getD (num nm t) 0 ↔ (R.L i).tr s = (R.L i).tr t :=
  tracks_iff T.inj T.lt T.surj (fun s => T.cut_lk i s _) s t

theorem vt_tr (i : Fin 3) (s : Sd Q) :
    vt R nm P i ((R.L i).tr s) = (ltr P (num nm (R.a i))).getD (num nm s) 0 := by
  have h1 : ∃ s', (R.L i).tr s' = (R.L i).tr s := ⟨s, rfl⟩
  have h2 : vt R nm P i ((R.L i).tr s) = (ltr P (num nm (R.a i))).getD (num nm h1.choose) 0 :=
    dite_eq_left h1
  rw [h2, T.ltr_iff]; exact h1.choose_spec

theorem vt_eq (i : Fin 3) (s t : Sd Q) :
    vt R nm P i ((R.L i).tr s) = vt R nm P i ((R.L i).tr t) ↔ (R.L i).tr s = (R.L i).tr t := by
  rw [T.vt_tr, T.vt_tr, T.ltr_iff]

theorem qlt (x : Q) : nm x < P.q := by
  have h : 4 * nm x + 0 < 4 * P.q := T.lt (x, 0)
  omega

theorem pos : 0 < 4 * P.q := (Nat.zero_le _).trans_lt (T.lt (R.a 0))

theorem vt_lt (i : Fin 3) (t : Trk Q) : vt R nm P i t < 4 * P.q := by
  unfold vt
  split_ifs
  · exact classes_lt T.pos _ _
  · exact T.pos

theorem vt_inj (i : Fin 3) : ∀ t ∈ (R.L i).tks R.all, ∀ u ∈ (R.L i).tks R.all,
    vt R nm P i t = vt R nm P i u → t = u := by
  intro t ht u hu h
  obtain ⟨s, _, rfl⟩ := mem_image.1 ht
  obtain ⟨s', _, rfl⟩ := mem_image.1 hu
  exact (T.vt_eq i s s').1 h

theorem mem_all (s : Sd Q) : s ∈ R.all ↔ s.1 ∈ R.B.K := by simp [Ring.all]

/-- The list of all tracks. -/
theorem rl_lT (i : Fin 3) : Rl (vt R nm P i) (lT P (num nm (R.a i))) ((R.L i).tks R.all) := by
  refine ⟨nodup_lT _ _, fun x => ?_⟩
  unfold lT
  rw [List.mem_dedup, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, rfl, hs⟩ := T.of_Sd hy
    exact ⟨_, mem_image_of_mem _ ((T.mem_all s).2 hs), T.vt_tr i s⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
    exact ⟨_, (T.mem_Sd s).2 ((T.mem_all s).1 hs), (T.vt_tr i s).symm⟩

theorem mem_lA (i : Fin 3) {t u : Trk Q} (ht : t ∈ (R.L i).tks R.all) (hu : u ∈ (R.L i).tks R.all) :
    (vt R nm P i t, vt R nm P i u) ∈ lA P (num nm (R.a i)) ↔ (R.L i).Adj t u := by
  obtain ⟨s, _, rfl⟩ := mem_image.1 ht
  obtain ⟨s', _, rfl⟩ := mem_image.1 hu
  unfold lA
  rw [mem_prsN]
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    obtain ⟨r, rfl, hr⟩ := T.of_Sd hy
    rw [← num_nx] at h2
    rw [← T.vt_tr, T.vt_eq] at h1 h2
    exact ⟨r, hr, h1, h2⟩
  · rintro ⟨r, hr, h1, h2⟩
    exact ⟨num nm r, (T.mem_Sd r).2 hr, by rw [← h1, T.vt_tr], by rw [← h2, T.vt_tr, num_nx]⟩

theorem c1_eq (i : Fin 3) : lc1 P (num nm (R.a i)) = vt R nm P i (R.c1 i) := (T.vt_tr i _).symm
theorem c2_eq (i : Fin 3) : lc2 P (num nm (R.a i)) = vt R nm P i (R.c2 i) := by
  unfold lc2 Ring.c2; rw [T.lkd, T.vt_tr]
theorem rr_eq (i : Fin 3) : lrr P (num nm (R.a i)) = vt R nm P i (R.rr i) := by
  unfold lrr Ring.rr; rw [T.vt_tr, num_nx]

theorem a_all (i : Fin 3) : R.a i ∈ R.all := (T.mem_all _).2 (Ring.a_K i)
theorem c1_mem (i : Fin 3) : R.c1 i ∈ (R.L i).tks R.all := mem_image_of_mem _ (T.a_all i)
theorem c2_mem (i : Fin 3) : R.c2 i ∈ (R.L i).tks R.all :=
  mem_image_of_mem _ ((T.mem_all _).2 (R.B.lk_K (Ring.a_K i)))
theorem rr_mem (i : Fin 3) : R.rr i ∈ (R.L i).tks R.all :=
  mem_image_of_mem _ ((T.mem_all (R.a i).nx).2 (Ring.a_K i))

theorem vt_iff (i : Fin 3) {t u : Trk Q} (ht : t ∈ (R.L i).tks R.all) (hu : u ∈ (R.L i).tks R.all) :
    vt R nm P i t = vt R nm P i u ↔ t = u := ⟨T.vt_inj i t ht u hu, fun h => h ▸ rfl⟩

/-- The entries at level `i` with the crossings. -/
theorem nmA (i : Fin 3) : Nm (R.D blk i) (R.L i).Adj ((R.L i).tks R.all) (lD P (num nm (R.a i)))
    (lA P (num nm (R.a i))) (vt R nm P i) (num nm) id where
  nd := P.nodup_ex
  E x := by
    show x ∈ P.ex ↔ ∃ e ∈ R.ex, num nm e = x
    constructor
    · intro h
      obtain ⟨s, rfl⟩ := T.surj x (Pc.mem_Sd.1 (Pc.mem_ex.1 h).1).1
      exact ⟨s, (T.ex s).1 h, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact (T.ex s).2 hs
  lt e _ := by
    show num nm e < (ltr P (num nm (R.a i))).length ∧ num nm e < P.bk.length
    simp [T.lt e]
  tr e _ := (T.vt_tr i e).symm
  blk e _ := T.bk e
  mem e he := mem_image_of_mem _ ((T.mem_all e).2 (R.hex e he).2)
  n_inj _ _ _ _ h := T.num_eq.1 h
  v_inj := T.vt_inj i
  bn_inj := Function.injective_id
  adj _ ht _ hu := T.mem_lA i ht hu

theorem mem_lH (i : Fin 3) {t u : Trk Q} (ht : t ∈ (R.L i).tks R.all) (hu : u ∈ (R.L i).tks R.all) :
    (vt R nm P i t, vt R nm P i u) ∈ lH P (num nm (R.a i)) ↔ R.Hh i t u := by
  unfold lH Ring.Hh
  rw [List.mem_append, T.mem_lA i ht hu]
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, T.c1_eq, T.c2_eq,
    T.vt_iff i ht (T.c1_mem i), T.vt_iff i ht (T.c2_mem i), T.vt_iff i hu (T.c1_mem i),
    T.vt_iff i hu (T.c2_mem i)]

theorem mem_lAP (i : Fin 3) {t u : Trk Q} (ht : t ∈ (R.L i).tks R.all) (hu : u ∈ (R.L i).tks R.all) :
    (vt R nm P i t, vt R nm P i u) ∈ lAP P (num nm (R.a i)) ↔ R.AdjP i t u := by
  unfold lAP
  rw [List.mem_append, T.mem_lH i ht hu]
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, T.rr_eq, T.c2_eq,
    T.vt_iff i ht (T.rr_mem i), T.vt_iff i ht (T.c2_mem i), T.vt_iff i hu (T.rr_mem i),
    T.vt_iff i hu (T.c2_mem i)]
  unfold Ring.Hh Ring.AdjP Ring.Ext
  tauto

/-- The entries at level `i` with the crossings and the two further pairs. -/
theorem nmP (i : Fin 3) : Nm (R.D blk i) (R.AdjP i) ((R.L i).tks R.all) (lD P (num nm (R.a i)))
    (lAP P (num nm (R.a i))) (vt R nm P i) (num nm) id :=
  { T.nmA i with adj := fun _ ht _ hu => T.mem_lAP i ht hu }

/-- The blocks have the right kinds. -/
theorem kk_eq (i : Fin 3) (e : Sd Q) :
    KK (Colr.lk P (num nm (R.a i))) id (blk e) = R.kd blk i (blk e) :=
  (T.nmA i).kinds_eq (Nat.lt_succ_of_le (T.le e))

theorem good_kk (i : Fin 3) {A : Trk Q → Trk Q → Prop} {Z : Finset (Trk Q)} {φ : Trk Q → Col} :
    (R.D blk i).GoodOn A (KK (Colr.lk P (num nm (R.a i))) id) Z φ ↔
      (R.D blk i).GoodOn A (R.kd blk i) Z φ :=
  ⟨fun h => h.congr_kind fun e _ => (T.kk_eq i e).symm, fun h => h.congr_kind fun e _ => T.kk_eq i e⟩

theorem rel_kk (i : Fin 3) (Z : Finset (Trk Q)) (t : Trk Q) :
    (R.D blk i).rel (KK (Colr.lk P (num nm (R.a i))) id) Z t = (R.D blk i).rel (R.kd blk i) Z t :=
  (R.D blk i).rel_congr_kind (fun e _ => T.kk_eq i e) Z t

/-! ### The arm -/

theorem mem_armN (j : Fin 3) (s : Sd Q) : num nm s ∈ armN P.q P.lkK (num nm (R.a j)) ↔ s ∈ R.arm j := by
  have hq := T.qlt
  have key : ∀ x y : Q, Relation.EqvGen (fun a b => (a, b) ∈ ((List.range (4 * P.q)).map fun s =>
      (s / 4, P.lkK.getD s s / 4)).filter fun p => decide (p.1 ≠ nm (R.a j).1 ∧
        p.2 ≠ nm (R.a j).1)) (nm x) (nm y) ↔ Relation.EqvGen (R.B.StepOff (R.a j).1) x y := by
    intro x y
    refine eqvGen_names (T0 := univ) (fun _ _ _ _ h => T.inj h) ?_ ?_ (mem_univ _) (mem_univ _)
    · rintro _ _ ⟨u, rfl, rfl, h1, h2⟩
      refine ⟨mem_univ _, mem_univ _, List.mem_filter.2 ⟨List.mem_map.2 ⟨num nm u,
        List.mem_range.2 (T.lt u), ?_⟩, ?_⟩⟩
      · rw [T.lkd, num_div, num_div]
      · rw [decide_eq_true_iff]
        exact ⟨T.inj.ne h1, T.inj.ne h2⟩
    · intro a b h
      obtain ⟨h1, h2⟩ := List.mem_filter.1 h
      obtain ⟨z, hz, h3⟩ := List.mem_map.1 h1
      obtain ⟨u, rfl⟩ := T.surj z (List.mem_range.1 hz)
      rw [T.lkd, num_div, num_div, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      rw [decide_eq_true_iff] at h2
      exact ⟨u.1, mem_univ _, (R.B.lk u).1, mem_univ _, rfl, rfl, u, rfl, rfl,
        fun h => h2.1 (h ▸ rfl), fun h => h2.2 (h ▸ rfl)⟩
  unfold armN
  rw [List.mem_filter, List.mem_range, decide_eq_true_iff, T.arm, ← num_nx, ← num_op, T.num_eq, T.num_eq,
    T.lkd, ne_eq, T.num_eq, num_div, num_div, num_div, classes_ok ?_ (hq _) (hq _), key]
  · constructor
    · rintro ⟨_, h | h | ⟨h1, h2⟩⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)
    · rintro (h | h | ⟨h1, h2⟩)
      · exact ⟨T.lt s, Or.inl h⟩
      · exact ⟨T.lt s, Or.inr (Or.inl h)⟩
      · exact ⟨T.lt s, Or.inr (Or.inr ⟨h1, h2.symm⟩)⟩
  · intro p hp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hp).1
    obtain ⟨u, rfl⟩ := T.surj z (List.mem_range.1 hz)
    rw [T.lkd, num_div, num_div]
    exact ⟨hq _, hq _⟩

theorem mem_lat (i : Fin 3) {t : Trk Q} (ht : t ∈ (R.L i).tks R.all) :
    vt R nm P i t ∈ lat P (num nm (R.a i)) ↔ t ∈ (R.L i).tks (R.arm i) := by
  obtain ⟨s, _, rfl⟩ := mem_image.1 ht
  unfold lat
  rw [List.mem_map]
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨r, rfl⟩ := T.surj y (List.mem_range.1 (List.mem_filter.1 hy).1)
    rw [← T.vt_tr, T.vt_eq] at h
    rw [← h]; exact mem_image_of_mem _ ((T.mem_armN i r).1 hy)
  · intro h
    obtain ⟨r, hr, h⟩ := mem_image.1 h
    exact ⟨num nm r, (T.mem_armN i r).2 hr, by rw [← T.vt_tr, h]⟩

/-! ### Closing the ring -/

theorem clr_ax (i : Fin 3) (phi : List Col) (s : Sd Q) :
    clr (axes (4 * P.q) (ltr P (num nm (R.a i))) phi) (num nm s) =
      clr phi (vt R nm P i ((R.L i).tr s)) := by
  rw [clr_axes (T.lt s), T.vt_tr]

theorem wt_ok (i j : Fin 3) (phi : List Col) (h : ∀ s, clr phi (vt R nm P i ((R.L i).tr ((R.L j).lk s))) =
    clr phi (vt R nm P i ((R.L i).tr s))) :
    (∀ s, s.1 ∈ R.B.K → wt R nm P i j phi s.nx = wt R nm P i j phi s +
      clr phi (vt R nm P i ((R.L i).tr s))) ∧
    ∀ s, (R.L j).lk s ≠ s → wt R nm P i j phi ((R.L j).lk s) = wt R nm P i j phi s +
      clr phi (vt R nm P i ((R.L i).tr s)) := by
  obtain ⟨w, w1, w2, w3⟩ := potL_ok (q := P.q) T.inj T.qlt (R.tree j)
    (χ := fun s => clr phi (vt R nm P i ((R.L i).tr s))) (fun s _ => by rw [Body.tr_op]) h T.nodup T.memK
    (fun s => T.cut_lk j s _) (T.clr_ax i phi)
  have w4 : ∀ s, wt R nm P i j phi s = w s := w3
  simp only [w4]
  exact ⟨w1, w2⟩

/-- All colorings `R.shut j ..` are members of `shut`. -/
theorem mem_shut_of {js : List ℕ} (i j : Fin 3) (hj : num nm (R.a j) ∈ js) (phi : List Col) (m : Col)
    (u : Col × Col) : ∃ f ∈ shut P (ltr P (num nm (R.a i))) js phi, rd nm f =
      R.shut j (wt R nm P i j phi) (fun s => clr phi (vt R nm P i ((R.L i).tr s))) m u := by
  refine ⟨_, mem_shut.2 ⟨num nm (R.a j), hj, m, u.1, u.2, rfl⟩, ?_⟩
  have key : ∀ s, fg (shift P (axes (4 * P.q) (ltr P (num nm (R.a i))) phi) (num nm (R.a j)) m) (num nm s) =
      f0 (fun s => wt R nm P i j phi s + if s ∈ R.arm j then m else 0)
        (fun s => clr phi (vt R nm P i ((R.L i).tr s))) s := by
    intro s
    unfold shift f0
    rw [fg_fw0 (T.lt s), clr_map_range _ (T.lt s), T.clr_ax]
    simp only [T.mem_armN]
    rfl
  funext s
  unfold rd Ring.shut shutF
  rw [fg_set, fg_set, T.lkd, key, key, ← num_nx, ← num_op]
  simp only [T.num_eq, List.length_set, length_shift, T.lt, and_true]
  by_cases h1 : s = R.a j
  · subst h1
    have : ∀ i : Fin 4, i + 1 + 2 ≠ i := by decide
    rw [ite_eq_right fun h => this (R.a j).2 (congrArg Prod.snd h), ite_eq_left rfl, ite_eq_left rfl]
    rfl
  · rw [ite_eq_right h1]
    by_cases h2 : s = op (R.a j).nx
    · rw [ite_eq_left h2.symm, ite_eq_left h2]
    · rw [ite_eq_right (Ne.symm h2), ite_eq_right h2, ite_eq_right (Ne.symm h1)]

/-! ### The levels: fill and close -/

variable {S : QuadComplex Q} {K : Finset Q}

/-- A good coloring with the two further edges ends the search. -/
theorem lev (H : RightAngle.Rep S K R) {js : List ℕ} (i : Fin 3) (hj : num nm (R.a i) ∈ js) {phi : List Col}
    (h : (R.D blk i).GoodOn (R.AdjP i) (R.kd blk i) ((R.L i).tks R.all) fun t => clr phi (vt R nm P i t)) :
    ∃ f ∈ shut P (ltr P (num nm (R.a i))) js phi, R.Fit S K blk (rd nm f) := by
  obtain ⟨w1, w2⟩ := T.wt_ok i i phi fun s => by rw [Body.tr_lk]
  obtain ⟨m, u, hF⟩ := Ring.close_level H h (fun s hs => w1 s (H.bk.symm ▸ hs)) w2
  obtain ⟨f, hf, e⟩ := T.mem_shut_of i i hj phi m u
  exact ⟨f, hf, e ▸ hF⟩

/-- The track of `a i` comes back to `a i`. -/
theorem stage0 (H : RightAngle.Rep S K R) {js : List ℕ} (i : Fin 3) (hj : num nm (R.a i) ∈ js)
    (hc : R.c1 i = R.c2 i) : ∃ f ∈ lvlA P js (num nm (R.a i)), R.Fit S K blk (rd nm f) := by
  have h := (fill0 (T.nmA i) (k := Colr.lk P (num nm (R.a i))) (phi0 := zer P) (fun _ _ h => h.symm)
    (Body.Tree.irrefl (B := R.L i) (R.tree i)) (empty_subset _) Subset.rfl (Rl.empty _) (T.rl_lT i)
    (fun t _ => by simpa using T.vt_lt i t) ((R.D blk i).goodOn_empty _ _ _) (fun Y h1 h2 h3 => by
      obtain ⟨t, a, b, c⟩ := Ring.plain_hk (blk := blk) i Y h1 h2 h3
      exact ⟨t, a, b, by rw [T.rel_kk]; exact c⟩)).1
  rw [T.good_kk] at h
  unfold lvlA
  rw [ite_eq_left (by rw [T.c1_eq, T.c2_eq, hc])]
  obtain ⟨w1, w2⟩ := T.wt_ok i i (fill (lA P (num nm (R.a i))) (lD P (num nm (R.a i)))
    (Colr.lk P (num nm (R.a i))) [] [] (zer P) (lT P (num nm (R.a i)))) fun s => by rw [Body.tr_lk]
  obtain ⟨m, u, hF⟩ := Ring.close_loop H hc h (fun s hs => w1 s (H.bk.symm ▸ hs)) w2
  obtain ⟨f, hf, e⟩ := T.mem_shut_of i i hj _ m u
  exact ⟨f, hf, e ▸ hF⟩

theorem exists_core (i : Fin 3) : ∃ U, Core R nm P blk i U := by
  obtain ⟨U, h1, h2, h3, h4⟩ := (T.nmP i).core_ok (k := Colr.lk P (num nm (R.a i))) Subset.rfl (T.rl_lT i)
  simp only [T.rel_kk] at h3 h4
  exact ⟨U, h1, h2, h3, h4⟩

variable {i : Fin 3} {U : Finset (Trk Q)} (C : Core R nm P blk i U)
include C

/-- A good coloring of the core passes the test, the refill is closed. -/
theorem refill (H : RightAngle.Rep S K R) {js : List ℕ} (hj : num nm (R.a i) ∈ js) (hl : R.c1 i ≠ R.c2 i)
    {g : List Col} (hg : g.length = 4 * P.q)
    (h : (R.D blk i).GoodOn (R.AdjP i) (R.kd blk i) U fun t => clr g (vt R nm P i t)) :
    ∃ f ∈ lgo P js (num nm (R.a i)) g, R.Fit S K blk (rd nm f) := by
  unfold lgo
  rw [ite_eq_left (((T.nmP i).good_iff C.sub C.rl).2 (T.good_kk i |>.2 h))]
  refine T.lev H i hj ((T.good_kk i).1 (fill0 (T.nmP i) Ring.adjP_symm (Ring.adjP_irrefl hl) C.sub Subset.rfl
    C.rl (T.rl_lT i) (fun t _ => by rw [hg]; exact T.vt_lt i t) (T.good_kk i |>.2 h) fun Y h1 h2 h3 => ?_).1)
  simp only [T.rel_kk]
  exact C.k2 Y h1 h2 h3

/-- **First stage**: arm and rest of the core are colored alone. -/
theorem stageA (H : RightAngle.Rep S K R) {js : List ℕ} (hj : num nm (R.a i) ∈ js) (hl : R.c1 i ≠ R.c2 i) :
    (∃ f ∈ lvlA P js (num nm (R.a i)), R.Fit S K blk (rd nm f)) ∨
      ∃ X, (R.L i).tks X = U ∧ X ⊆ R.all ∧ R.Fl blk i X := by
  have hA : (∃ j, (R.D blk i).GoodOn (R.AdjP i) (R.kd blk i) U fun t =>
      clr (lg P (num nm (R.a i)) j) (vt R nm P i t)) →
      ∃ f ∈ lvlA P js (num nm (R.a i)), R.Fit S K blk (rd nm f) := by
    rintro ⟨j, h⟩
    obtain ⟨f, hf, h1⟩ := T.refill C H hj hl (length_lg _ _ _) h
    refine ⟨f, ?_, h1⟩
    unfold lvlA
    rw [ite_eq_right (by rw [T.c1_eq, T.c2_eq, T.vt_iff i (T.c1_mem i) (T.c2_mem i)]; exact hl)]
    exact List.mem_flatMap.2 ⟨j, (by decide : ∀ j : Fin 3, j ∈ [0, 1, 2]) j, hf⟩
  rcases U.eq_empty_or_nonempty with hU | hU
  · refine Or.inl (hA ⟨0, ?_⟩)
    rw [hU]; exact (R.D blk i).goodOn_empty _ _ _
  obtain ⟨X, e1, e2, F⟩ := Ring.exists_fl0 (Ring.sat_all (R := R) i) C.sub hU C.k3
  have part : ∀ (p : ℕ → Bool) (Y : Finset (Sd Q)), Rl (vt R nm P i) ((lU P (num nm (R.a i))).filter p)
      ((R.L i).tks Y) → (R.L i).tks Y ⊆ U → (∀ Z, ∅ ⊆ Z → Z ⊆ (R.L i).tks Y → Z ≠ ∅ → ∃ t ∈ Z,
        t ∉ (∅ : Finset (Trk Q)) ∧ (Z.filter (R.AdjP i t)).card + ((R.D blk i).rel (R.kd blk i) Z t).card ≤ 2) →
      (R.D blk i).GoodOn (R.AdjP i) (R.kd blk i) ((R.L i).tks Y) fun t =>
        clr (fill (lAP P (num nm (R.a i))) (lD P (num nm (R.a i))) (Colr.lk P (num nm (R.a i))) [] [] (zer P)
          ((lU P (num nm (R.a i))).filter p)) (vt R nm P i t) := by
    intro p Y h1 h2 h3
    refine (T.good_kk i).1 (fill0 (T.nmP i) Ring.adjP_symm (Ring.adjP_irrefl hl) (empty_subset _)
      (h2.trans C.sub) (Rl.empty _) h1 (fun t _ => by simpa using T.vt_lt i t) ((R.D blk i).goodOn_empty _ _ _)
      fun Z a b c => ?_).1
    simp only [T.rel_kk]
    exact h3 Z a b c
  have p1 : (R.L i).tks (X ∩ R.arm i) = U.filter fun t => t ∈ (R.L i).tks (R.arm i) := by
    ext t; rw [mem_filter, Ring.mem_tks_arm F.sat, e2]
  have p2 : (R.L i).tks (X \ R.arm i) = U.filter fun t => t ∉ (R.L i).tks (R.arm i) := by
    ext t; rw [mem_filter, Ring.mem_tks_rest F.sat, e2]
  have r1 := rl_filter C.rl (fun t => decide (t ∈ lat P (num nm (R.a i))))
    (fun t => t ∈ (R.L i).tks (R.arm i)) fun t ht => by
      simpa only [decide_eq_true_iff] using T.mem_lat i (C.sub ht)
  have r2 := rl_filter C.rl (fun t => decide (t ∉ lat P (num nm (R.a i))))
    (fun t => t ∉ (R.L i).tks (R.arm i)) fun t ht => by
      simpa only [decide_eq_true_iff] using not_congr (T.mem_lat i (C.sub ht))
  rw [← p1] at r1
  rw [← p2] at r2
  have q1 := part _ (X ∩ R.arm i) r1 (by rw [p1]; exact filter_subset _ _)
    (Ring.arm_hk i F.sat)
  have q2 := part _ (X \ R.arm i) r2 (by rw [p2]; exact filter_subset _ _)
    (Ring.rest_hk i F.sat)
  rcases F.link_or q1 q2 with h | ⟨j, h⟩
  · exact Or.inr ⟨X, e2, e1, F, hl, h⟩
  · refine Or.inl (hA ⟨j, ?_⟩)
    rw [e2] at h
    refine h.congr fun t ht => ?_
    unfold lg
    rw [clr_map_range _ (T.vt_lt i t)]
    have h1 : vt R nm P i t ∈ lU P (num nm (R.a i)) := (C.rl.2 _).2 ⟨t, ht, rfl⟩
    simp only [h1, true_and, T.mem_lat i (C.sub ht), p1, mem_filter, ht]
    rfl

end RingTab

namespace RingTab
variable {R : RightAngle.Ring Q} {P : Pc} {blk : Sd Q → ℕ} (T : RingTab R nm P blk)
  {S : QuadComplex Q} {K : Finset Q} {i : Fin 3} {U : Finset (Trk Q)} (C : Core R nm P blk i U)
include T C

theorem mem_core {X : Finset (Sd Q)} (hX : (R.L i).tks X = U) (hs : (R.L i).Sat X) {s : Sd Q}
    (h : s ∈ R.all) : (ltr P (num nm (R.a i))).getD (num nm s) 0 ∈ lU P (num nm (R.a i)) ↔ s ∈ X := by
  rw [← T.vt_tr, C.rl.2, ← hs.mem_tks, hX]
  constructor
  · rintro ⟨t, ht, h1⟩
    rwa [← T.vt_inj i t (C.sub ht) _ (mem_image_of_mem _ h) h1]
  · exact fun h => ⟨_, h, rfl⟩

/-- The entries of the core with one more pair. -/
theorem nmD4 {X : Finset (Sd Q)} (hX : (R.L i).tks X = U) (hs : (R.L i).Sat X) :
    Nm (R.D4 blk i X) (R.Hh i) ((R.L i).tks R.all) (lD4 P (num nm (R.a i))) (lH P (num nm (R.a i)))
      (vt R nm P i) (num nm) bn4 where
  nd := nodup_lD4E _ _
  E x := by
    unfold lD4
    simp only [List.mem_dedup, List.mem_cons, List.mem_filter, decide_eq_true_iff, T.lkd, ← num_nx, ← num_op,
      Ring.mem_D4]
    constructor
    · rintro (rfl | rfl | ⟨h1, h2⟩)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
      · obtain ⟨e, he, rfl⟩ := ((T.nmA i).E x).1 h1
        exact ⟨e, Or.inr (Or.inr ⟨(T.mem_core C hX hs ((T.mem_all e).2 (R.hex e he).2)).1 h2, he⟩), rfl⟩
    · rintro ⟨e, rfl | rfl | ⟨h1, h2⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨(T.ex e).2 h2, (T.mem_core C hX hs ((T.mem_all e).2 (R.hex e h2).2)).2 h1⟩)
  lt e _ := by simp [T.lt e]
  tr e _ := (T.vt_tr i e).symm
  blk e _ := by
    show ((((P.bk.map fun b => b + 1).set (P.lkK.getD (num nm (R.a i)) (num nm (R.a i))) 0).set
      (opN (nxs (num nm (R.a i)))) 0)).getD (num nm e) 0 = _
    rw [getD_set, getD_set, T.lkd, ← num_nx, ← num_op]
    simp only [T.num_eq, List.length_set, List.length_map, Pc.length_bk, T.lt, and_true]
    unfold Ring.D4
    by_cases h1 : e = op (R.a i).nx
    · simp [h1, bn4]
    · by_cases h2 : e = R.B.lk (R.a i)
      · simp [h2, bn4]
      · rw [ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2)]
        simp only [h1, h2, or_false, ite_false, bn4]
        rw [List.getD_eq_getElem _ _ (by simpa using T.lt e), List.getElem_map,
          ← List.getD_eq_getElem _ 0 (by simpa using T.lt e), T.bk]
  mem e he := by
    refine mem_image_of_mem _ ((T.mem_all e).2 ?_)
    rcases Ring.mem_D4.1 he with rfl | rfl | ⟨_, h⟩
    · exact R.B.lk_K (Ring.a_K i)
    · exact Ring.a_K i
    · exact (R.hex e h).2
  n_inj _ _ _ _ h := T.num_eq.1 h
  v_inj := T.vt_inj i
  bn_inj := by rintro (_ | a) (_ | b) h <;> simp_all [bn4]
  adj _ ht _ hu := T.mem_lH i ht hu

/-- **Second stage**: `msolve`. -/
theorem stageB (H : RightAngle.Rep S K R) {js : List ℕ} (hj : num nm (R.a i) ∈ js) (hl : R.c1 i ≠ R.c2 i)
    {X : Finset (Sd Q)} (hX : (R.L i).tks X = U) (hs : (R.L i).Sat X) (Se : R.Sealed blk i X) :
    (∃ f ∈ lvlB P js (num nm (R.a i)), R.Fit S K blk (rd nm f)) ∨
      Occ.Exc4 (R.Hh i) (R.D4 blk i X) ((R.L i).tks X) := by
  have c := Se.cub
  rw [hX] at c
  rcases (T.nmD4 C hX hs).msolve_ok (M := 4 * P.q) C.sub C.rl (fun t _ => T.vt_lt i t) c with h | h | h
  · refine Or.inl (T.refill C H hj hl (length_msolve _ _) ?_)
    rw [← hX] at h ⊢; exact Se.good_of_sum h
  · rw [← hX] at h; exact absurd h Se.not_exc3
  · right; rw [hX]; exact h

omit C in
/-- The color `axN` is `ax3`. -/
theorem axN_eq (i : Fin 3) {s : Sd Q} (h : s ∈ R.all) : axN P i (num nm (R.a i)) (num nm s) = R.ax3 i s := by
  have h1 : ∀ i : Fin 3, nz.getD (i.val % 3) 0 = Ring.dd i ∧ nz.getD ((i.val + 1) % 3) 0 = Ring.dd (i + 1) ∧
      nz.getD ((i.val + 2) % 3) 0 = Ring.dd (i + 2) := by decide
  have h2 := mem_image_of_mem (R.L i).tr h
  unfold axN Ring.ax3 Ring.phi4
  simp only [← T.vt_tr, T.c1_eq, T.c2_eq, T.rr_eq, T.vt_iff i h2 (T.c1_mem i), T.vt_iff i h2 (T.c2_mem i),
    T.vt_iff i h2 (T.rr_mem i), h1]

omit C in
/-- The members of the three cores. -/
theorem mem_lW {js : List ℕ} (hjs : ∀ i : Fin 3, js.getD i 0 = num nm (R.a i)) {U : Fin 3 → Finset (Trk Q)}
    (C : ∀ i, Core R nm P blk i (U i)) {X : Fin 3 → Finset (Sd Q)} (hX : ∀ i, (R.L i).tks (X i) = U i)
    (hXa : ∀ i, X i ⊆ R.all) (hs : ∀ i, (R.L i).Sat (X i)) (e : ℕ × ℕ) :
    e ∈ lW P js ↔ ∃ i : Fin 3, ∃ s ∈ X i, e = (i.val, num nm s) := by
  obtain ⟨k, x⟩ := e
  unfold lW
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, x, ⟨h1, h2⟩, rfl, rfl⟩
    obtain ⟨s, rfl, h3⟩ := T.of_Sd h1
    have h4 : js.getD i 0 = num nm (R.a ⟨i, hi⟩) := hjs ⟨i, hi⟩
    rw [h4] at h2
    exact ⟨⟨i, hi⟩, s, (T.mem_core (C ⟨i, hi⟩) (hX _) (hs _) ((T.mem_all s).2 h3)).1 h2, rfl, rfl⟩
  · rintro ⟨i, s, h1, rfl, rfl⟩
    refine ⟨i, i.2, _, ⟨(T.mem_Sd s).2 ((T.mem_all s).1 (hXa i h1)), ?_⟩, rfl, rfl⟩
    rw [hjs]
    exact (T.mem_core (C i) (hX i) (hs i) (hXa i h1)).2 h1

omit C in
/-- The table of the common coloring. -/
theorem clr_lgC {js : List ℕ} (hjs : ∀ i : Fin 3, js.getD i 0 = num nm (R.a i))
    {X : Fin 3 → Finset (Sd Q)} (hXa : ∀ i, X i ⊆ R.all) (F : R.Fail3 blk X)
    (mW : ∀ e : ℕ × ℕ, e ∈ lW P js ↔ ∃ i : Fin 3, ∃ s ∈ X i, e = (i.val, num nm s)) (i : Fin 3) (s : Sd Q)
    (hs : s ∈ X i) : clr (lgC P js) (vt R nm P 0 ((R.L 0).tr s)) = R.ax3 i s := by
  have h0 : js.getD 0 0 = num nm (R.a 0) := hjs 0
  unfold lgC
  rw [clr_map_range _ (T.vt_lt 0 _), h0]
  cases e : (lW P js).find? fun e => decide ((ltr P (num nm (R.a 0))).getD e.2 0 =
      vt R nm P 0 ((R.L 0).tr s)) with
  | none =>
    exact absurd (T.vt_tr 0 s).symm (by
      simpa using List.find?_eq_none.1 e _ ((mW _).2 ⟨i, s, hs, rfl⟩))
  | some e' =>
    obtain ⟨j, t, ht, rfl⟩ := (mW _).1 (List.mem_of_find?_eq_some e)
    have h2 := List.find?_some e
    rw [decide_eq_true_iff, ← T.vt_tr, T.vt_eq] at h2
    show axN P j (js.getD j 0) (num nm t) = _
    rw [hjs, T.axN_eq j (hXa j ht)]
    exact F.same ht hs h2

omit C in
/-- The tracks of the three cores. -/
theorem rl_keep {js : List ℕ} {X : Fin 3 → Finset (Sd Q)}
    (mW : ∀ e : ℕ × ℕ, e ∈ lW P js ↔ ∃ i : Fin 3, ∃ s ∈ X i, e = (i.val, num nm s)) :
    Rl (vt R nm P 0) ((lW P js).map fun e => (ltr P (num nm (R.a 0))).getD e.2 0).dedup
      ((R.L 0).tks (Ring.un3 X)) := by
  refine ⟨List.nodup_dedup _, fun x => ?_⟩
  rw [List.mem_dedup, List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨j, t, ht, rfl⟩ := (mW _).1 he
    exact ⟨_, mem_image_of_mem _ (Ring.mem_un3.2 ⟨j, ht⟩), T.vt_tr 0 t⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
    obtain ⟨j, hj⟩ := Ring.mem_un3.1 hs
    exact ⟨_, (mW _).2 ⟨j, s, hj, rfl⟩, (T.vt_tr 0 s).symm⟩

omit C in
/-- A coloring of level 0 with the colors of the three axes is closed at some cut. -/
theorem close3 (H : RightAngle.Rep S K R) {js : List ℕ} (hj : ∀ i, num nm (R.a i) ∈ js)
    {X : Fin 3 → Finset (Sd Q)} (F : R.Fail3 blk X) (phi : List Col)
    (k1 : (R.D blk 0).GoodOn (R.L 0).Adj (R.kd blk 0) ((R.L 0).tks R.all) fun t => clr phi (vt R nm P 0 t))
    (k3 : ∀ i, ∀ s ∈ X i, clr phi (vt R nm P 0 ((R.L 0).tr s)) = R.ax3 i s) :
    ∃ f ∈ shut P (ltr P (num nm (R.a 0))) js phi, R.Fit S K blk (rd nm f) := by
  have e1 := F.at_a (Φ := fun t => clr phi (vt R nm P 0 t)) k3
  have e2 := F.at_c2 (Φ := fun t => clr phi (vt R nm P 0 t)) k3
  have w := fun j => T.wt_ok 0 j phi (Ring.inv_L (φ := fun t => clr phi (vt R nm P 0 t))
    ((e1 0).trans e2.symm) j)
  obtain ⟨j, m, u, hF⟩ := Ring.close_common (Φ := fun t => clr phi (vt R nm P 0 t))
    (w := fun j => wt R nm P 0 j phi) H k1 e2 e1 (fun j s hs => (w j).1 s (H.bk.symm ▸ hs))
    fun j => (w j).2
  obtain ⟨f, hf, e⟩ := T.mem_shut_of 0 j (hj j) phi m u
  exact ⟨f, hf, e ▸ hF⟩

omit C in
/-- **Third stage**: the common coloring of the three cores. -/
theorem stageC (H : RightAngle.Rep S K R) {js : List ℕ} (hj : ∀ i, num nm (R.a i) ∈ js)
    (hjs : ∀ i : Fin 3, js.getD i 0 = num nm (R.a i)) {U : Fin 3 → Finset (Trk Q)}
    (C : ∀ i, Core R nm P blk i (U i)) {X : Fin 3 → Finset (Sd Q)} (hX : ∀ i, (R.L i).tks (X i) = U i)
    (hXa : ∀ i, X i ⊆ R.all) (F : R.Fail3 blk X) :
    ∃ f ∈ lvlC P js, R.Fit S K blk (rd nm f) := by
  have h0 : js.getD 0 0 = num nm (R.a 0) := hjs 0
  have mW := T.mem_lW hjs C hX hXa fun i => (F.fl i).sat
  have hg := T.clr_lgC hjs hXa F mW
  have hgl : (lgC P js).length = 4 * P.q := by unfold lgC; simp
  have hgood := (T.good_kk 0 (φ := fun t => clr (lgC P js) (vt R nm P 0 t))).2 (F.good hg)
  obtain ⟨k1, k2⟩ := fill0 (T.nmA 0) (k := Colr.lk P (num nm (R.a 0))) (phi0 := lgC P js)
    (fun _ _ h => h.symm) (Body.Tree.irrefl (B := R.L 0) (R.tree 0)) (F.tks_sub 0) Subset.rfl
    (T.rl_keep mW) (T.rl_lT 0) (fun t _ => by rw [hgl]; exact T.vt_lt 0 t) hgood (fun Y h1 h2 h3 => by
      obtain ⟨t, a, b, c⟩ := F.hk Y h1 h2 h3
      exact ⟨t, a, b, by rw [T.rel_kk]; exact c⟩)
  rw [T.good_kk] at k1
  obtain ⟨f, hf, h⟩ := T.close3 H hj F _ k1 fun i s hs =>
    (k2 _ (mem_image_of_mem _ (Ring.mem_un3.2 ⟨i, hs⟩))).trans (hg i s hs)
  refine ⟨f, ?_, h⟩
  unfold lvlC
  rw [h0]
  exact hf

omit C in
/-- The triple of the ring is one of the triples that are tried. -/
theorem mem_triples :
    [num nm (R.a 0), num nm (R.a 1), num nm (R.a 2)] ∈ triples P := by
  have ha : ∀ i, num nm (R.a i) ∈ P.Sd.filter fun s => okA P s := by
    intro i
    refine List.mem_filter.2 ⟨(T.mem_Sd _).2 (Ring.a_K i), ?_⟩
    unfold okA
    rw [decide_eq_true_iff, ← num_op, ← num_nx, ← num_op, T.lkd, T.lkd, T.lkd, ne_eq, ne_eq, T.num_eq,
      T.num_eq, T.num_eq]
    refine ⟨R.la i, R.lw i, (R.so i).1, ?_⟩
    by_contra h
    exact (R.so i).2 ((T.ex _).1 (Pc.mem_ex.2 ⟨(T.mem_Sd _).2 (Ring.a_K i), h⟩))
  have hd : ∀ i j, i ≠ j → num nm (R.a i) / 4 ≠ num nm (R.a j) / 4 := by
    intro i j hij h
    rw [num_div, num_div] at h
    exact hij (R.inj i j (T.inj h))
  unfold triples
  exact List.mem_flatMap.2 ⟨_, ha 0, List.mem_flatMap.2 ⟨_, ha 1, List.mem_map.2 ⟨_, List.mem_filter.2
    ⟨ha 2, decide_eq_true ⟨hd 0 1 (by decide), hd 0 2 (by decide), hd 1 2 (by decide)⟩⟩, rfl⟩⟩⟩

omit C in
/-- **Some candidate of `ringC` paints the region with at most one break and without a bad block.** -/
theorem exists_fit (H : RightAngle.Rep S K R) : ∃ f ∈ ringC P, R.Fit S K blk (rd nm f) := by
  obtain ⟨js, ejs⟩ : ∃ js, js = [num nm (R.a 0), num nm (R.a 1), num nm (R.a 2)] := ⟨_, rfl⟩
  have hT : js ∈ triples P := ejs ▸ T.mem_triples
  have hjs : ∀ i : Fin 3, js.getD i 0 = num nm (R.a i) := by
    intro i; rw [ejs]; fin_cases i <;> rfl
  have hj : ∀ i, num nm (R.a i) ∈ js := by
    intro i; rw [ejs]; fin_cases i <;> simp
  have inA : ∀ i, (∃ f ∈ lvlA P js (num nm (R.a i)), R.Fit S K blk (rd nm f)) →
      ∃ f ∈ ringC P, R.Fit S K blk (rd nm f) := by
    rintro i ⟨f, hf, h⟩
    exact ⟨f, List.mem_flatMap.2 ⟨js, hT, List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.2 ⟨_, hj i, hf⟩))⟩, h⟩
  have inB : ∀ i, (∃ f ∈ lvlB P js (num nm (R.a i)), R.Fit S K blk (rd nm f)) →
      ∃ f ∈ ringC P, R.Fit S K blk (rd nm f) := by
    rintro i ⟨f, hf, h⟩
    exact ⟨f, List.mem_flatMap.2 ⟨js, hT, List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨_, hj i, hf⟩))⟩, h⟩
  by_cases hl : ∀ i, R.c1 i ≠ R.c2 i
  swap
  · push Not at hl
    obtain ⟨i, hi⟩ := hl
    exact inA i (T.stage0 H i (hj i) hi)
  choose U C using T.exists_core
  by_cases hA : ∃ i, ∃ f ∈ lvlA P js (num nm (R.a i)), R.Fit S K blk (rd nm f)
  · obtain ⟨i, h⟩ := hA; exact inA i h
  choose X x1 x2 F using fun i => (T.stageA (C i) H (hj i) (hl i)).resolve_left (not_exists.1 hA i)
  by_cases hB : ∃ i, ∃ f ∈ lvlB P js (num nm (R.a i)), R.Fit S K blk (rd nm f)
  · obtain ⟨i, h⟩ := hB; exact inB i h
  have F3 : R.Fail3 blk X := ⟨F, fun i => (T.stageB (C i) H (hj i) (hl i) (x1 i) (F i).sat
    (Ring.sealed_of F i)).resolve_left (not_exists.1 hB i)⟩
  obtain ⟨f, hf, h⟩ := T.stageC H hj hjs C x1 x2 F3
  exact ⟨f, List.mem_flatMap.2 ⟨js, hT, List.mem_append_right _ hf⟩, h⟩

end RingTab

/-! ## The region of the net -/

/-- The lists of a piece with one cycle are the tables of its ring. -/
theorem ringTab {S : QuadComplex Q} {M : Net S.nd} {q : Q} {P : Pc} (h : PcRep S nm M (S.region q) P)
    {R : RightAngle.Ring Q} (H : RightAngle.Rep S (S.region q) R) (hb : R.B = S.rb q)
    (har : ∀ i, R.arm i = S.Ar (R.a i)) : RingTab R nm P fun s => P.bk.getD (num nm s) 0 where
  inj := h.inj
  lt := h.num_lt
  surj a ha := h.num_surj ha
  nodup := h.nodup
  memK y := by
    rw [H.bk]
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := h.surj y (h.mem_lt y hy)
      exact ⟨x, (h.mem x).1 hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact (h.mem x).2 hx
  lk s := by
    have h0 : P.inn (num nm s) = true ↔ s.1 ∈ S.region q := by rw [Pc.inn_iff, num_div, h.mem]
    rw [Pc.getD_lkK (h.num_lt s), h.lk, hb]
    by_cases hs : s.1 ∈ S.region q
    · rw [ite_eq_left (h0.2 hs), hl_eq_rb hs]
    · rw [ite_eq_right (mt h0.1 hs)]
      by_contra h1
      exact hs (QuadComplex.rb_ne fun h2 => h1 (by rw [h2])).1
  ex s := by rw [h.mem_ex, H.ex, and_comm]
  bk _ := rfl
  le s := h.bk_le s 0
  arm i s := by
    have ha : (R.a i).1 ∈ S.region q := H.bk ▸ Ring.a_K i
    rw [har, hb]
    exact QuadComplex.mem_Ar_iff ha

/-- `Fit` depends only on which exits have the same block. -/
theorem fit_blk {β γ : Type*} {S : QuadComplex Q} {K : Finset Q} {R : RightAngle.Ring Q} {b : Sd Q → β}
    {c : Sd Q → γ} {f : Sd Q → CC} (h : R.Fit S K b f) (hbc : ∀ s t, b s = b t ↔ c s = c t) :
    R.Fit S K c f := by
  refine ⟨h.1, h.2.1, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  have h1 := h.2.2 (b e) ⟨e, he, rfl⟩
  convert h1 using 1
  ext x
  simp only [mem_filter, hbc]

/-- From `Fit` to the answer `E1` of the net, for the blocks of the net. -/
theorem e1_of_fit {S : QuadComplex Q} {q : Q} {R : RightAngle.Ring Q}
    (H : RightAngle.Rep S (S.region q) R) {M : Net S.nd} (hM : NetOk M) {f : Sd Q → CC}
    (h : R.Fit S (S.region q) (Paint.blk M (S.region q)) f) (hh : S.paint.h (S.region q) = 1) :
    E1 M (S.region q) f := by
  refine e1_of_bad hM h.1 ?_
  rw [QuadComplex.fit_bad H h, hh]
  have := h.2.1
  simpa using this

end RingC

/-- **A piece with one cycle**: one of the candidates of `ringC` is an answer. -/
theorem ring_ok {Q : Type} [Fintype Q] {S : QuadComplex Q} {nm : Q → ℕ} {M : Net S.nd} {K : Finset Q} {P : Pc}
    (h : PcRep S nm M K P) (hM : NetOk M) (hR : S.Rg K) :
    ∃ f ∈ ringC P, E1 M K (rd nm f) := by
  have hh : S.paint.h K = 1 := by
    show (if S.Rg K then 1 else 0 : ℤ) = 1
    exact ite_eq_left hR
  obtain ⟨q, rfl, hq, hr⟩ := hR
  obtain ⟨R, H, hb, har⟩ := QuadComplex.exists_ring hq hr
  obtain ⟨f, hf, h1⟩ := (RingC.ringTab h H hb har).exists_fit H
  exact ⟨f, hf, RingC.e1_of_fit H hM (RingC.fit_blk h1 fun s t => h.bk_eq_iff ⟨q, rfl⟩ s t 0 0) hh⟩

end Algorithm.Colr
