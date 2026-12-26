module

public import Algorithm.Colr.Defs
public import Algorithm.Colr.Systems
public import RightAngle.Stuck

/-!
# Names: the lists of the program and the finite sets of the proof

The proof speaks about types (`V` = tracks, `ι` = entries, `β` = blocks), the program about numbers in
lists.  `Nm O Adj T0 D P v n bn` says that the lists `D`, `P` are a copy of the system `O` and of the
crossings `Adj` under the names `v` (tracks), `n` (entries), `bn` (blocks); `Rl v Z Zs` says that the list
`Z` holds the names of the set `Zs`.  Then the functions of `Defs.lean` compute what the proof talks about:
`Nm.good_iff` (`good` is `GoodOn`), `Nm.ct_eq` (`ct` is the number of conditions), and `Nm.merge`, `Nm.sub`
(copies of the systems that are made from `O`).

`num nm s` is the number of the side `s`, if `nm` numbers the quads.

`classes_ok`: two numbers get the same name iff the pairs of the list join them; `eqvGen_names` carries this
over to tracks and their names.
-/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace Algorithm.Colr
open RightAngle

/-! ## Numbers of sides -/

section Sides
variable {Q : Type*} {nm : Q → ℕ}

/-- The number of the side `s`, if `nm` numbers the quads. -/
def num (nm : Q → ℕ) (s : Sd Q) : ℕ := 4 * nm s.1 + s.2

theorem num_div (s : Sd Q) : num nm s / 4 = nm s.1 := by
  have := s.2.isLt; unfold num; omega

theorem num_mod (s : Sd Q) : num nm s % 4 = s.2 := by
  have := s.2.isLt; unfold num; omega

theorem num_inj (h : Function.Injective nm) : Function.Injective (num nm) := by
  intro s t hst
  refine Prod.ext (h ?_) (Fin.ext ?_)
  · rw [← num_div (nm := nm) s, hst, num_div]
  · rw [← num_mod (nm := nm) s, hst, num_mod]

end Sides

/-! ## Classes -/

theorem getD_cstep (T : List ℕ) (p : ℕ × ℕ) {x : ℕ} (hx : x < T.length) : (cstep T p).getD x 0 =
    if T.getD x 0 = T.getD p.2 0 then T.getD p.1 0 else T.getD x 0 := by
  rw [cstep, List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_map, List.getD_eq_getElem _ _ hx]

theorem classes_append (n : ℕ) (L : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    classes n (L ++ [p]) = cstep (classes n L) p := by
  rw [classes, List.foldl_append]; rfl

/-- Two numbers below `n` get the same name iff the pairs of `L` join them. -/
theorem classes_ok {n : ℕ} {L : List (ℕ × ℕ)} (hL : ∀ p ∈ L, p.1 < n ∧ p.2 < n) {x y : ℕ} (hx : x < n)
    (hy : y < n) : (classes n L).getD x 0 = (classes n L).getD y 0 ↔
      Relation.EqvGen (fun a b => (a, b) ∈ L) x y := by
  constructor
  · induction L using List.reverseRecOn generalizing x y with
    | nil =>
      intro h
      rw [classes, List.foldl_nil, List.getD_eq_getElem _ _ (by simpa using hx),
        List.getD_eq_getElem _ _ (by simpa using hy), List.getElem_range, List.getElem_range] at h
      subst h
      exact .refl _
    | append_singleton L p ih =>
      have hL' : ∀ p ∈ L, p.1 < n ∧ p.2 < n := fun q hq => hL q (List.mem_append_left _ hq)
      obtain ⟨h1, h2⟩ := hL p (by simp)
      have up : ∀ {x y : ℕ}, x < n → y < n → (classes n L).getD x 0 = (classes n L).getD y 0 →
          Relation.EqvGen (fun a b => (a, b) ∈ L ++ [p]) x y := fun hx hy h =>
        (ih hL' hx hy h).mono fun a b hab => List.mem_append_left _ hab
      have hp : Relation.EqvGen (fun a b => (a, b) ∈ L ++ [p]) p.1 p.2 := .rel _ _ (by simp)
      rw [classes_append, getD_cstep _ _ (by simpa using hx), getD_cstep _ _ (by simpa using hy)]
      split_ifs with ha hb hb
      · exact fun _ => (up hx h2 ha).trans _ _ _ (up hy h2 hb).symm
      · exact fun h => (up hx h2 ha).trans _ _ _ (hp.symm.trans _ _ _ (up h1 hy h))
      · exact fun h => (up hx h1 h).trans _ _ _ (hp.trans _ _ _ (up hy h2 hb).symm)
      · exact fun h => up hx hy h
  · intro h
    have key : ∀ p ∈ L, (classes n L).getD p.1 0 = (classes n L).getD p.2 0 := by
      clear h hx hy
      induction L using List.reverseRecOn with
      | nil => simp
      | append_singleton L p ih =>
        intro q hq
        obtain ⟨h1, h2⟩ := hL q hq
        rw [classes_append, getD_cstep _ _ (by simpa using h1), getD_cstep _ _ (by simpa using h2)]
        rcases List.mem_append.1 hq with hq | hq
        · rw [ih (fun q hq => hL q (List.mem_append_left _ hq)) q hq]
        · rw [List.mem_singleton.1 hq]; simp
    clear hx hy
    induction h with
    | rel a b hab => exact key _ hab
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

/-- The names are numbers below `n`. -/
theorem classes_lt {n : ℕ} (hn : 0 < n) (L : List (ℕ × ℕ)) (x : ℕ) : (classes n L).getD x 0 < n := by
  have h : ∀ (L : List (ℕ × ℕ)) (T : List ℕ), (∀ x, T.getD x 0 < n) →
      ∀ x, (L.foldl cstep T).getD x 0 < n := by
    intro L
    induction L with
    | nil => exact fun T h => h
    | cons p L ih =>
      intro T h
      refine ih _ fun x => ?_
      by_cases hx : x < T.length
      · unfold cstep
        rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_map]
        split_ifs
        · exact h _
        · rw [← List.getD_eq_getElem _ 0 hx]; exact h x
      · rw [getD_of_le (by simpa using hx)]; exact hn
  refine h L _ (fun x => ?_) x
  by_cases hx : x < n
  · rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_range]; exact hx
  · rw [getD_of_le (by simpa using hx)]; exact hn

/-- Joined tracks and joined numbers: `v` names the tracks of `T0`, `Q` is the relation of the numbers. -/
theorem eqvGen_names {V : Type*} {T0 : Finset V} {v : V → ℕ} (hv : ∀ t ∈ T0, ∀ u ∈ T0, v t = v u → t = u)
    {R : V → V → Prop} {Q : ℕ → ℕ → Prop} (h1 : ∀ t u, R t u → t ∈ T0 ∧ u ∈ T0 ∧ Q (v t) (v u))
    (h2 : ∀ a b, Q a b → ∃ t ∈ T0, ∃ u ∈ T0, v t = a ∧ v u = b ∧ R t u) {t u : V} (ht : t ∈ T0)
    (hu : u ∈ T0) : Relation.EqvGen Q (v t) (v u) ↔ Relation.EqvGen R t u := by
  constructor
  · intro h
    have key : ∀ a b, Relation.EqvGen Q a b → a = b ∨
        ∃ t ∈ T0, ∃ u ∈ T0, v t = a ∧ v u = b ∧ Relation.EqvGen R t u := by
      intro a b h
      induction h with
      | rel a b h =>
        obtain ⟨t, ht, u, hu, h3, h4, h5⟩ := h2 a b h
        exact Or.inr ⟨t, ht, u, hu, h3, h4, .rel _ _ h5⟩
      | refl a => exact Or.inl rfl
      | symm a b _ ih =>
        rcases ih with ih | ⟨t, ht, u, hu, h3, h4, h5⟩
        · exact Or.inl ih.symm
        · exact Or.inr ⟨u, hu, t, ht, h4, h3, h5.symm⟩
      | trans a b c _ _ ih1 ih2 =>
        rcases ih1 with rfl | ⟨t, ht, u, hu, h3, h4, h5⟩
        · exact ih2
        · rcases ih2 with rfl | ⟨t', ht', u', hu', h3', h4', h5'⟩
          · exact Or.inr ⟨t, ht, u, hu, h3, h4, h5⟩
          · have := hv u hu t' ht' (h4.trans h3'.symm)
            subst this
            exact Or.inr ⟨t, ht, u', hu', h3, h4', h5.trans _ _ _ h5'⟩
    rcases key _ _ h with h | ⟨t', ht', u', hu', h3, h4, h5⟩
    · rw [hv t ht u hu h]
      exact .refl u
    · rwa [hv t' ht' t ht h3, hv u' hu' u hu h4] at h5
  · intro h
    clear ht hu
    induction h with
    | rel t u h => exact .rel _ _ (h1 t u h).2.2
    | refl t => exact .refl _
    | symm t u _ ih => exact ih.symm
    | trans t u w _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

/-! ## Names -/

/-- The lists `D`, `P` are a copy of the system `O` and of the crossings `Adj` on the tracks `T0`:
`v` = number of a track, `n` = number of an entry, `bn` = number of a block. -/
structure Nm {V ι β : Type*} (O : Occ V ι β) (Adj : V → V → Prop) (T0 : Finset V) (D : Oc)
    (P : List (ℕ × ℕ)) (v : V → ℕ) (n : ι → ℕ) (bn : β → ℕ) : Prop where
  nd : D.E.Nodup
  E : ∀ x, x ∈ D.E ↔ ∃ e ∈ O.E, n e = x
  lt : ∀ e ∈ O.E, n e < D.tr.length ∧ n e < D.blk.length
  tr : ∀ e ∈ O.E, D.t (n e) = v (O.tr e)
  blk : ∀ e ∈ O.E, D.b (n e) = bn (O.blk e)
  mem : ∀ e ∈ O.E, O.tr e ∈ T0
  n_inj : ∀ e ∈ O.E, ∀ e' ∈ O.E, n e = n e' → e = e'
  v_inj : ∀ t ∈ T0, ∀ u ∈ T0, v t = v u → t = u
  bn_inj : Function.Injective bn
  adj : ∀ t ∈ T0, ∀ u ∈ T0, ((v t, v u) ∈ P ↔ Adj t u)

/-- The list `Z` holds the names of the elements of `Zs`, each one once. -/
def Rl {V : Type*} (v : V → ℕ) (Z : List ℕ) (Zs : Finset V) : Prop :=
  Z.Nodup ∧ ∀ x, x ∈ Z ↔ ∃ t ∈ Zs, v t = x

/-- The kind that is meant by an entry of the table of kinds. -/
def toKind : Kd → Kind
  | none => .skip
  | some none => .sum
  | some (some a) => .uni a

/-- The kinds of the blocks, read from the table `k`. -/
def KK {β : Type*} (k : List Kd) (bn : β → ℕ) (b : β) : Kind := toKind (kdAt k (bn b))

theorem KK_nil {β : Type*} (bn : β → ℕ) : KK [] bn = fun _ => .sum := rfl

section
variable {V ι β : Type*} {O : Occ V ι β} {Adj : V → V → Prop} {T0 : Finset V} {D : Oc}
  {P : List (ℕ × ℕ)} {v : V → ℕ} {n : ι → ℕ} {bn : β → ℕ} {k : List Kd} {Zs : Finset V}
  {Z : List ℕ} {phi : List Col}

theorem Rl.empty (v : V → ℕ) : Rl v [] ∅ := ⟨List.nodup_nil, by simp⟩

theorem Rl.card (h : Rl v Z Zs) (hv : ∀ t ∈ Zs, ∀ u ∈ Zs, v t = v u → t = u) : Z.length = Zs.card := by
  rw [← List.toFinset_card_of_nodup h.1, ← Finset.card_image_of_injOn (f := v) (s := Zs)
    fun t ht u hu => hv t ht u hu]
  congr 1
  ext x
  rw [List.mem_toFinset, h.2, mem_image]

theorem Rl.erase {t : V} (h : Rl v Z Zs) (hv : ∀ t ∈ Zs, ∀ u ∈ Zs, v t = v u → t = u) (ht : t ∈ Zs) :
    Rl v (Z.erase (v t)) (Zs.erase t) := by
  refine ⟨h.1.erase _, fun x => ?_⟩
  rw [h.1.mem_erase_iff, h.2]
  constructor
  · rintro ⟨h1, u, hu, rfl⟩
    exact ⟨u, mem_erase.2 ⟨fun e => h1 (by rw [e]), hu⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨h1, h2⟩ := mem_erase.1 hu
    exact ⟨fun e => h1 (hv u h2 t ht e), u, h2, rfl⟩

theorem Rl.filter {p : ℕ → Bool} {q : V → Prop} [DecidablePred q] (h : Rl v Z Zs)
    (hp : ∀ t ∈ Zs, (p (v t) = true ↔ q t)) :
    Rl v (Z.filter p) (Zs.filter q) := by
  refine ⟨h.1.filter p, fun x => ?_⟩
  rw [List.mem_filter, h.2]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, h1⟩; exact ⟨t, mem_filter.2 ⟨ht, (hp t ht).1 h1⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    exact ⟨⟨t, h1, rfl⟩, (hp t h1).2 h2⟩

theorem Rl.length_eq_zero (h : Rl v Z Zs) : Z.length = 0 ↔ ¬ Zs.Nonempty := by
  rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
  constructor
  · rintro h1 ⟨t, ht⟩; exact h1 _ ((h.2 _).2 ⟨t, ht, rfl⟩)
  · rintro h1 x hx
    obtain ⟨t, ht, _⟩ := (h.2 x).1 hx
    exact h1 ⟨t, ht⟩

theorem Rl.mem_iff {t : V} (h : Rl v Z Zs) (hv : ∀ t ∈ T0, ∀ u ∈ T0, v t = v u → t = u) (hZ : Zs ⊆ T0)
    (ht : t ∈ T0) : v t ∈ Z ↔ t ∈ Zs := by
  rw [h.2]
  constructor
  · rintro ⟨u, hu, e⟩; exact hv u (hZ hu) t ht e ▸ hu
  · exact fun h => ⟨t, h, rfl⟩

theorem Rl.forall_iff (h : Rl v Z Zs) {p : ℕ → Prop} : (∀ x ∈ Z, p x) ↔ ∀ t ∈ Zs, p (v t) := by
  constructor
  · exact fun h1 t ht => h1 _ ((h.2 _).2 ⟨t, ht, rfl⟩)
  · intro h1 x hx
    obtain ⟨t, ht, rfl⟩ := (h.2 x).1 hx
    exact h1 t ht

theorem Rl.sum {M : Type*} [AddCommMonoid M] (h : Rl v Z Zs)
    (hv : ∀ t ∈ Zs, ∀ u ∈ Zs, v t = v u → t = u) (f : ℕ → M) : (Z.map f).sum = ∑ t ∈ Zs, f (v t) := by
  rw [← List.sum_toFinset f h.1, ← Finset.sum_image (f := f) (g := v) (s := Zs)
    fun t ht u hu => hv t ht u hu]
  congr 1
  ext x
  rw [List.mem_toFinset, h.2, mem_image]

theorem Nm.E_rl (N : Nm O Adj T0 D P v n bn) : Rl n D.E O.E := ⟨N.nd, N.E⟩

/-- Counting entries. -/
theorem Nm.len_filter (N : Nm O Adj T0 D P v n bn) {p : ℕ → Bool} {q : ι → Prop} [DecidablePred q]
    (hp : ∀ e ∈ O.E, (p (n e) = true ↔ q e)) : (D.E.filter p).length = (O.E.filter q).card :=
  (N.E_rl.filter hp).card fun e he e' he' => N.n_inj e (mem_filter.1 he).1 e' (mem_filter.1 he').1

theorem Nm.t_iff {t : V} (N : Nm O Adj T0 D P v n bn) (ht : t ∈ T0) {e : ι} (he : e ∈ O.E) :
    D.t (n e) = v t ↔ O.tr e = t := by
  rw [N.tr e he]
  exact ⟨N.v_inj _ (N.mem e he) _ ht, fun h => by rw [h]⟩

theorem Nm.b_iff (N : Nm O Adj T0 D P v n bn) (b : β) {e : ι} (he : e ∈ O.E) :
    D.b (n e) = bn b ↔ O.blk e = b := by
  rw [N.blk e he]; exact N.bn_inj.eq_iff

theorem Nm.cnt_eq {t : V} (N : Nm O Adj T0 D P v n bn) (ht : t ∈ T0) (b : β) :
    D.cnt (bn b) (v t) = O.cnt b t :=
  N.len_filter (p := fun e => decide (D.t e = v t ∧ D.b e = bn b)) (q := fun e => O.tr e = t ∧ O.blk e = b)
    fun e he => by rw [decide_eq_true_iff, N.t_iff ht he, N.b_iff b he]

/-- The tracks that occur in a block. -/
theorem Nm.mem_on (N : Nm O Adj T0 D P v n bn) (b : β) (x : ℕ) :
    x ∈ D.on (bn b) ↔ ∃ e ∈ O.E, O.blk e = b ∧ v (O.tr e) = x := by
  simp only [Oc.on, List.mem_dedup, List.mem_map, List.mem_filter, N.E, decide_eq_true_iff]
  constructor
  · rintro ⟨_, ⟨⟨e, he, rfl⟩, h1⟩, rfl⟩
    exact ⟨e, he, (N.b_iff b he).1 h1, (N.tr e he).symm⟩
  · rintro ⟨e, he, h1, rfl⟩
    exact ⟨n e, ⟨⟨e, he, rfl⟩, (N.b_iff b he).2 h1⟩, N.tr e he⟩

theorem Nm.supp_rl (N : Nm O Adj T0 D P v n bn) (b : β) : Rl v (D.supp (bn b)) (O.supp b) := by
  refine ⟨(List.nodup_dedup _).filter _, fun x => ?_⟩
  rw [Oc.supp, List.mem_filter, decide_eq_true_iff, N.mem_on]
  constructor
  · rintro ⟨⟨e, he, -, rfl⟩, h1⟩
    refine ⟨O.tr e, O.mem_supp.2 (Nat.odd_iff.2 ?_), rfl⟩
    rwa [N.cnt_eq (N.mem e he)] at h1
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨e, he, rfl, h1⟩ := O.exists_of_mem_supp ht
    refine ⟨⟨e, he, h1, rfl⟩, ?_⟩
    rw [N.cnt_eq (N.mem e he)]
    exact Nat.odd_iff.1 (O.mem_supp.1 ht)

theorem Nm.dbl_rl (N : Nm O Adj T0 D P v n bn) (b : β) : Rl v (D.dbl (bn b)) (O.dbl b) := by
  refine ⟨(List.nodup_dedup _).filter _, fun x => ?_⟩
  rw [Oc.dbl, List.mem_filter, decide_eq_true_iff, N.mem_on]
  constructor
  · rintro ⟨⟨e, he, -, rfl⟩, h1⟩
    refine ⟨O.tr e, O.mem_dbl.2 ?_, rfl⟩
    rwa [N.cnt_eq (N.mem e he)] at h1
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨e, he, rfl, h1⟩ := O.exists_of_mem_dbl ht
    refine ⟨⟨e, he, h1, rfl⟩, ?_⟩
    rw [N.cnt_eq (N.mem e he)]
    exact O.mem_dbl.1 ht

theorem Nm.supp_sub (N : Nm O Adj T0 D P v n bn) (b : β) : O.supp b ⊆ T0 := fun t ht => by
  obtain ⟨e, he, rfl, -⟩ := O.exists_of_mem_supp ht; exact N.mem e he

theorem Nm.dbl_sub (N : Nm O Adj T0 D P v n bn) (b : β) : O.dbl b ⊆ T0 := fun t ht => by
  obtain ⟨e, he, rfl, -⟩ := O.exists_of_mem_dbl ht; exact N.mem e he

theorem Nm.ends_rl {t : V} (N : Nm O Adj T0 D P v n bn) (ht : t ∈ T0) : Rl n (D.ends (v t)) (O.ends t) :=
  N.E_rl.filter fun e he => by rw [decide_eq_true_iff, N.t_iff ht he]

theorem Nm.nbr_rl {t : V} (N : Nm O Adj T0 D P v n bn) (hZ : Zs ⊆ T0) (h : Rl v Z Zs) (ht : t ∈ T0) :
    Rl v (nbr P Z (v t)) (Zs.filter (Adj t)) :=
  h.filter fun u hu => by rw [decide_eq_true_iff, N.adj t ht u (hZ hu)]

theorem Nm.mem_bks (N : Nm O Adj T0 D P v n bn) {x : ℕ} : x ∈ D.bks ↔ ∃ e ∈ O.E, bn (O.blk e) = x := by
  simp only [Oc.bks, List.mem_dedup, List.mem_map, N.E]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩; exact ⟨e, he, (N.blk e he).symm⟩
  · rintro ⟨e, he, rfl⟩; exact ⟨n e, ⟨e, he, rfl⟩, N.blk e he⟩

/-- The table `kinds` gives the kind `kind0`, but "skip" to a block of odd size. -/
theorem Nm.kinds_eq (N : Nm O Adj T0 D P v n bn) {m : ℕ} {b : β} (hb : bn b < m) :
    KK (D.kinds m) bn b = if Even (O.bs b) then O.kind0 b else .skip := by
  have h1 : (D.E.filter fun e => decide (D.b e = bn b)).length = O.bs b := by
    unfold Occ.bs
    exact N.len_filter fun e he => by rw [decide_eq_true_iff, N.b_iff b he]
  have h2 := (N.supp_rl b).length_eq_zero
  unfold KK kdAt Oc.kinds Occ.kind0
  rw [getD_map_range _ hb, h1]
  by_cases h3 : Even (O.bs b)
  · rw [ite_eq_left h3, ite_eq_right (by rw [Nat.even_iff] at h3; omega)]
    by_cases h4 : (O.supp b).Nonempty
    · rw [ite_eq_left h4, ite_eq_right (fun h => h2.1 h h4)]; rfl
    · rw [ite_eq_right h4, ite_eq_left (h2.2 h4)]; rfl
  · rw [ite_eq_right h3, ite_eq_left (by rw [Nat.even_iff] at h3; omega)]; rfl

/-- `bc` is the condition `BC`. -/
theorem Nm.bc_iff (N : Nm O Adj T0 D P v n bn) (hZ : Zs ⊆ T0) (h : Rl v Z Zs) (d : Kd) (b : β) :
    bc D d Z phi (bn b) = true ↔ O.BC (toKind d) Zs (fun t => clr phi (v t)) b := by
  have inj : ∀ {X : Finset V}, X ⊆ T0 → ∀ t ∈ X, ∀ u ∈ X, v t = v u → t = u := fun hX t ht u hu =>
    N.v_inj t (hX ht) u (hX hu)
  match d with
  | none => simp [bc, toKind, Occ.BC]
  | some none =>
    have h1 : ((D.supp (bn b)).all fun t => decide (t ∈ Z)) = true ↔ O.supp b ⊆ Zs := by
      rw [List.all_eq_true, (N.supp_rl b).forall_iff]
      exact forall₂_congr fun t ht => by rw [decide_eq_true_iff, h.mem_iff N.v_inj hZ (N.supp_sub b ht)]
    have h2 := (N.supp_rl b).sum (inj (N.supp_sub b)) (clr phi)
    simp only [bc, toKind, Occ.BC, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff, h2,
      (N.supp_rl b).length_eq_zero, ← Bool.not_eq_true, h1]
    tauto
  | some (some a) =>
    have h1 : Rl v ((D.dbl (bn b)).filter fun t => decide (t ∈ Z)) (O.dbl b ∩ Zs) := by
      have := (N.dbl_rl b).filter (p := fun t => decide (t ∈ Z)) (q := fun t => t ∈ Zs) fun t ht => by
        rw [decide_eq_true_iff, h.mem_iff N.v_inj hZ (N.dbl_sub b ht)]
      convert this using 1
      ext t; simp
    have h2 : ∀ c : Col, ((D.dbl (bn b)).filter fun t => decide (t ∈ Z ∧ clr phi t = c)).length =
        ((O.dbl b ∩ Zs).filter fun t => clr phi (v t) = c).card := fun c => by
      have := (N.dbl_rl b).filter (p := fun t => decide (t ∈ Z ∧ clr phi t = c))
        (q := fun t => t ∈ Zs ∧ clr phi (v t) = c) fun t ht => by
          rw [decide_eq_true_iff, h.mem_iff N.v_inj hZ (N.dbl_sub b ht)]
      rw [this.card (inj ((filter_subset _ _).trans (N.dbl_sub b)))]
      congr 1
      ext t; simp [and_assoc]
    simp only [bc, toKind, Occ.BC, Bool.or_eq_true, decide_eq_true_iff, h1.length_eq_zero,
      List.any_eq_true, h2, mem_cols, true_and]
    tauto

/-- `good` is `GoodOn`. -/
theorem Nm.good_iff (N : Nm O Adj T0 D P v n bn) (hZ : Zs ⊆ T0) (h : Rl v Z Zs) :
    good P D k Z phi = true ↔ O.GoodOn Adj (KK k bn) Zs fun t => clr phi (v t) := by
  have h1 : (∀ x ∈ D.bks, bc D (kdAt k x) Z phi x = true) ↔
      ∀ b, O.BC (KK k bn b) Zs (fun t => clr phi (v t)) b := by
    constructor
    · intro h1 b
      by_cases hb : ∃ e ∈ O.E, O.blk e = b
      · obtain ⟨e, he, rfl⟩ := hb
        exact (N.bc_iff hZ h _ _).1 (h1 _ (N.mem_bks.2 ⟨e, he, rfl⟩))
      · exact O.BC_of_no_entry (fun e he e1 => hb ⟨e, he, e1⟩) _ _ _
    · intro h1 x hx
      obtain ⟨e, he, rfl⟩ := N.mem_bks.1 hx
      exact (N.bc_iff hZ h _ _).2 (h1 _)
  have h2 : (∀ x ∈ Z, ∀ y ∈ nbr P Z x, clr phi x ≠ clr phi y) ↔
      ∀ t ∈ Zs, ∀ u ∈ Zs, Adj t u → clr phi (v t) ≠ clr phi (v u) := by
    rw [h.forall_iff]
    refine forall₂_congr fun t ht => ?_
    rw [(N.nbr_rl hZ h (hZ ht)).forall_iff]
    simp only [mem_filter, and_imp]
  simp only [good, Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff, h1, h2, h.forall_iff]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem Nm.asks_iff {t : V} (N : Nm O Adj T0 D P v n bn) (hZ : Zs ⊆ T0) (h : Rl v Z Zs) (ht : t ∈ T0)
    (d : Kd) (b : β) : asks D d Z (v t) (bn b) = true ↔ O.Asks (toKind d) Zs t b := by
  match d with
  | none => simp [asks, toKind, Occ.Asks]
  | some none =>
    simp only [asks, toKind, Occ.Asks, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true,
      (N.supp_rl b).forall_iff, (N.supp_rl b).mem_iff N.v_inj (N.supp_sub b) ht]
    exact and_congr_right fun _ => forall₂_congr fun u hu => h.mem_iff N.v_inj hZ (N.supp_sub b hu)
  | some (some a) =>
    simp only [asks, toKind, Occ.Asks, decide_eq_true_iff, (N.dbl_rl b).mem_iff N.v_inj (N.dbl_sub b) ht]

/-- `ct` is the number of conditions. -/
theorem Nm.ct_eq {t : V} (N : Nm O Adj T0 D P v n bn) (hZ : Zs ⊆ T0) (h : Rl v Z Zs) (ht : t ∈ T0) :
    ct P D k Z (v t) = (Zs.filter (Adj t)).card + (O.rel (KK k bn) Zs t).card := by
  have h1 := (N.nbr_rl hZ h ht).card fun u hu w hw =>
    N.v_inj u (hZ (mem_filter.1 hu).1) w (hZ (mem_filter.1 hw).1)
  have h2 : Rl bn (((D.ends (v t)).map fun e => D.b e).dedup) ((O.ends t).image O.blk) := by
    refine ⟨List.nodup_dedup _, fun x => ?_⟩
    simp only [List.mem_dedup, List.mem_map, (N.ends_rl ht).2, mem_image]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      exact ⟨_, ⟨e, he, rfl⟩, (N.blk e (O.mem_ends.1 he).1).symm⟩
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      exact ⟨_, ⟨e, he, rfl⟩, N.blk e (O.mem_ends.1 he).1⟩
  have h3 := (h2.filter (p := fun b => asks D (kdAt k b) Z (v t) b)
    (q := fun b => O.Asks (KK k bn b) Zs t b) fun b _ => N.asks_iff hZ h ht _ b).card
      fun a _ b _ e => N.bn_inj e
  rw [ct, h1, h3]
  rfl

/-- The merged system. -/
theorem Nm.merge {e1 e2 : ι} {p : V} (N : Nm O Adj T0 D P v n bn) (h1 : e1 ∈ O.E) (h2 : e2 ∈ O.E)
    (h12 : e1 ≠ e2) (hp : p ∈ T0) :
    Nm (O.merge e1 e2 p) Adj T0 (mrg D (n e1) (n e2) (v p)) P v n bn := by
  have hE : ∀ {e}, e ∈ (O.merge e1 e2 p).E → e ∈ O.E := fun he => (mem_erase.1 he).2
  refine ⟨N.nd.erase _, (N.E_rl.erase N.n_inj h2).2, fun e he => ?_, fun e he => ?_, fun e he => ?_,
    fun e he => ?_, fun e he e' he' => N.n_inj e (hE he) e' (hE he'), N.v_inj, N.bn_inj, N.adj⟩
  · simpa [mrg] using N.lt e (hE he)
  · have h3 : (mrg D (n e1) (n e2) (v p)).t (n e) = if n e1 = n e ∧ n e1 < D.tr.length then v p
        else D.t (n e) := getD_set _ _ _ _ _
    rw [h3]
    show _ = v (Function.update O.tr e1 p e)
    by_cases h : e = e1
    · subst h; rw [Function.update_self, ite_eq_left ⟨rfl, (N.lt _ h1).1⟩]
    · rw [Function.update_of_ne h, ite_eq_right fun h' => h (N.n_inj _ h1 _ (hE he) h'.1).symm,
        N.tr e (hE he)]
  · have h3 : (mrg D (n e1) (n e2) (v p)).b (n e) = if D.b (n e) = D.b (n e2) then D.b (n e1)
        else D.b (n e) := by
      have hl := (N.lt e (hE he)).2
      unfold mrg Oc.b
      rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, List.getD_eq_getElem _ _ hl]
    rw [h3, N.blk e (hE he), N.blk e1 h1, N.blk e2 h2]
    show _ = bn (if O.blk e = O.blk e2 then O.blk e1 else O.blk e)
    simp only [N.bn_inj.eq_iff]
    split_ifs <;> rfl
  · show Function.update O.tr e1 p e ∈ T0
    by_cases h : e = e1
    · subst h; rwa [Function.update_self]
    · rw [Function.update_of_ne h]; exact N.mem e (hE he)

/-- The system of the entries on the tracks `Us`. -/
theorem Nm.sub {U : List ℕ} {Us : Finset V} (N : Nm O Adj T0 D P v n bn) (hU : Us ⊆ T0) (h : Rl v U Us) :
    Nm (O.sub Us) Adj T0 ⟨D.E.filter fun e => decide (D.t e ∈ U), D.tr, D.blk⟩ P v n bn := by
  have hE : ∀ {e}, e ∈ (O.sub Us).E → e ∈ O.E := fun he => (mem_filter.1 he).1
  have h1 := N.E_rl.filter (p := fun e => decide (D.t e ∈ U)) (q := fun e => O.tr e ∈ Us) fun e he => by
    rw [decide_eq_true_iff, N.tr e he, h.mem_iff N.v_inj hU (N.mem e he)]
  exact ⟨h1.1, h1.2, fun e he => N.lt e (hE he), fun e he => N.tr e (hE he), fun e he => N.blk e (hE he),
    fun e he => N.mem e (hE he), fun e he e' he' => N.n_inj e (hE he) e' (hE he'), N.v_inj, N.bn_inj,
    N.adj⟩

end

end Algorithm.Colr
