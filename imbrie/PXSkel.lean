import imbrie.PXSkelShell

/-! # PXSkel · the skeleton `Count.Pass` of one weak pass, built from the state

Design (see `PXSkel_notes.md`): `skel` takes the hypotheses its fields read — `P.Valid`,
`P.Compat K`, (J0), (J2), (J3), (J4) of `X` — and nothing else (no `GradedFinite`: the fields do
not read it). Its data (cells, records, atoms, accepted shells, witness sets) are functions of the
state alone; the state-level inventories `Skel.recInv`, `Skel.posInv`, `Skel.promoted`,
`Skel.resNew` (no hypothesis) are equal to the skeleton's (`skel_recInv`, …), so run-level
statements are written on the state-level functions and need no proof of the invariants at the
clock they read.

* data: `PosIx`, `posAnchor`, `optConn`, `connSitesN`, `nearN`; shells are `Weak.AccIx`
  (accepted shells only);
* geometry: `card_cell_eq`, `interval_dist_nat`, `near_aux`, `connSitesN_card`, `nearN_card`;
* shell data: `sgrade_eq` (`p_t` of the skeleton is `Weak.tGrade`), `conns_eq`;
* `skel` with every field proved; `Count.Pass.empty`. -/

noncomputable section
open scoped Classical ENNReal
open Finset

namespace PX

open ImbrieModel

variable {L : ℕ}

/-! ## Data -/

/-- The positive atoms of the frozen reference, as the skeleton's `Pos`. -/
abbrev PosIx (X : State L) := {j : X.aIdx // (X.atom j).IsPos}

/-- Anchor of a positive atom (the `x` of its kind `.pos p x α I⁰`). -/
def posAnchor {X : State L} (d : PosIx X) : Fin L := d.2.choose_spec.choose

theorem posAnchor_eq {X : State L} (d : PosIx X) {p : ℕ} {x : Fin L} {α : ℝ}
    {I0 : Finset (Fin L)} (h : (X.atom d.1).kind = .pos p x α I0) : posAnchor d = x := by
  obtain ⟨α', I0', h'⟩ := d.2.choose_spec.choose_spec
  have h'' := h.symm.trans h'
  injection h'' with h1 h2 h3 h4
  exact h2.symm

/-- Connector of a shell as an option: the head of a list of atoms, if positive. -/
def optConn {X : State L} (l : List X.aIdx) : Option (PosIx X) :=
  l.head?.bind fun j => if h : (X.atom j).IsPos then some ⟨j, h⟩ else none

/-- Sites `z` with `dist(z, y) + 1 ≤ C_ph q` (6.11). -/
def connSitesN (Cph : ℕ) (y : Fin L) (q : ℕ) : Finset (Fin L) :=
  univ.filter fun z => Nat.dist z.val y.val + 1 ≤ Cph * q

/-- Sites `y` with `dist(y, z) + |c| ≤ C_ph q` for some `z ∈ c` (6.22). -/
def nearN (X : State L) (Cph : ℕ) (c : Fin X.part.n) (q : ℕ) : Finset (Fin L) :=
  univ.filter fun y => ∃ z ∈ X.part.cell c, Nat.dist y.val z.val + (X.part.cell c).card ≤ Cph * q

/-! ## Atoms: grade and weight of a non-positive atom -/

theorem Atom.grade_of_not_pos {n : ℕ} {d : Atom L n} (h : ¬ d.IsPos) : d.grade = 0 := by
  unfold Atom.grade
  split
  · next p x α I0 hk => exact absurd ⟨p, x, α, I0, hk⟩ h
  · rfl

theorem Atom.weight_of_not_pos {n : ℕ} {d : Atom L n} (h : ¬ d.IsPos) : d.weight = 1 := by
  unfold Atom.weight
  split
  · next p x α I0 hk => exact absurd ⟨p, x, α, I0, hk⟩ h
  · rfl

/-! ## Connectors -/

theorem optConn_nil {X : State L} : optConn (X := X) [] = none := rfl

theorem optConn_cons_pos {X : State L} {j : X.aIdx} (l : List X.aIdx) (h : (X.atom j).IsPos) :
    optConn (j :: l) = some ⟨j, h⟩ := by
  simp [optConn, h]

theorem optConn_cons_neg {X : State L} {j : X.aIdx} (l : List X.aIdx) (h : ¬ (X.atom j).IsPos) :
    optConn (j :: l) = none := by
  simp [optConn, h]

theorem optConn_mem {X : State L} {l : List X.aIdx} {d : PosIx X} (h : optConn l = some d) :
    d.1 ∈ l := by
  cases l with
  | nil => simp [optConn] at h
  | cons j l =>
    by_cases hj : (X.atom j).IsPos
    · rw [optConn_cons_pos l hj, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · rw [optConn_cons_neg l hj] at h; exact absurd h (by simp)

/-- Grade of the optional head connector = grade of the head atom (`0` for none: non-positive atoms
have grade `0`). -/
theorem oGrade_optConn_cons {X : State L} (j : X.aIdx) (l : List X.aIdx) :
    Count.oGrade (fun d : PosIx X => (X.atom d.1).grade) (optConn (j :: l)) = (X.atom j).grade := by
  by_cases hj : (X.atom j).IsPos
  · rw [optConn_cons_pos l hj]; rfl
  · rw [optConn_cons_neg l hj, Atom.grade_of_not_pos hj]; rfl

theorem oWeight_optConn_cons {X : State L} (j : X.aIdx) (l : List X.aIdx) :
    Count.oWeight (fun d : PosIx X => ENNReal.ofReal (X.atom d.1).weight) (optConn (j :: l)) =
      ENNReal.ofReal (X.atom j).weight := by
  by_cases hj : (X.atom j).IsPos
  · rw [optConn_cons_pos l hj]; rfl
  · rw [optConn_cons_neg l hj, Atom.weight_of_not_pos hj]; simp [Count.oWeight]

@[simp] theorem oGrade_none' {β : Type} (g : β → ℕ) : Count.oGrade g none = 0 := rfl

@[simp] theorem oWeight_none' {β : Type} (w : β → ℝ≥0∞) : Count.oWeight w none = 1 := rfl

theorem ShellIx.conns_length {ι : Type} (t : ShellIx ι) : t.conns.length ≤ 2 := by
  cases t <;> simp [ShellIx.conns]

/-- **`p_t` of the skeleton is `Weak.tGrade`** (W5ᶜ: `P_g + Σ p_C`). -/
theorem sgrade_eq (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx) :
    Weak.reset P X i + Count.oGrade (fun d : PosIx X => (X.atom d.1).grade) (optConn t.conns) +
      Count.oGrade (fun d : PosIx X => (X.atom d.1).grade) (optConn t.conns.tail) =
      Weak.tGrade P X i t := by
  unfold Weak.tGrade
  cases t <;> simp only [ShellIx.conns, List.tail_cons, List.tail_nil, oGrade_optConn_cons,
    optConn_nil, oGrade_none', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> ring

/-- A list of at most two positive atoms is recovered from its two optional connectors. -/
theorem conns_eq {X : State L} (l : List X.aIdx) (hl : ∀ j ∈ l, (X.atom j).IsPos)
    (hlen : l.length ≤ 2) :
    l = ((optConn l).toList.map Subtype.val) ++ ((optConn l.tail).toList.map Subtype.val) := by
  match l, hlen with
  | [], _ => rfl
  | [j], _ =>
    rw [optConn_cons_pos _ (hl j (by simp))]; rfl
  | [j, k], _ =>
    simp only [List.tail_cons]
    rw [optConn_cons_pos _ (hl j (by simp)), optConn_cons_pos _ (hl k (by simp))]; rfl

theorem conn_isPos {X : State L} {i : X.ord.idx} {j : X.aIdx} (hj : j ∈ Weak.conn X i) :
    (X.atom j).IsPos := by
  simp only [Weak.conn, PV.Frame.conn, mem_filter, mem_univ, true_and] at hj
  exact hj.1

theorem book_sub_foldr {α β : Type} [DecidableEq β] (f : α → Finset β) :
    ∀ (l : List α) {j : α}, j ∈ l → f j ⊆ (l.map f).foldr (· ∪ ·) ∅
  | [], _, h => by simp at h
  | a :: l, j, h => by
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact subset_union_left
    · exact (book_sub_foldr f l h).trans subset_union_right

theorem book_sub_tBook {X : State L} (i : X.ord.idx) (t : ShellIx X.aIdx) {j : X.aIdx}
    (hj : j ∈ t.conns) : (X.atom j).book ⊆ Weak.tBook X i t :=
  (book_sub_foldr (fun j => (X.atom j).book) t.conns hj).trans subset_union_right

theorem accIx_mem (P : Params) {X : State L} (t : Weak.AccIx P X) :
    t.1.1 ∈ Weak.short P X ∧ t.1.2 ∈ Weak.acc P X t.1.1 := by
  have h := t.2
  unfold Weak.accSet at h
  obtain ⟨i, hi, h⟩ := mem_biUnion.1 h
  obtain ⟨t', ht', h⟩ := mem_image.1 h
  rw [← h]; exact ⟨hi, ht'⟩

/-! ## Geometry of sites -/

theorem cut_le_L (Pt : Partition L) (k : Fin (Pt.n + 1)) : Pt.cut k ≤ L := by
  have := Pt.mono.monotone (Fin.le_last k)
  rwa [Pt.last] at this

theorem card_cell_eq (Pt : Partition L) (c : Fin Pt.n) :
    (Pt.cell c).card = Pt.cut c.succ - Pt.cut c.castSucc := by
  have hL := cut_le_L Pt c.succ
  have himg : (Pt.cell c).image Fin.val = Ico (Pt.cut c.castSucc) (Pt.cut c.succ) := by
    ext v
    simp only [mem_image, Partition.mem_cell, mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hv; exact ⟨⟨v, by omega⟩, hv, rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]

theorem card_le_of_bounds (S : Finset (Fin L)) (lo hi : ℕ)
    (h : ∀ z ∈ S, lo ≤ z.val ∧ z.val ≤ hi) : S.card ≤ hi + 1 - lo := by
  calc S.card = (S.image Fin.val).card := (card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Icc lo hi).card := card_le_card fun v hv => by
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hv; exact mem_Icc.2 (h z hz)
    _ = hi + 1 - lo := Nat.card_Icc _ _

theorem Icc_sub_of_interval {S : Finset (Fin L)} (hS : PKOutputs.IsInterval S) {x y : Fin L}
    (hx : x ∈ S) (hy : y ∈ S) : Icc x y ⊆ S := fun z hz =>
  hS x y z hx hy (mem_Icc.1 hz).1 (mem_Icc.1 hz).2

theorem card_Icc_le_of_interval {S : Finset (Fin L)} (hS : PKOutputs.IsInterval S) {x y : Fin L}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≤ y) : y.val + 1 ≤ x.val + S.card := by
  have h := card_le_card (Icc_sub_of_interval hS hx hy)
  rw [Fin.card_Icc] at h
  have : x.val ≤ y.val := hxy
  omega

/-- Two sites of an interval: `dist + 1 ≤ |S|`. -/
theorem interval_dist_nat {S : Finset (Fin L)} (hS : PKOutputs.IsInterval S) {x y : Fin L}
    (hx : x ∈ S) (hy : y ∈ S) : Nat.dist x.val y.val + 1 ≤ S.card := by
  unfold Nat.dist
  rcases le_total x y with h | h
  · have := card_Icc_le_of_interval hS hx hy h
    have : x.val ≤ y.val := h
    omega
  · have := card_Icc_le_of_interval hS hy hx h
    have : y.val ≤ x.val := h
    omega

/-- A site `x` and a cell `c` inside an interval `S`: some `z ∈ c` has `dist(x,z) + |c| ≤ |S|`. -/
theorem near_aux (Pt : Partition L) {S : Finset (Fin L)} (hS : PKOutputs.IsInterval S)
    {x : Fin L} (hx : x ∈ S) {c : Fin Pt.n} (hc : Pt.cell c ⊆ S) :
    ∃ z ∈ Pt.cell c, Nat.dist x.val z.val + (Pt.cell c).card ≤ S.card := by
  have hcard := card_cell_eq Pt c
  have hlt : Pt.cut c.castSucc < Pt.cut c.succ := Pt.mono Fin.castSucc_lt_succ
  have hL := cut_le_L Pt c.succ
  set m := Pt.cut c.castSucc with hm
  set M := Pt.cut c.succ with hM
  have hmc : (⟨m, by omega⟩ : Fin L) ∈ Pt.cell c := Pt.mem_cell.2 ⟨le_rfl, hlt⟩
  have hMc : (⟨M - 1, by omega⟩ : Fin L) ∈ Pt.cell c := Pt.mem_cell.2 ⟨by simp; omega, by simp; omega⟩
  unfold Nat.dist
  by_cases h1 : x.val < m
  · refine ⟨_, hmc, ?_⟩
    have := card_Icc_le_of_interval hS hx (hc hMc) (Fin.le_def.2 (by simp; omega))
    simp only at this ⊢
    omega
  by_cases h2 : M ≤ x.val
  · refine ⟨_, hMc, ?_⟩
    have := card_Icc_le_of_interval hS (hc hmc) hx (Fin.le_def.2 (by simp; omega))
    simp only at this ⊢
    omega
  · have hxc : x ∈ Pt.cell c := Pt.mem_cell.2 ⟨by omega, by omega⟩
    refine ⟨x, hxc, ?_⟩
    have := card_le_card hc
    simp only [Nat.sub_self, add_zero, zero_add]
    exact this

theorem connSitesN_card (Cph : ℕ) (y : Fin L) (q : ℕ) :
    (connSitesN Cph y q).card ≤ 2 * Cph * q + 1 := by
  have := card_le_of_bounds (connSitesN Cph y q) (y.val - (Cph * q - 1)) (y.val + (Cph * q - 1))
    (fun z hz => by
      have h := (mem_filter.1 hz).2
      unfold Nat.dist at h
      constructor <;> omega)
  have e : 2 * Cph * q = 2 * (Cph * q) := by ring
  rw [e]; omega

theorem nearN_card (X : State L) (Cph : ℕ) (c : Fin X.part.n) (q : ℕ) :
    (nearN X Cph c q).card ≤ 2 * Cph * q := by
  have e : 2 * Cph * q = 2 * (Cph * q) := by ring
  rw [e]
  have hcard := card_cell_eq X.part c
  have hlt : X.part.cut c.castSucc < X.part.cut c.succ := X.part.mono Fin.castSucc_lt_succ
  by_cases hc : (X.part.cell c).card ≤ Cph * q
  · have := card_le_of_bounds (nearN X Cph c q)
      (X.part.cut c.castSucc - (Cph * q - (X.part.cell c).card))
      (X.part.cut c.succ - 1 + (Cph * q - (X.part.cell c).card))
      (fun y hy => by
        obtain ⟨z, hz, h⟩ := (mem_filter.1 hy).2
        have hz' := X.part.mem_cell.1 hz
        unfold Nat.dist at h
        constructor <;> omega)
    omega
  · have : nearN X Cph c q = ∅ := by
      ext y
      simp only [nearN, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨z, -, h⟩
      omega
    rw [this]; simp

/-! ## The skeleton -/

section Skel
variable (P : Params) (ω : Disorder) (o : ℤ)

/-- 6.11 location, at the level of the state. -/
theorem conn_mem_aux (K : Count.Consts) {X : State L} (hK : P.Compat K) (h2 : J2 X) (h3 : J3 P X)
    (t : Weak.AccIx P X) (d : PosIx X) (hd : d.1 ∈ t.1.2.conns) :
    posAnchor d ∈ connSitesN K.Cph (X.ord.entry t.1.1).anchor (Weak.tGrade P X t.1.1 t.1.2) := by
  obtain ⟨hsh, hacc⟩ := accIx_mem P t
  obtain ⟨hshells, hA⟩ := mem_filter.1 hacc
  have hT := T2c' P h2 h3 hshells
  have hI := X.part.phys_interval hT.1
  obtain ⟨p, x, α, I0, hk⟩ := d.2
  have hx : posAnchor d ∈ X.part.phys (Weak.tBook X t.1.1 t.1.2) := by
    rw [posAnchor_eq d hk]
    exact X.part.phys_mono (book_sub_tBook _ _ hd) (h2.pos d.1 p x α I0 hk).2.1
  have hy : (X.ord.entry t.1.1).anchor ∈ X.part.phys (Weak.tBook X t.1.1 t.1.2) :=
    X.part.phys_mono subset_union_left (h2.ord t.1.1).2.1
  have hd := interval_dist_nat hI hx hy
  have hA' : (X.part.phys (Weak.tBook X t.1.1 t.1.2)).card ≤ K.Cph * Weak.tGrade P X t.1.1 t.1.2 := by
    have h := hA
    unfold Weak.Accepted at h
    rw [← hK.2.1] at h
    exact_mod_cast h
  exact mem_filter.2 ⟨mem_univ _, hd.trans hA'⟩

/-- 6.22 location, at the level of the state. -/
theorem near_mem_aux (K : Count.Consts) {X : State L} (hK : P.Compat K) (h2 : J2 X) (h3 : J3 P X)
    (t : Weak.AccIx P X) (c : Fin X.part.n) (hc : c ∈ Weak.tBook X t.1.1 t.1.2) :
    (X.ord.entry t.1.1).anchor ∈ nearN X K.Cph c (Weak.tGrade P X t.1.1 t.1.2) := by
  obtain ⟨hsh, hacc⟩ := accIx_mem P t
  obtain ⟨hshells, hA⟩ := mem_filter.1 hacc
  have hT := T2c' P h2 h3 hshells
  have hI := X.part.phys_interval hT.1
  have hy : (X.ord.entry t.1.1).anchor ∈ X.part.phys (Weak.tBook X t.1.1 t.1.2) :=
    X.part.phys_mono subset_union_left (h2.ord t.1.1).2.1
  obtain ⟨z, hz, hd⟩ := near_aux X.part hI hy (X.part.cell_subset_phys hc)
  have hA' : (X.part.phys (Weak.tBook X t.1.1 t.1.2)).card ≤ K.Cph * Weak.tGrade P X t.1.1 t.1.2 := by
    have h := hA
    unfold Weak.Accepted at h
    rw [← hK.2.1] at h
    exact_mod_cast h
  exact mem_filter.2 ⟨mem_univ _, z, hz, hd.trans hA'⟩

/-- 6.12, at the level of the state (T2(e)). -/
theorem mult_aux (K : Count.Consts) {X : State L} (hP : P.Valid) (hK : P.Compat K)
    (h0 : J0 ω o X) (h3 : J3 P X) (g : X.ord.idx) (c1 c2 : Option (PosIx X)) :
    ((univ : Finset (Weak.AccIx P X)).filter fun t =>
        t.1.1 = g ∧ optConn t.1.2.conns = c1 ∧ optConn t.1.2.conns.tail = c2).card ≤
      K.Ke * ((X.ord.entry g).grade + Count.oGrade (fun d : PosIx X => (X.atom d.1).grade) c1 +
        Count.oGrade (fun d : PosIx X => (X.atom d.1).grade) c2 + 1) ^ 2 := by
  set cs : List X.aIdx := (c1.toList.map Subtype.val) ++ (c2.toList.map Subtype.val) with hcs
  have hsub : ((univ : Finset (Weak.AccIx P X)).filter fun t =>
        t.1.1 = g ∧ optConn t.1.2.conns = c1 ∧ optConn t.1.2.conns.tail = c2).card ≤
      ((Weak.shells X g).filter fun t => t.conns = cs).card := by
    refine card_le_card_of_injOn (fun t => t.1.2) ?_ ?_
    · intro t ht
      have ht := (mem_filter.1 (mem_coe.1 ht)).2
      obtain ⟨hg, h1, h2⟩ := ht
      have hacc := (accIx_mem P t).2
      have hsh : t.1.2 ∈ Weak.shells X g := hg ▸ (mem_filter.1 hacc).1
      refine mem_coe.2 (mem_filter.2 ⟨hsh, ?_⟩)
      have hpos : ∀ j ∈ t.1.2.conns, (X.atom j).IsPos := fun j hj =>
        conn_isPos (PX.conns_mem hsh hj)
      rw [hcs, ← h1, ← h2]
      exact conns_eq _ hpos (ShellIx.conns_length _)
    · intro t ht t' ht' h
      have hg := (mem_filter.1 (mem_coe.1 ht)).2.1
      have hg' := (mem_filter.1 (mem_coe.1 ht')).2.1
      exact Subtype.ext (Prod.ext (hg.trans hg'.symm) h)
  have hT := T2e' P ω o hP h0 h3 g cs
  have hsum : (cs.map fun j => (X.atom j).grade).sum =
      Count.oGrade (fun d : PosIx X => (X.atom d.1).grade) c1 +
        Count.oGrade (fun d : PosIx X => (X.atom d.1).grade) c2 := by
    rw [hcs]; cases c1 <;> cases c2 <;> simp [Count.oGrade]
  rw [hsum] at hT
  have hKe : (K.Ke : ℝ) = P.Ke := hK.2.2.2.2.1
  rw [← hKe] at hT
  have : (((univ : Finset (Weak.AccIx P X)).filter fun t =>
        t.1.1 = g ∧ optConn t.1.2.conns = c1 ∧ optConn t.1.2.conns.tail = c2).card : ℝ) ≤
      (K.Ke : ℝ) * (((X.ord.entry g).grade + Count.oGrade (fun d : PosIx X => (X.atom d.1).grade) c1 +
        Count.oGrade (fun d : PosIx X => (X.atom d.1).grade) c2 + 1 : ℕ) : ℝ) ^ 2 := by
    calc _ ≤ _ := (Nat.cast_le.2 hsub).trans hT
      _ = _ := by push_cast; ring
  exact_mod_cast this

/-- **The skeleton of the weak pass at `X`** (`Count.Pass` at clock `X.k`). Records: the ordinary
ledger; atoms: the positive atoms; shells: the **accepted** shells `Weak.AccIx`; `rweight`,
`pweight` are `ofReal` of the real weights; the base is `Weak.base`; connectors are the
optional head and second element of `t.conns`. Hypotheses: exactly those the fields read. -/
def skel (K : Count.Consts) (X : State L) (hP : P.Valid) (hK : P.Compat K) (h0 : J0 ω o X)
    (h2 : J2 X) (h3 : J3 P X) (h4 : J4 P X) : Count.Pass (Fin L) K where
  Cell := Fin X.part.n
  Rec := X.ord.idx
  Pos := PosIx X
  Sh := Weak.AccIx P X
  finPos := inferInstance
  finSh := inferInstance
  a := P.a X.k
  b := P.b X.k
  rgrade i := (X.ord.entry i).grade
  ranchor i := (X.ord.entry i).anchor
  rweight i := ENNReal.ofReal (X.ord.entry i).weight
  rbook i := (X.ord.entry i).book
  rbase i := Weak.base X i
  rpaid i := Weak.reset P X i
  ashell := P.ashell X.k
  δ := if P.kc = ⊤ then 0 else ENNReal.ofReal P.δaux
  long i := decide (Weak.IsLong P X i)
  pgrade d := (X.atom d.1).grade
  panchor d := posAnchor d
  pweight d := ENNReal.ofReal (X.atom d.1).weight
  prin t := t.1.1
  conn1 t := optConn t.1.2.conns
  conn2 t := optConn t.1.2.conns.tail
  sbook t := Weak.tBook X t.1.1 t.1.2
  connSites := connSitesN K.Cph
  near := nearN X K.Cph
  rbook_card i := by rw [hK.1]; exact h3.ord i
  rpaid_le t := Weak.reset_le_grade P X hP
    (WeakA.mem_selSet_of_mem_sel P (WeakA.mem_short_sel P (accIx_mem P t).1)).1
  ashell_le t := Weak.ashell_le_reset' P X hP
    (WeakA.mem_selSet_of_mem_sel P (WeakA.mem_short_sel P (accIx_mem P t).1)).1
  ashell_le_a := Params.ashell_le_a hP X.k
  rbase_card i ha _ := by rw [hK.1]; exact (base_card' P ω o hP h0 h2 h3 h4 i ha).2
  pgrade_pos d := by
    obtain ⟨p, x, α, I0, hk⟩ := d.2
    show 1 ≤ (X.atom d.1).grade
    rw [show (X.atom d.1).grade = p by simp [Atom.grade, hk]]
    exact (h0.pos d.1 p x α I0 hk).1
  prin_sel t := by
    have hs := (accIx_mem P t).1
    have hsel := WeakA.mem_selSet_of_mem_sel P (WeakA.mem_short_sel P hs)
    exact ⟨hsel.1, hsel.2, decide_eq_false (WeakA.not_long_of_short P hs)⟩
  connSites_card := connSitesN_card K.Cph
  conn_mem t d hd := by
    have hd' : d.1 ∈ t.1.2.conns := by
      rcases hd with hd | hd
      · exact optConn_mem hd
      · exact List.mem_of_mem_tail (optConn_mem hd)
    have := conn_mem_aux P K hK h2 h3 t d hd'
    rwa [← sgrade_eq X t.1.1 t.1.2] at this
  mult g c1 c2 := by
    refine le_of_eq_of_le ?_ (mult_aux P ω o K hP hK h0 h3 g c1 c2)
    congr 1; ext t; simp only [mem_filter, mem_univ, true_and]
  sbook_card t := by
    have := (T2c' P h2 h3 (mem_filter.1 (accIx_mem P t).2).1).2
    rw [hK.1]
    show _ ≤ P.s * (Weak.reset P X t.1.1 +
      Count.oGrade (fun d : PosIx X => (X.atom d.1).grade) (optConn t.1.2.conns) +
      Count.oGrade (fun d : PosIx X => (X.atom d.1).grade) (optConn t.1.2.conns.tail))
    rw [sgrade_eq X t.1.1 t.1.2]; exact this
  near_card := nearN_card X K.Cph
  near_mem t c hc := by
    have := near_mem_aux P K hK h2 h3 t c hc
    rwa [← sgrade_eq X t.1.1 t.1.2] at this

end Skel

/-- The empty pass (for truncating a skeleton run after the clock under induction). -/
def Count.Pass.empty (K : Count.Consts) (a b ash : ℕ) (hash : ash ≤ a) : Count.Pass (Fin L) K where
  Cell := Empty
  Rec := Empty
  Pos := Empty
  Sh := Empty
  finPos := inferInstance
  finSh := inferInstance
  a := a
  b := b
  rgrade := Empty.elim
  ranchor := Empty.elim
  rweight := Empty.elim
  rbook := Empty.elim
  rbase := Empty.elim
  rpaid := Empty.elim
  ashell := ash
  δ := 0
  long := Empty.elim
  pgrade := Empty.elim
  panchor := Empty.elim
  pweight := Empty.elim
  prin := Empty.elim
  conn1 := Empty.elim
  conn2 := Empty.elim
  sbook := Empty.elim
  connSites := fun _ _ => ∅
  near := Empty.elim
  rbook_card := fun g => g.elim
  rpaid_le := fun t => t.elim
  ashell_le := fun t => t.elim
  ashell_le_a := hash
  rbase_card := fun g => g.elim
  pgrade_pos := fun d => d.elim
  prin_sel := fun t => t.elim
  connSites_card := fun _ _ => by simp
  conn_mem := fun t => t.elim
  mult := fun g => g.elim
  sbook_card := fun t => t.elim
  near_card := fun c => c.elim
  near_mem := fun t => t.elim

end PX
