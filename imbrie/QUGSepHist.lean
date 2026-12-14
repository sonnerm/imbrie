import imbrie.QPRLV2
import imbrie.QPRLT1
import imbrie.PPDefs
import imbrie.I1RLReg

/-! # QUGSepHist · the history half of `QPRLV2.GuardSep` and `QPRLV2.BoxOK` (worker QUGSep)

Round QA against upstream; log `QU_GSEP_log.md`. Item 4 of `QP_LOCRUN_log.md` §6.

`QPRLV2.GuardSep P Z bs x` has two fields that do not read the state `Z`: `disj` (the guards of two
distinct births of the clock are disjoint inside `Λ`) and `cellInj` (two distinct births lie in distinct
cells of the partition of the register `x` after the step). `QPRLV2.BoxOK` reads only the guards and
the boxes. Here all three are proved from the **witness's** admissibility alone, for the witness's
history and for every list of records that is a clock-sorted, repetition-free copy of a restriction
`{β ∈ H | β.S meets Q, β.k < T}` of it (the local history `decH r.1` of a row is one, `mem_decH_locKey`).
No admissibility of the local history is used: it is in general not `FH.Adm` (`QU_EX_log.md`), and
these fields do not need it.

* §1 `mem_cells_applyRecs`: the stored cells after a list of commits (a cell is a guard `S` of a
  record after which no record has a guard containing it); `mem_cells_sorted`: the clock form for a
  sorted list whose same-clock guards are apart (`SepList`), which reads only the SET of records.
* §2 `guard_mem_cells`: the guard of a record of clock `k` is a stored cell of the register at `k + 1`;
  `cells_sub_restrict`: the stored cells of the register of the restricted list are stored cells of the
  register of `H` (clocks `≤ T`); `cells_nodup`, `cells_disjoint_adm`, `cells_pairwise_restrict`.
* §3 `disj_of_sep` (`GuardSep.disj`), `cellInj_of` (`GuardSep.cellInj`), `guardSep_of` (assembly:
  `GuardSep` from its three state fields `asg`, `aop`, `pop`).
* §4 `boxOK_of_margin`: `BoxOK bs K (nbhd K g) Kv` when every guard of `bs` has at most `g` sites and
  `Kv` contains every site within `2g` of `K` (the paper's `W ⊇ K⁺ᴳ`, `Kv ⊇ W⁺ᴳ`).
* §5 the two histories of a Type I row witness: `sepList_of_adm` (witness), `mem_decH_locKey`,
  `nodup_decH_locKey` (local). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUGSep

open PP PX PX.PW PX.FH PX.RS

variable {L : ℕ}

/-! ## 1. The stored cells of the register of a list of records -/

theorem meets_of_sub {I J : Iv} (h : I.Sub J) : I.Meets J :=
  ⟨by have := I.le; have := h.2; omega, by have := I.le; have := h.1; omega⟩

/-- **The stored cells after the commits of a list.** A cell of the start that no guard of the list
contains, or the guard `S` of a record after which no record of the list has a guard containing `S`. -/
theorem mem_cells_applyRecs (a : ℕ → ℕ) (d : Iv) : ∀ (l : Hist) (x : CC),
    d ∈ (applyRecs a x l).cells ↔
      (d ∈ x.cells ∧ ∀ r ∈ l, ¬ d.Sub r.S) ∨
        ∃ (l1 : Hist) (r : BirthRec) (l2 : Hist),
          l = l1 ++ r :: l2 ∧ r.S = d ∧ ∀ r' ∈ l2, ¬ d.Sub r'.S
  | [], x => by
    constructor
    · intro h
      exact Or.inl ⟨h, fun r hr => absurd hr (by simp)⟩
    · rintro (⟨h, -⟩ | ⟨l1, r, l2, he, -, -⟩)
      · exact h
      · exact absurd he.symm (by simp)
  | r :: l, x => by
    have e : applyRecs a x (r :: l) = applyRecs a (commitCC (a r.k) x r.B r.S) l := rfl
    rw [e, mem_cells_applyRecs a d l, I1RLReg.mem_commit_cells]
    constructor
    · rintro (⟨(⟨hx, hns⟩ | hdr), hl⟩ | ⟨l1, r0, l2, rfl, h0, h2⟩)
      · refine Or.inl ⟨hx, fun r' hr' => ?_⟩
        rcases List.mem_cons.1 hr' with rfl | h
        · exact hns
        · exact hl r' h
      · exact Or.inr ⟨[], r, l, rfl, hdr.symm, hl⟩
      · exact Or.inr ⟨r :: l1, r0, l2, rfl, h0, h2⟩
    · rintro (⟨hx, hall⟩ | ⟨l1, r0, l2, he, h0, h2⟩)
      · exact Or.inl ⟨Or.inl ⟨hx, hall r List.mem_cons_self⟩,
          fun r' hr' => hall r' (List.mem_cons_of_mem _ hr')⟩
      · rcases l1 with _ | ⟨r1, l1⟩
        · simp only [List.nil_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact Or.inl ⟨Or.inr h0.symm, h2⟩
        · simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact Or.inr ⟨l1, r0, l2, rfl, h0, h2⟩

/-- **A list of records without repetition whose records of one clock have guards apart.** For the
witness's history it is (A4)+(A5) (`sepList_of_adm`, through `I1Geom.guards_disjoint`); a sublist
inherits it (`SepList.sub`). Not vacuous: a list with a repeated record, or with two records of one
clock with meeting guards, violates it. -/
structure SepList (l : Hist) : Prop where
  nodup : l.Nodup
  apart : ∀ β ∈ l, ∀ β' ∈ l, β ≠ β' → β.k = β'.k → ¬ β.S.Meets β'.S

theorem SepList.sub {H l : Hist} (hH : SepList H) (hn : l.Nodup) (hsub : ∀ β ∈ l, β ∈ H) :
    SepList l :=
  ⟨hn, fun β hβ β' hβ' => hH.apart β (hsub β hβ) β' (hsub β' hβ')⟩

theorem SepList.filter {l : Hist} (h : SepList l) (p : BirthRec → Bool) : SepList (l.filter p) :=
  h.sub (h.nodup.filter p) fun _ hβ => List.mem_of_mem_filter hβ

/-- **The clock form of the stored cells**, for a clock-sorted `SepList` from the empty register:
`d` is stored iff it is the guard of a record `r` of the list and no record of a LATER CLOCK has a guard
containing `d`. It reads only the set of records (`cells_sub_restrict`). -/
theorem mem_cells_sorted (a : ℕ → ℕ) {l : Hist} (hs : l.Pairwise (fun β β' => β.k ≤ β'.k))
    (hl : SepList l) (d : Iv) :
    d ∈ (applyRecs a CC.empty l).cells ↔ ∃ r ∈ l, r.S = d ∧ ∀ r' ∈ l, r.k < r'.k → ¬ d.Sub r'.S := by
  rw [mem_cells_applyRecs]
  constructor
  · rintro (⟨h, -⟩ | ⟨l1, r, l2, rfl, h0, h2⟩)
    · exact absurd h (by simp [CC.empty])
    · refine ⟨r, List.mem_append_right _ List.mem_cons_self, h0, fun r' hr' hlt => ?_⟩
      rcases List.mem_append.1 hr' with h1 | h1
      · have := (List.pairwise_append.1 hs).2.2 r' h1 r List.mem_cons_self
        omega
      · rcases List.mem_cons.1 h1 with rfl | h1
        · exact absurd hlt (lt_irrefl _)
        · exact h2 r' h1
  · rintro ⟨r, hr, h0, h2⟩
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hr
    refine Or.inr ⟨l1, r, l2, rfl, h0, fun r' hr' => ?_⟩
    have hle : r.k ≤ r'.k := (List.pairwise_cons.1 (List.pairwise_append.1 hs).2.1).1 r' hr'
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact h2 r' (List.mem_append_right _ (List.mem_cons_of_mem _ hr')) hlt
    · intro hsub
      have hne : r ≠ r' := by
        rintro rfl
        have hn := hl.nodup
        rw [List.nodup_append] at hn
        exact (List.nodup_cons.1 hn.2.1).1 hr'
      refine hl.apart r (List.mem_append_right _ List.mem_cons_self) r'
        (List.mem_append_right _ (List.mem_cons_of_mem _ hr')) hne heq ?_
      rw [h0]
      exact meets_of_sub hsub

/-! ## 2. The register at the next clock -/

/-- **The guard of a record of clock `k` is a stored cell of the register at `k + 1`.** -/
theorem guard_mem_cells (a : ℕ → ℕ) {l : Hist} (hs : l.Pairwise (fun β β' => β.k ≤ β'.k))
    (hl : SepList l) {β : BirthRec} (hβ : β ∈ l) {t : ℕ} (ht : t = β.k + 1) :
    β.S ∈ (fRegFrom a CC.empty l t).cells := by
  unfold fRegFrom Hist.before
  rw [mem_cells_sorted a (hs.filter _) (hl.filter _)]
  refine ⟨β, List.mem_filter.2 ⟨hβ, by simp [ht]⟩, rfl, fun r' hr' hlt => ?_⟩
  have := (List.mem_filter.1 hr').2
  simp only [decide_eq_true_eq] at this
  omega

/-- The stored cells of a register built from the empty register have no repetition. -/
theorem cells_nodup (a : ℕ → ℕ) : ∀ (l : Hist) (x : CC), x.cells.Nodup → (applyRecs a x l).cells.Nodup
  | [], _, h => h
  | r :: l, x, h => cells_nodup a l (commitCC (a r.k) x r.B r.S) (by
      show (x.cells.filter (fun d => !decide (d.Sub r.S)) ++ [r.S]).Nodup
      rw [List.nodup_append]
      refine ⟨h.filter _, List.nodup_singleton _, fun d hd d' hd' => ?_⟩
      rw [List.mem_singleton] at hd'
      subst hd'
      rintro rfl
      have := (List.mem_filter.1 hd).2
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this
      exact this ⟨le_refl _, le_refl _⟩)

/-- **The cells of the restricted register are cells of the full register.** `l` is a clock-sorted
`SepList` whose records are exactly the records of `H` with guard meeting `Q` and clock `< T`; at every
clock `t ≤ T` the stored cells of `l`'s register are stored cells of `H`'s register. -/
theorem cells_sub_restrict (a : ℕ → ℕ) {H l : Hist} {Q : Iv} {T t : ℕ} (ht : t ≤ T)
    (hsH : H.Pairwise (fun β β' => β.k ≤ β'.k)) (hH : SepList H)
    (hsl : l.Pairwise (fun β β' => β.k ≤ β'.k)) (hl : SepList l)
    (hmem : ∀ β, β ∈ l ↔ β ∈ H ∧ β.S.Meets Q ∧ β.k < T) {d : Iv}
    (hd : d ∈ (fRegFrom a CC.empty l t).cells) : d ∈ (fRegFrom a CC.empty H t).cells := by
  unfold fRegFrom Hist.before at hd ⊢
  rw [mem_cells_sorted a (hsl.filter _) (hl.filter _)] at hd
  rw [mem_cells_sorted a (hsH.filter _) (hH.filter _)]
  obtain ⟨r, hr, h0, h2⟩ := hd
  have hr' := List.mem_filter.1 hr
  have hrl := (hmem r).1 hr'.1
  refine ⟨r, List.mem_filter.2 ⟨hrl.1, hr'.2⟩, h0, fun r' hr'' hlt hsub => ?_⟩
  have hr3 := List.mem_filter.1 hr''
  have hkt : r'.k < t := by simpa using hr3.2
  have hsub' : r.S.Sub r'.S := by rw [h0]; exact hsub
  have hmQ : r'.S.Meets Q := I1RLReg.meets_of_sub hsub' hrl.2.1
  have hl' : r' ∈ l := (hmem r').2 ⟨hr3.1, hmQ, by omega⟩
  exact h2 r' (List.mem_filter.2 ⟨hl', hr3.2⟩) hlt hsub

theorem pairwise_mem {cs : List Iv} (hd : cs.Pairwise (fun c c' => ¬ c.Meets c')) {c c' : Iv}
    (hc : c ∈ cs) (hc' : c' ∈ cs) (hne : c ≠ c') : ¬ c.Meets c' := by
  have : Std.Symm (fun c c' : Iv => ¬ c.Meets c') := ⟨fun _ _ h hm => h ⟨hm.2, hm.1⟩⟩
  exact hd.forall hc hc' hne

/-- **The witness's register has pairwise disjoint stored cells** at every clock (`I1Geom.fwf`). -/
theorem cells_disjoint_adm {par : RegParams} {H : Hist} (hH : I1Geom.Adm par H) (t : ℕ) :
    (fRegFrom (FPar.ofReg par).a CC.empty H t).cells.Pairwise (fun c c' => ¬ c.Meets c') := by
  have h := (I1Geom.fwf hH t).cells_disjoint
  have e := I1Geom.fReg_eq_FH par H t
  have : (fRegFrom (FPar.ofReg par).a CC.empty H t).cells = (I1Geom.fReg par H t).cells := by
    show (FH.fReg (FPar.ofReg par).a H t).cells = _
    rw [← e]
    rfl
  rw [this]
  exact h

/-- **The restricted register has pairwise disjoint stored cells** at every clock `t ≤ T`. -/
theorem cells_pairwise_restrict {par : RegParams} {H l : Hist} {Q : Iv} {T t : ℕ} (ht : t ≤ T)
    (hA : I1Geom.Adm par H) (hH : SepList H)
    (hsl : l.Pairwise (fun β β' => β.k ≤ β'.k)) (hl : SepList l)
    (hmem : ∀ β, β ∈ l ↔ β ∈ H ∧ β.S.Meets Q ∧ β.k < T) :
    (fRegFrom (FPar.ofReg par).a CC.empty l t).cells.Pairwise (fun c c' => ¬ c.Meets c') :=
  (cells_nodup _ _ CC.empty (by simp [CC.empty])).pairwise_of_forall_ne fun c hc c' hc' hne =>
    pairwise_mem (cells_disjoint_adm hA t)
      (cells_sub_restrict _ ht hA.1 hH hsl hl hmem hc) (cells_sub_restrict _ ht hA.1 hH hsl hl hmem hc')
      hne

/-! ## 3. `disj`, `cellInj`, and the assembly of `GuardSep` -/

theorem disjoint_clip {S S' : Iv} (h : ¬ S.Meets S') : Disjoint (clip L S) (clip L S') := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  rw [mem_clip] at hy hy'
  exact h ⟨by omega, by omega⟩

theorem trips_nodup {l : Hist} (hl : SepList l) (k : ℕ) : (l.trips k).Nodup := by
  unfold Hist.trips
  refine List.Nodup.map_on ?_ (hl.nodup.filter _)
  intro β hβ β' hβ' he
  have h1 := (List.mem_filter.1 hβ).2
  have h2 := (List.mem_filter.1 hβ').2
  simp only [decide_eq_true_eq] at h1 h2
  obtain ⟨k1, C1, B1, S1⟩ := β
  obtain ⟨k2, C2, B2, S2⟩ := β'
  simp only [BirthRec.trip, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  simp only at h1 h2
  subst h1 h2
  rfl

theorem mem_trips {l : Hist} {k : ℕ} {q : Iv × Iv × Iv} (h : q ∈ l.trips k) :
    ∃ β ∈ l, β.k = k ∧ q = β.trip := by
  unfold Hist.trips Hist.clock at h
  obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 h
  have := List.mem_filter.1 hβ
  exact ⟨β, this.1, by simpa using this.2, rfl⟩

/-- **`GuardSep.disj` from `SepList`**: two distinct births of clock `k` meeting `Λ` have disjoint
guards inside `Λ`. -/
theorem disj_of_sep {l : Hist} (hl : SepList l) (k : ℕ) :
    ∀ τ τ' : OTIdx (L := L) (l.trips k), τ ≠ τ' →
      Disjoint (clip L ((l.trips k).get τ.1).2.2) (clip L ((l.trips k).get τ'.1).2.2) := by
  intro τ τ' hne
  have hne' : (l.trips k).get τ.1 ≠ (l.trips k).get τ'.1 := by
    intro h
    exact hne (Subtype.ext ((trips_nodup hl k).get_inj_iff.1 h))
  obtain ⟨β, hβ, hk, hq⟩ := mem_trips (List.get_mem (l.trips k) τ.1)
  obtain ⟨β', hβ', hk', hq'⟩ := mem_trips (List.get_mem (l.trips k) τ'.1)
  rw [hq, hq']
  have hbb : β ≠ β' := by
    rintro rfl
    exact hne' (hq.trans hq'.symm)
  exact disjoint_clip (hl.apart β hβ β' hβ' hbb (hk.trans hk'.symm))

/-- **`GuardSep.cellInj`**: if the stored cells after the step are pairwise disjoint, contain the guard of
every birth meeting `Λ`, and `B ⊆ S`, distinct births with disjoint guards lie in distinct cells. -/
theorem cellInj_of {bs : List (Iv × Iv × Iv)} {x : CC}
    (hd : x.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hS : ∀ τ : OTIdx (L := L) bs, (bs.get τ.1).2.2 ∈ x.cells)
    (hBS : ∀ τ : OTIdx (L := L) bs, (bs.get τ.1).2.1.Sub (bs.get τ.1).2.2)
    (hdisj : ∀ τ τ' : OTIdx (L := L) bs, τ ≠ τ' →
      Disjoint (clip L (bs.get τ.1).2.2) (clip L (bs.get τ'.1).2.2)) :
    Function.Injective (oCell (L := L) bs x) := by
  intro τ τ' h
  by_contra hne
  have hmin : ∀ σ : OTIdx (L := L) bs,
      (clip L (oB σ)).min' σ.2 ∈ clip L (bs.get σ.1).2.2 :=
    fun σ => clip_mono (hBS σ) (Finset.min'_mem _ σ.2)
  have key : ∀ σ : OTIdx (L := L) bs,
      (oPart (L := L) x).cell (oCell bs x σ) = clip L (bs.get σ.1).2.2 :=
    fun σ => partOf_stored L x.cells hd _ (hS σ) _ (hmin σ)
  have e : clip L (bs.get τ.1).2.2 = clip L (bs.get τ'.1).2.2 := by
    rw [← key τ, ← key τ', h]
  have h1 := hmin τ
  have h2 : (clip L (oB τ)).min' τ.2 ∈ clip L (bs.get τ'.1).2.2 := e ▸ h1
  exact Finset.disjoint_left.1 (hdisj τ τ' hne) h1 h2

/-- **`GuardSep` from its three state fields** at the births of clock `k` of a `SepList` with
`B ⊆ S`, given a register after the step whose stored cells are pairwise disjoint and contain the
guards of clock `k`. -/
theorem guardSep_of {P : Params} {Z : GState L} {l : Hist} {k : ℕ} {x : CC}
    (hl : SepList l) (hBS : ∀ β ∈ l, β.B.Sub β.S)
    (hd : x.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hS : ∀ β ∈ l, β.k = k → β.S ∈ x.cells)
    (asg : ∀ c ∈ l.trips k, (clip L c.2.1).Nonempty → QPGLoc.AsgIn P (clip L c.2.2) Z c.1 c.2.1)
    (aop : ∀ j, MFI.SupportedOn (I1RLDefs.aSupp Z j) (Z.st.atom j).op)
    (pop : ∀ q, MFI.SupportedOn (I1RLDefs.pSupp Z q) (Z.st.pend.entry q).op) :
    QPRLV2.GuardSep P Z (l.trips k) x := by
  have hq : ∀ τ : OTIdx (L := L) (l.trips k), ∃ β ∈ l, β.k = k ∧ (l.trips k).get τ.1 = β.trip :=
    fun τ => mem_trips (List.get_mem _ _)
  refine ⟨asg, aop, pop, disj_of_sep hl k, cellInj_of hd (fun τ => ?_) (fun τ => ?_) (disj_of_sep hl k)⟩
  · obtain ⟨β, hβ, hk, he⟩ := hq τ
    rw [he]
    exact hS β hβ hk
  · obtain ⟨β, hβ, -, he⟩ := hq τ
    rw [he]
    exact hBS β hβ

/-! ## 4. `BoxOK` from a margin -/

/-- The sites of `Λ` within distance `g` of `K`. -/
def nbhd (K : Finset (Fin L)) (g : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun y : Fin L => ∃ x ∈ K, (y.val : ℤ) ≤ x.val + g ∧ (x.val : ℤ) ≤ y.val + g

theorem mem_nbhd {K : Finset (Fin L)} {g : ℕ} {y : Fin L} :
    y ∈ nbhd K g ↔ ∃ x ∈ K, (y.val : ℤ) ≤ x.val + g ∧ (x.val : ℤ) ≤ y.val + g := by
  simp [nbhd]

/-- **The margin of `BoxOK`**: every site of `Λ` within distance `2g` of `K` lies in `Kv`. Not vacuous:
fails for `Kv = K ≠ Λ` as soon as `g ≥ 1` and `K` has a neighbour in `Λ`; holds for `K = ∅`. -/
def Margin (K Kv : Finset (Fin L)) (g : ℕ) : Prop :=
  ∀ x ∈ K, ∀ y : Fin L, (y.val : ℤ) ≤ x.val + 2 * g → (x.val : ℤ) ≤ y.val + 2 * g → y ∈ Kv

theorem len_le {S : Iv} {g : ℕ} (h : S.len ≤ g) : S.hi - S.lo + 1 ≤ g := by
  unfold Iv.len at h
  have := S.le
  omega

/-- **`BoxOK` from the guard lengths and a margin of `2g`** (filter box `W = nbhd K g`). -/
theorem boxOK_of_margin {bs : List (Iv × Iv × Iv)} {K Kv : Finset (Fin L)} {g : ℕ}
    (hlen : ∀ c ∈ bs, c.2.2.len ≤ g) (hm : Margin K Kv g) : QPRLV2.BoxOK bs K (nbhd K g) Kv := by
  refine ⟨fun x hx => mem_nbhd.2 ⟨x, hx, by omega, by omega⟩, fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨x, hx, h1, h2⟩ := mem_nbhd.1 hy
    exact hm x hx y (by omega) (by omega)
  · rintro c hc ⟨x, hx⟩ y hy
    rw [Finset.mem_inter] at hx
    have hl := len_le (hlen c hc)
    rw [mem_clip] at hx hy
    exact mem_nbhd.2 ⟨x, hx.2, by omega, by omega⟩
  · rintro c hc ⟨y0, hy0⟩ y hy
    rw [Finset.mem_inter] at hy0
    obtain ⟨x, hx, h1, h2⟩ := mem_nbhd.1 hy0.2
    have hl := len_le (hlen c hc)
    have hy0' := mem_clip.1 hy0.1
    rw [mem_clip] at hy
    exact hm x hx y (by omega) (by omega)

/-! ## 5. The two histories of a Type I row witness -/

/-- **The witness's history is a `SepList`** ((A4)+(A5) through `I1Geom.guards_disjoint`). -/
theorem sepList_of_adm {par : RegParams} {H : Hist} (hH : I1Geom.Adm par H) : SepList H :=
  ⟨hH.2.1, fun _ hβ _ hβ' hne hk => I1Geom.guards_disjoint hH hβ hβ' hne hk⟩

/-- **Membership in the local history of a row**: the records of `H` with guard meeting `Q` and clock
`< t`. -/
theorem mem_decH_locKey {Q : Iv} {t : ℕ} {H : Hist} {β : BirthRec} :
    β ∈ QPRLT1.decH (QPT1PriceCount.locKey Q t H) ↔ β ∈ H ∧ β.S.Meets Q ∧ β.k < t := by
  rw [QPRLT1.mem_decH_iff, List.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [Finset.mem_toList, QPT1PriceCount.locKey, Finset.mem_image] at hc
    obtain ⟨β', hβ', rfl⟩ := hc
    rw [QPRLT1.decode_code]
    rw [List.mem_toFinset] at hβ'
    simp only [Hist.before, Hist.restrict, List.mem_filter, decide_eq_true_eq] at hβ'
    exact ⟨hβ'.1.1, hβ'.1.2, hβ'.2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨QPT1PriceCount.code β, ?_, QPRLT1.decode_code β⟩
    rw [Finset.mem_toList, QPT1PriceCount.locKey, Finset.mem_image]
    refine ⟨β, List.mem_toFinset.2 ?_, rfl⟩
    simp only [Hist.before, Hist.restrict, List.mem_filter, decide_eq_true_eq]
    exact ⟨⟨h1, h2⟩, h3⟩

/-- **The local history of a row has no repetition** (codes are injective). -/
theorem nodup_decH_locKey (Q : Iv) (t : ℕ) (H : Hist) :
    (QPRLT1.decH (QPT1PriceCount.locKey Q t H)).Nodup := by
  unfold QPRLT1.decH
  refine (List.mergeSort_perm _ _).nodup_iff.2 (List.Nodup.map_on ?_ (Finset.nodup_toList _))
  intro c hc c' hc' he
  rw [Finset.mem_toList, QPT1PriceCount.locKey, Finset.mem_image] at hc hc'
  obtain ⟨β, -, rfl⟩ := hc
  obtain ⟨β', -, rfl⟩ := hc'
  rw [QPRLT1.decode_code, QPRLT1.decode_code] at he
  rw [he]

end QUGSep
