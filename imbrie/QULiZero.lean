import imbrie.QULiF3
import imbrie.QULiWin
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPRLT1
import imbrie.QXFinal3

/-! # QULiZero · the windows at clock `0` are proved (worker QULi)

Round of 2026-12-07 20:00, item 3, row `QULi`. Log: `QU_LI_log.md`.

At clock `0` both formal states are starts (`FC.fstartY`): their partition is the single-site partition,
so the window box of a record is its booking padded by exactly `12 a_1 + reach_1 + 1` sites, the same box on
both sides (`LocIso.eo_book`). If the value box `Km 0` lies that deep inside `resBox e`, the windows agree:

* `stepL_single` … `preimage_single_hi`: the quotient collar over single-site cells is exactly `d` sites;
* `box_in_res`, **`winBoxAt_zero`**: `WinBoxAt` at clock `0` for any `Km` at depth `12 a_1 + reach_1 + 1`
  in `resBox e`, given nonempty bookings (QULe's `SInv`, `book_wit`);
* `RqT1s` (the windows at the clocks `1 ≤ k < j + 1` only), **`rqT1_of_succ`** (`RqT1` from `RqT1s` and the
  depth of `Km 0`), `deep_QULd` (QULd's `Km 0` at `F3`, `481 ≤ r0 + 40 c_p`), and **`t1RunsPos_F3_s`**:
  at `F3`, QULd's families, the windows are needed at the clocks `≥ 1` only (none for rows with `j = 0`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULi

open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def QPRLT1

variable {L : ℕ}

/-! ## 1. The quotient collar over single-site cells -/

/-- Every cell of the list is a single site. -/
def SingleCells (cells : List PP.Iv) : Prop := ∀ c ∈ cells, c.lo = c.hi

theorem stepL_single {cells : List PP.Iv} (h : SingleCells cells) (l : ℤ) : PP.stepL cells l = l - 1 := by
  unfold PP.stepL
  split
  · rename_i c hc
    have hp := List.find?_some hc
    have hm := List.mem_of_find?_eq_some hc
    simp only [decide_eq_true_eq] at hp
    have := h c hm
    omega
  · rfl

theorem stepR_single {cells : List PP.Iv} (h : SingleCells cells) (l : ℤ) : PP.stepR cells l = l + 1 := by
  unfold PP.stepR
  split
  · rename_i c hc
    have hp := List.find?_some hc
    have hm := List.mem_of_find?_eq_some hc
    simp only [decide_eq_true_eq] at hp
    have := h c hm
    omega
  · rfl

theorem iterL_single {cells : List PP.Iv} (h : SingleCells cells) :
    ∀ (d : ℕ) (l : ℤ), PP.iterL cells d l = l - d
  | 0, l => by simp [PP.iterL]
  | d + 1, l => by
    show PP.iterL cells d (PP.stepL cells l) = l - ((d + 1 : ℕ) : ℤ)
    rw [iterL_single h d, stepL_single h]
    push_cast
    ring

theorem iterR_single {cells : List PP.Iv} (h : SingleCells cells) :
    ∀ (d : ℕ) (l : ℤ), PP.iterR cells d l = l + d
  | 0, l => by simp [PP.iterR]
  | d + 1, l => by
    show PP.iterR cells d (PP.stepR cells l) = l + ((d + 1 : ℕ) : ℤ)
    rw [iterR_single h d, stepR_single h]
    push_cast
    ring

theorem foldl_min_ge (b : ℤ) (l : List PP.Iv) : ∀ (y : ℤ), (∀ c ∈ l, b ≤ c.lo) → b ≤ y →
    b ≤ l.foldl (fun m c => min m c.lo) y := by
  induction l with
  | nil => intro y _ hy; exact hy
  | cons c l ih =>
    intro y hl hy
    exact ih _ (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')) (le_min hy (hl c List.mem_cons_self))

theorem foldl_max_le (b : ℤ) (l : List PP.Iv) : ∀ (y : ℤ), (∀ c ∈ l, c.hi ≤ b) → y ≤ b →
    l.foldl (fun m c => max m c.hi) y ≤ b := by
  induction l with
  | nil => intro y _ hy; exact hy
  | cons c l ih =>
    intro y hl hy
    exact ih _ (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')) (max_le hy (hl c List.mem_cons_self))

/-- **The collar over single-site cells is exactly `d` sites on the left.** -/
theorem preimage_single_lo {cells : List PP.Iv} (h : SingleCells cells) (I : PP.Iv) (d : ℕ) :
    I.lo - d ≤ (PP.preimage cells I d).lo := by
  show I.lo - d ≤ PP.iterL cells d (PP.snap cells I).lo
  rw [iterL_single h]
  have : I.lo ≤ (PP.snap cells I).lo := by
    show I.lo ≤ PP.snapLo cells I
    unfold PP.snapLo
    refine foldl_min_ge I.lo _ I.lo (fun c hc => ?_) le_rfl
    obtain ⟨hm, hmt⟩ := List.mem_filter.1 hc
    obtain ⟨_, hmt2⟩ : c.Meets I := of_decide_eq_true hmt
    have := h c hm
    omega
  omega

/-- **The collar over single-site cells is exactly `d` sites on the right.** -/
theorem preimage_single_hi {cells : List PP.Iv} (h : SingleCells cells) (I : PP.Iv) (d : ℕ) :
    (PP.preimage cells I d).hi ≤ I.hi + d := by
  show PP.iterR cells d (PP.snap cells I).hi ≤ I.hi + d
  rw [iterR_single h]
  have : (PP.snap cells I).hi ≤ I.hi := by
    show PP.snapHi cells I ≤ I.hi
    unfold PP.snapHi
    refine foldl_max_le I.hi _ I.hi (fun c hc => ?_) le_rfl
    obtain ⟨hm, hmt⟩ := List.mem_filter.1 hc
    obtain ⟨hmt1, _⟩ : c.Meets I := of_decide_eq_true hmt
    have := h c hm
    omega
  omega

/-- The single-site partition has single-site cells. -/
theorem singleCells_single : SingleCells (RT.pcells (PX.Partition.single L)) := by
  intro c hc
  obtain ⟨c', rfl⟩ := RT.mem_pcells.1 hc
  show ((c'.castSucc : Fin (L + 1)).val : ℤ) = ((c'.succ : Fin (L + 1)).val : ℤ) - 1
  simp

/-! ## 2. A padded box at depth inside `resBox e` -/

/-- **A box padded by `12 a + r + 1` sites around a nonempty set of sites lying that deep in
`resBox e`** (relative to `Λ`) lies in `resBox e`, when its collar is exactly `12 a` sites. -/
theorem box_in_res {e : CD.Key} {S : Finset (Fin L)} (hS : S.Nonempty) {a1 r1 : ℕ}
    (hdeep : ∀ x ∈ S, ∀ y : Fin L, (y : ℤ) ≤ x + ((12 * a1 + (r1 + 1) : ℕ) : ℤ) →
      (x : ℤ) ≤ y + ((12 * a1 + (r1 + 1) : ℕ) : ℤ) → (y : ℤ) ∈ resBox e)
    {J : PP.Iv} (h1 : (ivOf S).lo - ((12 * a1 : ℕ) : ℤ) ≤ J.lo)
    (h2 : J.hi ≤ (ivOf S).hi + ((12 * a1 : ℕ) : ℤ)) (h3 : J.lo ≤ (ivOf S).lo) :
    CD.lo e + 1 ≤ (boxOf 0 L J (r1 + 1)).lo ∧ (boxOf 0 L J (r1 + 1)).hi ≤ CD.hi e := by
  set z := S.min' hS with hzdef
  set w := S.max' hS with hwdef
  have hz : z ∈ S := Finset.min'_mem _ _
  have hw : w ∈ S := Finset.max'_mem _ _
  have hlo : (ivOf S).lo = ((z : ℕ) : ℤ) := by
    unfold ivOf
    simp only [hS, ↓reduceDIte]
    rfl
  have hhi : (ivOf S).hi = ((w : ℕ) : ℤ) := by
    unfold ivOf
    simp only [hS, ↓reduceDIte]
    rfl
  have hzw : (z : ℕ) ≤ (w : ℕ) := Fin.le_def.1 (Finset.min'_le_max' S hS)
  have hzL := z.2
  have hwL := w.2
  rw [hlo] at h1 h3
  rw [hhi] at h2
  rw [QPKeys.boxOf_lo, QPKeys.boxOf_hi]
  have hw0 := hdeep w hw w (by omega) (by omega)
  simp only [resBox, Finset.mem_Icc] at hw0
  constructor
  · by_cases hc : 12 * a1 + (r1 + 1) ≤ (z : ℕ)
    · have hy := hdeep z hz ⟨(z : ℕ) - (12 * a1 + (r1 + 1)), by omega⟩
        (by push_cast [Nat.cast_sub hc]; omega) (by push_cast [Nat.cast_sub hc]; omega)
      simp only [resBox, Finset.mem_Icc] at hy
      push_cast [Nat.cast_sub hc] at hy h1 ⊢
      omega
    · have hL0 : 0 < L := by omega
      have hy := hdeep z hz ⟨0, hL0⟩ (by push_cast; omega) (by push_cast; omega)
      simp only [resBox, Finset.mem_Icc] at hy
      push_cast at hy
      omega
  · by_cases hc : (w : ℕ) + (12 * a1 + (r1 + 1)) ≤ L - 1
    · have hy := hdeep w hw ⟨(w : ℕ) + (12 * a1 + (r1 + 1)), by omega⟩
        (by push_cast; omega) (by push_cast; omega)
      simp only [resBox, Finset.mem_Icc] at hy
      push_cast at hy h1 h2 h3 ⊢
      omega
    · have hy := hdeep w hw ⟨L - 1, by omega⟩ (by push_cast [Nat.cast_sub (show 1 ≤ L by omega)]; omega)
        (by push_cast [Nat.cast_sub (show 1 ≤ L by omega)]; omega)
      simp only [resBox, Finset.mem_Icc] at hy
      push_cast [Nat.cast_sub (show 1 ≤ L by omega)] at hy h1 h2 h3 ⊢
      omega

/-! ## 3. The window boxes at clock `0` -/

section Zero
variable {F : RuleFam} {γ : ℝ}

/-- The start's partition is the single-site partition. -/
theorem part_start (P : Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder)
    (plus : Config L) : (FC.fstartY P n μ ω 0 L plus).st.part = PX.Partition.single L := rfl

/-- **`WinBoxAt` for two states with the single-site partition at PX clock `1`**, a value box `Km` lying
`12 a_1 + reach_1 + 1` sites deep in `resBox e` (relative to `Λ`), and nonempty bookings of the records of
the first state. -/
theorem winBoxAt_single {e : CD.Key} {Km K : Finset (Fin L)} {Y Y' : GState L}
    (hpY : Y.st.part = PX.Partition.single L) (hpY' : Y'.st.part = PX.Partition.single L)
    (hk : Y.st.k = 1) (hne : ∀ i, (Y.st.ord.entry i).book.Nonempty)
    (hdeep : ∀ x ∈ Km, ∀ y : Fin L,
      (y : ℤ) ≤ x + ((12 * (F.P γ).a 1 + (reach F.bp (F.P γ) 1 + 1) : ℕ) : ℤ) →
      (x : ℤ) ≤ y + ((12 * (F.P γ).a 1 + (reach F.bp (F.P γ) 1 + 1) : ℕ) : ℤ) → (y : ℤ) ∈ resBox e) :
    WinBoxAt F γ e Km K Y Y' := by
  intro ei g hg
  have hpc : RT.pcells Y'.st.part = RT.pcells Y.st.part := by rw [hpY, hpY']
  have hsc : SingleCells (RT.pcells Y.st.part) := by rw [hpY]; exact singleCells_single
  have hbox : RT.boxP F.bp (F.P γ) 0 L Y'.st.part (Y'.st.ord.entry (ei.eo g).1).book Y'.st.k =
      RT.boxP F.bp (F.P γ) 0 L Y.st.part (Y.st.ord.entry g.1).book Y.st.k := by
    show boxOf 0 L (PP.preimage (RT.pcells Y'.st.part)
        (ivOf (Y'.st.part.phys (Y'.st.ord.entry (ei.eo g).1).book)) (12 * (F.P γ).a Y'.st.k))
        (reach F.bp (F.P γ) Y'.st.k + 1) =
      boxOf 0 L (PP.preimage (RT.pcells Y.st.part) (ivOf (Y.st.part.phys (Y.st.ord.entry g.1).book))
        (12 * (F.P γ).a Y.st.k)) (reach F.bp (F.P γ) Y.st.k + 1)
    rw [ei.eo_book g, ei.k_eq, hpc]
  have hS : (Y.st.part.phys (Y.st.ord.entry g.1).book).Nonempty :=
    Y.st.part.phys_nonempty (hne g.1)
  have e1 : RT.boxP F.bp (F.P γ) 0 L Y.st.part (Y.st.ord.entry g.1).book Y.st.k =
      boxOf 0 L (PP.preimage (RT.pcells Y.st.part) (ivOf (Y.st.part.phys (Y.st.ord.entry g.1).book))
        (12 * (F.P γ).a 1)) (reach F.bp (F.P γ) 1 + 1) := by
    show boxOf 0 L (PP.preimage (RT.pcells Y.st.part) (ivOf (Y.st.part.phys (Y.st.ord.entry g.1).book))
        (12 * (F.P γ).a Y.st.k)) (reach F.bp (F.P γ) Y.st.k + 1) = _
    rw [hk]
  have hres := box_in_res hS (fun x hx => hdeep x (hg hx))
    (preimage_single_lo hsc _ _) (preimage_single_hi hsc _ _)
    ((QULd.preimage_lo_le_sub _ _ _).trans (sub_le_self _ (Nat.cast_nonneg _)))
  rw [e1]
  exact ⟨hbox.trans e1, hres.1, hres.2⟩

/-- **The windows of the two starts: `WinBoxAt` at clock `0`** (`winBoxAt_single` at `FC.fstartY`). -/
theorem winBoxAt_zero {μ μ' : ℤ → Bool} {ω ω' : Disorder} {e : CD.Key} {Km K : Finset (Fin L)}
    (hne : ∀ i, ((FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)).st.ord.entry i).book.Nonempty)
    (hdeep : ∀ x ∈ Km, ∀ y : Fin L,
      (y : ℤ) ≤ x + ((12 * (F.P γ).a 1 + (reach F.bp (F.P γ) 1 + 1) : ℕ) : ℤ) →
      (x : ℤ) ≤ y + ((12 * (F.P γ).a 1 + (reach F.bp (F.P γ) 1 + 1) : ℕ) : ℤ) → (y : ℤ) ∈ resBox e) :
    WinBoxAt F γ e Km K (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      (FC.fstartY (F.Pr γ ω') (F.n γ) μ' ω' 0 L (F.plus L)) :=
  winBoxAt_single (part_start _ _ _ _ _) (part_start _ _ _ _ _) rfl hne hdeep

/-- **The records of the witness's formal start have nonempty bookings** (GF's start invariant `StartS`,
`SInv.ord`; at a row witness from `LegalRunHyp`). -/
theorem book_wit {par' : I1FRun.Params} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key} {r : QPT1Price.RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j) :
    ∀ i, ((FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)).st.ord.entry i).book.Nonempty := by
  obtain ⟨hu, -, hμ, -⟩ := hW
  obtain ⟨hY, -, -, -⟩ := QUDRSupp.hyp_pr hL hu
  have hμ' : SB.mask (F.n γ) ω = μ := hμ
  subst hμ'
  intro i
  exact ((GF.startS_fstartY hY 0 L (F.plus L)).s.ord i).2.1

end Zero

/-! ## 4. The windows are needed at the clocks `≥ 1` only -/

section Succ
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **The windows at the clocks `1 ≤ k < j + 1`** (`RqT1` without clock `0`). -/
def RqT1s (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop :=
  ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1, 1 ≤ k →
    RqAt (F.Pr γ ω) (F.Pr γ (QPLR.wL e ω)) (Km L e j k) (K L e j k)
      (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k)

/-- **`Km 0` lies `12 a_1 + reach_1 + 1` sites deep in `resBox e`** (relative to `Λ`). -/
def Deep0 (F : RuleFam) (γ : ℝ) (Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop :=
  ∀ L e j, ∀ x ∈ Km L e j 0, ∀ y : Fin L,
    (y : ℤ) ≤ x + ((12 * (F.P γ).a 1 + (reach F.bp (F.P γ) 1 + 1) : ℕ) : ℤ) →
    (x : ℤ) ≤ y + ((12 * (F.P γ).a 1 + (reach F.bp (F.P γ) 1 + 1) : ℕ) : ℤ) → (y : ℤ) ∈ resBox e

/-- **`RqT1` from the windows at the clocks `≥ 1`**: at clock `0` they are proved (`winBoxAt_zero`). -/
theorem rqT1_of_succ {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)} (hd : Deep0 F γ Km) (h : RqT1s F par' γ K Km) :
    RqT1 F par' γ K Km := by
  intro L e r ω H μ j hW hL0 k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact rqAt_of_winBox ω (winBoxAt_zero (book_wit hL hW) (hd L e j))
  · exact h L e r ω H μ j hW hL0 k hk hk1

/-- **QULd's `Km 0` is deep enough** when `12 a_1 + reach_1 + 1 ≤ r0 + p 0`. -/
theorem deep_QULd {r0 : ℕ} {p : ℕ → ℕ}
    (h : 12 * (F.P γ).a 1 + (reach F.bp (F.P γ) 1 + 1) ≤ r0 + p 0) :
    Deep0 F γ (QULd.KmT r0 p (QUGSep.gk F.par)) := by
  intro L e j x hx y h1 h2
  have hx' : x ∈ QULd.inner L (resBox e) (12 * (F.P γ).a 1 + (reach F.bp (F.P γ) 1 + 1)) :=
    QULd.inner_anti h hx
  exact QULd.mem_inner.1 hx' y h1 h2

open QXFinal3 in
/-- At `F3`: `12 a_1 + reach_1 + 1 = 481 ≤ r0 + 40 c_p` for `13 ≤ c_p`. -/
theorem deep_F3 (P : DisorderLaw) (q : Par) (γ : ℝ) {r0 cp : ℕ} (hcp : 13 ≤ cp) :
    Deep0 (F3 P q) γ (QULd.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par)) := by
  apply deep_QULd
  have e : reach (QPConstEx.bpT P.densityBound) (QPConstEx.PT (QPConstEx.epsOf γ)) 1 = 0 := by
    have := QULd.reach_bpT P.densityBound (QPConstEx.epsOf γ) 0
    simpa using this
  show 12 * (QPConstEx.PT (QPConstEx.epsOf γ)).a 1 +
    (reach (QPConstEx.bpT P.densityBound) (QPConstEx.PT (QPConstEx.epsOf γ)) 1 + 1) ≤
    r0 + cp * QPConstEx.aT (0 + 1)
  rw [e]
  show 12 * 40 + (0 + 1) ≤ r0 + cp * 40
  omega

open QXFinal3 in
/-- **`T1RunsPos` at `F3`, QULd's families, with the windows at the clocks `≥ 1` only** (`13 ≤ c_p`): for
rows with `j = 0` no window hypothesis remains. -/
theorem t1RunsPos_F3_s (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) (r0 : ℕ) {cp : ℕ}
    (hcp : 13 ≤ cp)
    (hw : ∀ L e r ω H μ j, RowWit (F3 P q) q.par1 γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
      QULb.CClockFR q.par1 (WT (F3 P q) q.par1 γ ω) ((F3 P q).D L) ω 0
        (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)) H
        (QULd.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) L e j)
        (QULd.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) L e j) k)
    (hl : LocStepR (F3 P q) q.par1 γ (QULd.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))
      (QULd.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par)))
    (hrq : RqT1s (F3 P q) q.par1 γ (QULd.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))
      (QULd.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))) :
    T1RunsPos (F3 P q) q.par1 γ (QULd.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))
      (QULd.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par)) :=
  t1RunsPos_F3 P q hγ r0 cp hw hl
    (rqT1_of_succ (QXFinal.legal_X P.densityBound hγ) (deep_F3 P q γ hcp) hrq)

end Succ


end QULi
