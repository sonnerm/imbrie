import imbrie.QULjCtx
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.I1RLDefs

/-! # QULjBox · the box form of `ctx`: TRUE at every witness with a principal (worker QULj)

Round of 2026-12-07 20:00, Item 3, row `QULj`. Log: `QU_LJ_log.md` §3, finding C1.

`PrinRest.ctx` asks the two collar preimages to be equal as intervals of `ℤ`; its only consumer,
`QPEXB.prin_core`, reads them only through `boxG = boxOf 0 L (preimage …) (reach + 1)`, which is
clipped to `Λ`. The box form holds at every row witness with a principal (positive volume), with no
hypothesis on the history:

* `iterR_agree`, `iterL_agree`: the steps with and without the cells off `Q` agree while the stepped-on
  site is in `Q`; once it leaves `Q` both runs are beyond the same end of `Q`;
* `box_filter`: hence the clipped padded boxes agree (beyond an end of `Q` the end of `Q` is an end of
  `Λ`: `IsPrin` pins `boxG = [lo e + 1, hi e]`);
* **`ctxBox`**: `boxG` computed with the local register at the witness's booking IS the witness's
  `boxG`;
* **`prin_core_box`**: upstream's `QPEXB.prin_core` with the box form in place of `ctx` (same
  conclusion), so a `PrinRest` whose `ctx` field is replaced by `ctxBox` feeds the same chain. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULj

open MBL ImbrieModel PX PX.PW PX.RS PX.RP PX.FC I1WRun QPRun QPT1Def QPT1Price QPRLT1
open I1RLDefs

variable {L : ℕ}

/-! ## 1. Agreement up to the end of `Q` -/

theorem iterR_agree (cells : List PP.Iv) (q : PP.Iv → Bool) (A : ℤ) :
    ∀ (d : ℕ) (h : ℤ), (∀ h', h ≤ h' → h' + 1 ≤ A → ∀ c ∈ cells, c.lo ≤ h' + 1 → h' + 1 ≤ c.hi →
      q c = true) →
      PP.iterR (cells.filter q) d h = PP.iterR cells d h ∨
        (A ≤ PP.iterR (cells.filter q) d h ∧ A ≤ PP.iterR cells d h)
  | 0, _, _ => Or.inl rfl
  | d + 1, h, hq => by
    show PP.iterR (cells.filter q) d (PP.stepR (cells.filter q) h) = PP.iterR cells d (PP.stepR cells h) ∨
      (A ≤ PP.iterR (cells.filter q) d (PP.stepR (cells.filter q) h) ∧
        A ≤ PP.iterR cells d (PP.stepR cells h))
    by_cases hA : h + 1 ≤ A
    · rw [stepR_filter cells q h (hq h le_rfl hA)]
      exact iterR_agree cells q A d (PP.stepR cells h) fun h' hh' =>
        hq h' (le_trans (PP.stepR_gt cells h).le hh')
    · right
      have g1 := PP.stepR_gt (cells.filter q) h
      have g2 := PP.le_iterR (cells.filter q) d (PP.stepR (cells.filter q) h)
      have g3 := PP.stepR_gt cells h
      have g4 := PP.le_iterR cells d (PP.stepR cells h)
      constructor <;> omega

theorem iterL_agree (cells : List PP.Iv) (q : PP.Iv → Bool) (A : ℤ) :
    ∀ (d : ℕ) (l : ℤ), (∀ l', l' ≤ l → A ≤ l' - 1 → ∀ c ∈ cells, c.lo ≤ l' - 1 → l' - 1 ≤ c.hi →
      q c = true) →
      PP.iterL (cells.filter q) d l = PP.iterL cells d l ∨
        (PP.iterL (cells.filter q) d l ≤ A ∧ PP.iterL cells d l ≤ A)
  | 0, _, _ => Or.inl rfl
  | d + 1, l, hq => by
    show PP.iterL (cells.filter q) d (PP.stepL (cells.filter q) l) = PP.iterL cells d (PP.stepL cells l) ∨
      (PP.iterL (cells.filter q) d (PP.stepL (cells.filter q) l) ≤ A ∧
        PP.iterL cells d (PP.stepL cells l) ≤ A)
    by_cases hA : A ≤ l - 1
    · rw [stepL_filter cells q l (hq l le_rfl hA)]
      exact iterL_agree cells q A d (PP.stepL cells l) fun l' hl' =>
        hq l' (le_trans hl' (PP.stepL_lt cells l).le)
    · right
      have g1 := PP.stepL_lt (cells.filter q) l
      have g2 := PP.iterL_le (cells.filter q) d (PP.stepL (cells.filter q) l)
      have g3 := PP.stepL_lt cells l
      have g4 := PP.iterL_le cells d (PP.stepL cells l)
      constructor <;> omega

theorem snap_filter (cells : List PP.Iv) (Q I : PP.Iv)
    (hc : ∀ c ∈ cells, c.Meets I → c.Meets Q) :
    PP.snap (cells.filter fun c => decide (c.Meets Q)) I = PP.snap cells I := by
  have hf : ((cells.filter fun c => decide (c.Meets Q)).filter fun c => decide (c.Meets I)) =
      cells.filter fun c => decide (c.Meets I) := by
    rw [List.filter_filter]
    refine List.filter_congr fun c hcm => ?_
    by_cases hm : c.Meets I
    · simp [hm, hc c hcm hm]
    · simp [hm]
  apply iv_ext
  · show PP.snapLo _ I = PP.snapLo _ I
    unfold PP.snapLo
    rw [hf]
  · show PP.snapHi _ I = PP.snapHi _ I
    unfold PP.snapHi
    rw [hf]

theorem ival_ext {I J : Birth.Geometry.Ival} (h1 : I.lo = J.lo) (h2 : I.hi = J.hi) : I = J := by
  obtain ⟨a, s⟩ := I
  obtain ⟨b, t⟩ := J
  simp only [Birth.Geometry.Ival.hi] at h1 h2
  subst h1
  have : s = t := by omega
  subst this
  rfl

/-! ## 2. The clipped boxes agree -/

/-- **The clipped padded boxes of the two preimages agree**, when the booking `I` lies in
`Q = [lo e + 1, hi e]`, `IsPrin`'s two equations hold for the full preimage, `r ≥ 1`, and `hi e < L`. -/
theorem box_filter (cells : List PP.Iv) (I : PP.Iv) (d r : ℕ) (e : CD.Key) (hr : 1 ≤ r)
    (hI1 : CD.lo e + 1 ≤ I.lo) (hI2 : I.hi ≤ CD.hi e)
    (hlo : CD.lo e + 1 = max ((PP.preimage cells I d).lo - r) 0)
    (hhi : CD.hi e = max (CD.lo e + 1) (min ((PP.preimage cells I d).hi + r) ((L : ℤ) - 1)))
    (hQL : CD.hi e < L) :
    boxOf 0 L (PP.preimage (cells.filter fun c => decide (c.Meets (Qiv e))) I d) r =
      boxOf 0 L (PP.preimage cells I d) r := by
  have hQ : CD.lo e + 1 ≤ CD.hi e := by rw [hhi]; exact le_max_left _ _
  have eQlo : (Qiv e).lo = CD.lo e + 1 := min_eq_left hQ
  have eQhi : (Qiv e).hi = CD.hi e := rfl
  have hIle := I.le
  -- cells meeting `I`, or containing a site of `Q`, meet `Q`
  have hmeet : ∀ c : PP.Iv, ∀ z, CD.lo e + 1 ≤ z → z ≤ CD.hi e → c.lo ≤ z → z ≤ c.hi →
      c.Meets (Qiv e) := fun c z h1 h2 h3 h4 => ⟨by rw [eQhi]; omega, by rw [eQlo]; omega⟩
  have hsnap := snap_filter cells (Qiv e) I fun c _ hm =>
    ⟨by rw [eQhi]; have := hm.1; omega, by rw [eQlo]; have := hm.2; omega⟩
  obtain ⟨hs1, hs2⟩ := snap_le cells I
  have hsl := (PP.snap cells I).le
  set s := PP.snap cells I with hs
  -- the two ends
  have hL1 : (PP.preimage (cells.filter fun c => decide (c.Meets (Qiv e))) I d).lo =
      PP.iterL (cells.filter fun c => decide (c.Meets (Qiv e))) d s.lo := by
    show PP.iterL _ d (PP.snap _ I).lo = _
    rw [hsnap]
  have hH1 : (PP.preimage (cells.filter fun c => decide (c.Meets (Qiv e))) I d).hi =
      PP.iterR (cells.filter fun c => decide (c.Meets (Qiv e))) d s.hi := by
    show PP.iterR _ d (PP.snap _ I).hi = _
    rw [hsnap]
  have hL0 : (PP.preimage cells I d).lo = PP.iterL cells d s.lo := rfl
  have hH0 : (PP.preimage cells I d).hi = PP.iterR cells d s.hi := rfl
  have aL := iterL_agree cells (fun c => decide (c.Meets (Qiv e))) (CD.lo e + 1) d s.lo
    fun l' hl' hA c _ h3 h4 => by
      simp only [decide_eq_true_eq]
      exact hmeet c (l' - 1) hA (by omega) h3 h4
  have aR := iterR_agree cells (fun c => decide (c.Meets (Qiv e))) (CD.hi e) d s.hi
    fun h' hh' hA c _ h3 h4 => by
      simp only [decide_eq_true_eq]
      exact hmeet c (h' + 1) (by omega) hA h3 h4
  rw [← hL1, ← hL0] at aL
  rw [← hH1, ← hH0] at aR
  set J := PP.preimage cells I d with hJ
  set J' := PP.preimage (cells.filter fun c => decide (c.Meets (Qiv e))) I d with hJ'
  -- the clipped left ends agree
  have elo : max (J'.lo - r) 0 = max (J.lo - r) 0 := by
    rcases aL with h | ⟨h1, h2⟩
    · rw [h]
    · have hz : CD.lo e + 1 = 0 := by
        rcases le_total (J.lo - r) 0 with h3 | h3
        · rw [max_eq_right h3] at hlo
          exact hlo
        · rw [max_eq_left h3] at hlo
          omega
      rw [max_eq_right (by omega : J'.lo - (r : ℤ) ≤ 0), max_eq_right (by omega : J.lo - (r : ℤ) ≤ 0)]
  -- the clipped right ends agree
  have ehi : min (J'.hi + r) ((L : ℤ) - 1) = min (J.hi + r) ((L : ℤ) - 1) := by
    rcases aR with h | ⟨h1, h2⟩
    · rw [h]
    · have hm : min (J.hi + r) ((L : ℤ) - 1) ≤ CD.hi e := by rw [hhi]; exact le_max_right _ _
      have hLe : (L : ℤ) - 1 ≤ CD.hi e := by
        rcases le_total (J.hi + r) ((L : ℤ) - 1) with h3 | h3
        · rw [min_eq_left h3] at hm
          omega
        · rw [min_eq_right h3] at hm
          exact hm
      rw [min_eq_right (by omega : (L : ℤ) - 1 ≤ J'.hi + r),
        min_eq_right (by omega : (L : ℤ) - 1 ≤ J.hi + r)]
  apply ival_ext
  · rw [boxOf_lo_eq, boxOf_lo_eq, elo]
  · rw [boxOf_hi_eq, boxOf_hi_eq, elo, ehi]

/-! ## 3. At a row witness with a principal -/

theorem ivOf_lo_nonneg (S : Finset (Fin L)) : 0 ≤ (ivOf S).lo := by
  unfold ivOf
  split
  · simp only
    omega
  · simp only
    omega

theorem ivOf_hi_le (hL : 0 < L) (S : Finset (Fin L)) : (ivOf S).hi ≤ (L : ℤ) - 1 := by
  unfold ivOf
  split
  · rename_i h
    have := (S.max' h).isLt
    simp only
    omega
  · simp only
    omega

section Wit
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- The principal's booking lies in `Q = [lo e + 1, hi e]` (positive volume). -/
theorem book_in_Q (hL : 0 < L) {e : CD.Key} {n : ℕ} {ω : Disorder} {X : State L} {Fr : PP.Reg}
    {i : X.ord.idx} (hi : IsPrin F γ ω e n X Fr i) :
    CD.lo e + 1 ≤ (ivOf (X.part.phys (X.ord.entry i).book)).lo ∧
      (ivOf (X.part.phys (X.ord.entry i).book)).hi ≤ CD.hi e := by
  obtain ⟨hlo, hhi⟩ := prin_box hi
  have hI0 := ivOf_lo_nonneg (X.part.phys (X.ord.entry i).book)
  have hIL := ivOf_hi_le hL (X.part.phys (X.ord.entry i).book)
  obtain ⟨hs1, hs2⟩ := snap_le Fr.cells (ivOf (X.part.phys (X.ord.entry i).book))
  obtain ⟨hp1, hp2⟩ := preimage_le Fr.cells (ivOf (X.part.phys (X.ord.entry i).book))
    (12 * (F.Pr γ ω).a X.k)
  have e1 : (ctxG (F.Pr γ ω) Fr X i).lo =
      (PP.preimage Fr.cells (ivOf (X.part.phys (X.ord.entry i).book)) (12 * (F.Pr γ ω).a X.k)).lo := rfl
  have e2 : (ctxG (F.Pr γ ω) Fr X i).hi =
      (PP.preimage Fr.cells (ivOf (X.part.phys (X.ord.entry i).book)) (12 * (F.Pr γ ω).a X.k)).hi := rfl
  rw [e1] at hlo
  rw [e2] at hhi
  constructor
  · rw [hlo]
    exact max_le (by omega) hI0
  · rw [hhi]
    refine le_trans ?_ (le_max_right _ _)
    exact le_min (by omega) hIL

/-- **The box form of `ctx`** (TRUE at every row witness with a principal, positive volume): the box
`boxG` computed with the LOCAL register at the witness's booking is the witness's `boxG`. -/
theorem ctxBox (hsch : ∀ m, (F.P γ).a m = F.par.a m) :
    ∀ L e n r ω H μ j, 0 < L → RowWit F par' γ L e r ω H μ j →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
      boxG F.bp (F.Pr γ ω) 0
          (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F
          (runT F par' γ L ω μ H j).Y.st i =
        boxG F.bp (F.Pr γ ω) 0 (runT F par' γ L ω μ H j).F (runT F par' γ L ω μ H j).Y.st i := by
  intro L e n r ω H μ j hL hW i hi
  have hJ : jOf F.par e = j := jOf_eq ((hsch _).symm.trans hW.2.2.2.2.1)
  obtain ⟨hlo, hhi⟩ := prin_box hi
  obtain ⟨-, hQL⟩ := qiv_in_of_prin hL hi
  obtain ⟨hI1, hI2⟩ := book_in_Q hL hi
  rw [hJ]
  show boxOf 0 L (PP.preimage (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) j).F.cells _ _) _ =
    boxOf 0 L (PP.preimage (runT F par' γ L ω μ H j).F.cells _ _) _
  rw [cells_runL hW]
  exact box_filter _ _ _ _ e (by omega) hI1 hI2 hlo hhi hQL

end Wit

/-! ## 4. The consumer with the box form -/

/-- **`QPEXB.prin_core` with the box form of `ctx`** (same conclusion): selection and the box transfer
along a `LocIso`, given that `boxG` read with the second register at the first state's booking is
the first state's `boxG`. -/
theorem prin_core_box {K : Finset (Fin L)} {Y Y' : GState L} (e : LocIso K Y Y') {X X' : State L}
    (hX : Y.st = X) (hX' : Y'.st = X') (P P' : PX.Params) (bp : BoxPar) (o : ℤ) (R R' : PP.Reg)
    (ha : P'.a = P.a) (hb : P'.b = P.b) (hreach : ∀ k, reach bp P' k = reach bp P k)
    (i : X.ord.idx) (hiK : insert (X.ord.entry i).anchor (X.part.phys (X.ord.entry i).book) ⊆ K)
    (hsel : i ∈ Weak.sel P X) (hfin : (Weak.selSet P' X').Finite)
    (hbox : boxG bp P o R' X i = boxG bp P o R X i) :
    ∃ i' : X'.ord.idx, i' ∈ Weak.sel P' X' ∧ (X'.ord.entry i').grade = (X.ord.entry i).grade ∧
      boxG bp P' o R' X' i' = boxG bp P o R X i ∧
      X'.part.phys (X'.ord.entry i').book = X.part.phys (X.ord.entry i).book := by
  subst hX hX'
  set io : I1RLDefs.OSub K Y := ⟨i, hiK⟩ with hio
  have hk : Y'.st.k = Y.st.k := e.k_eq
  have hbk : Y'.st.part.phys (Y'.st.ord.entry (e.eo io).1).book =
      Y.st.part.phys (Y.st.ord.entry i).book := e.eo_book io
  have hg : (Y'.st.ord.entry (e.eo io).1).grade = (Y.st.ord.entry i).grade := e.eo_grade io
  have hselS : i ∈ Weak.selSet P Y.st := by
    unfold Weak.sel at hsel
    split_ifs at hsel with hf
    · exact (Set.Finite.mem_toFinset hf).1 hsel
    · simp at hsel
  refine ⟨(e.eo io).1, ?_, hg, ?_, hbk⟩
  · unfold Weak.sel
    simp only [hfin, ↓reduceDIte, Set.Finite.mem_toFinset]
    show P'.a Y'.st.k ≤ _ ∧ _ < P'.b Y'.st.k
    rw [ha, hb, hk, hg]
    exact hselS
  · rw [← hbox]
    unfold boxG ctxG
    rw [hbk, hk, ha, hreach]

end QULj
