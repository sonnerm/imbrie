import imbrie.QULjBvol
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QULjCtx · `PrinRestD.ctx`: the collar preimage in the two registers (worker QULj)

Round of 2026-12-07 20:00, Item 3, row `QULj`. Log: `QU_LJ_log.md` §3.

**The registers.** Both completed runs start at PX clock `1` with the empty register and clock-sorted
histories, so their formal registers are upstream's `I1Geom.fReg` of their histories
(`GF.kF_wRunC`). At a row witness the local history is `(H|_Q)_{< j+1}` (`decH_of_rowWit`), and for the
admissible witness history `fReg (H|_Q) j` has exactly the stored cells of `fReg H j` meeting `Q`, in
order (`I1HistLoc.fReg_restrict`): **`cells_runL`**. So the local register lacks exactly the stored
cells that do not meet `Q = Qiv e`.

**Preimage locality (`preimage_filter`).** Dropping the cells that do not meet `Q` does not change
`PP.preimage cells I d` as soon as every stored cell meeting the (full) preimage meets `Q`: the snap
reads the cells meeting `I`, the `d` steps read the cell containing the next site, all inside the
preimage (`find?_filter_of`, `stepR_filter`, `iterR_filter`, and the left twins).

**Verdict on `ctx` (finding C1 of the log).** As typed, `ctx` asks the two preimages to be equal as
intervals of `ℤ`. That holds
* **`ctx_of_cells`**: whenever every stored cell of the witness's register meeting the principal's
  collar preimage meets `Q` (hypothesis `CtxCells`), in particular
* **`ctxCells_interior`**: at every interior key (`0 ≤ lo e`, `hi e + 1 < L`): then the preimage lies
  inside `Q` (the principal's box `boxG = Q` is the preimage padded by `reach + 1 ≥ 1`, unclipped);
* **`ctxCells_zero`**: at step `j = 0` (both registers are empty).
At a key clipped by an end of `Λ` the preimage may leave `Λ`, and a stored cell lying entirely outside
`Λ` (the guard of an admissible birth outside `Λ`, as in `QULjGate`) is in the witness's register but
not in the local one: the two preimages then differ beyond the end of `Λ` (`preimage_differs` shows
the mechanism on the interval level). Conditional on such a row witness (none is known in Lean), `ctx`
is false as typed there; what `QPEXB.prin_core` reads from it is only `boxG`, which is clipped to `Λ`.

Also here: `qiv_in_of_prin` (a principal puts the key inside `Λ` at `0 < L`) and **`bvol_prin`**
(`GateRestD.bvol` at witnesses with a principal). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULj

open ImbrieModel PX PX.RS PX.RP PX.FC QPRun QPT1Def QPT1Price QPRLT1

variable {L : ℕ}

/-! ## 1. Preimage locality -/

theorem iv_ext {I J : PP.Iv} (h1 : I.lo = J.lo) (h2 : I.hi = J.hi) : I = J := by
  obtain ⟨a, b, _⟩ := I
  obtain ⟨c, d, _⟩ := J
  simp only at h1 h2
  subst h1 h2
  rfl

theorem find?_filter_of {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) → (l.filter q).find? p = l.find? p
  | [], _ => rfl
  | x :: l, h => by
    have ih := find?_filter_of p q l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases hp : p x = true
    · have hq := h x List.mem_cons_self hp
      simp [hq, hp]
    · by_cases hq : q x = true
      · simp [hq, hp, ih]
      · simp [hq, hp, ih]

theorem stepR_filter (cells : List PP.Iv) (q : PP.Iv → Bool) (h : ℤ)
    (hq : ∀ c ∈ cells, c.lo ≤ h + 1 → h + 1 ≤ c.hi → q c = true) :
    PP.stepR (cells.filter q) h = PP.stepR cells h := by
  unfold PP.stepR
  rw [find?_filter_of _ q cells (fun c hc hp => by
    simp only [decide_eq_true_eq] at hp
    exact hq c hc hp.1 hp.2)]

theorem stepL_filter (cells : List PP.Iv) (q : PP.Iv → Bool) (l : ℤ)
    (hq : ∀ c ∈ cells, c.lo ≤ l - 1 → l - 1 ≤ c.hi → q c = true) :
    PP.stepL (cells.filter q) l = PP.stepL cells l := by
  unfold PP.stepL
  rw [find?_filter_of _ q cells (fun c hc hp => by
    simp only [decide_eq_true_eq] at hp
    exact hq c hc hp.1 hp.2)]

theorem iterR_filter (cells : List PP.Iv) (q : PP.Iv → Bool) :
    ∀ (d : ℕ) (h : ℤ), (∀ c ∈ cells, ∀ z, h < z → z ≤ PP.iterR cells d h → c.lo ≤ z → z ≤ c.hi →
      q c = true) → PP.iterR (cells.filter q) d h = PP.iterR cells d h
  | 0, _, _ => rfl
  | d + 1, h, hq => by
    show PP.iterR (cells.filter q) d (PP.stepR (cells.filter q) h) = PP.iterR cells d (PP.stepR cells h)
    have h1 := PP.stepR_gt cells h
    have h2 := PP.le_iterR cells d (PP.stepR cells h)
    have hs : PP.stepR (cells.filter q) h = PP.stepR cells h :=
      stepR_filter cells q h fun c hc hl hh => hq c hc (h + 1) (by omega)
        (show h + 1 ≤ PP.iterR cells d (PP.stepR cells h) by omega) hl hh
    rw [hs]
    exact iterR_filter cells q d (PP.stepR cells h) fun c hc z hz1 hz2 hl hh =>
      hq c hc z (lt_trans h1 hz1) hz2 hl hh

theorem iterL_filter (cells : List PP.Iv) (q : PP.Iv → Bool) :
    ∀ (d : ℕ) (l : ℤ), (∀ c ∈ cells, ∀ z, PP.iterL cells d l ≤ z → z < l → c.lo ≤ z → z ≤ c.hi →
      q c = true) → PP.iterL (cells.filter q) d l = PP.iterL cells d l
  | 0, _, _ => rfl
  | d + 1, l, hq => by
    show PP.iterL (cells.filter q) d (PP.stepL (cells.filter q) l) = PP.iterL cells d (PP.stepL cells l)
    have h1 := PP.stepL_lt cells l
    have h2 := PP.iterL_le cells d (PP.stepL cells l)
    have hs : PP.stepL (cells.filter q) l = PP.stepL cells l :=
      stepL_filter cells q l fun c hc hl hh => hq c hc (l - 1)
        (show PP.iterL cells d (PP.stepL cells l) ≤ l - 1 by omega) (by omega) hl hh
    rw [hs]
    exact iterL_filter cells q d (PP.stepL cells l) fun c hc z hz1 hz2 hl hh =>
      hq c hc z hz1 (lt_trans hz2 h1) hl hh

theorem snap_le (cells : List PP.Iv) (I : PP.Iv) :
    (PP.snap cells I).lo ≤ I.lo ∧ I.hi ≤ (PP.snap cells I).hi :=
  ⟨PP.foldl_min_le _ _, PP.le_foldl_max _ _⟩

theorem preimage_le (cells : List PP.Iv) (I : PP.Iv) (d : ℕ) :
    (PP.preimage cells I d).lo ≤ (PP.snap cells I).lo ∧
      (PP.snap cells I).hi ≤ (PP.preimage cells I d).hi :=
  ⟨PP.iterL_le cells d _, PP.le_iterR cells d _⟩

/-- **Preimage locality**: dropping the stored cells that do not meet `Q` does not change the
preimage, when every stored cell meeting the preimage meets `Q`. -/
theorem preimage_filter (cells : List PP.Iv) (Q I : PP.Iv) (d : ℕ)
    (hc : ∀ c ∈ cells, c.Meets (PP.preimage cells I d) → c.Meets Q) :
    PP.preimage (cells.filter fun c => decide (c.Meets Q)) I d = PP.preimage cells I d := by
  obtain ⟨hs1, hs2⟩ := snap_le cells I
  obtain ⟨hp1, hp2⟩ := preimage_le cells I d
  have hI := I.le
  have hsnap : PP.snap (cells.filter fun c => decide (c.Meets Q)) I = PP.snap cells I := by
    have hf : ((cells.filter fun c => decide (c.Meets Q)).filter fun c => decide (c.Meets I)) =
        cells.filter fun c => decide (c.Meets I) := by
      rw [List.filter_filter]
      refine List.filter_congr fun c hcm => ?_
      by_cases hm : c.Meets I
      · have : c.Meets Q := hc c hcm ⟨by have := hm.1; omega, by have := hm.2; omega⟩
        simp [hm, this]
      · simp [hm]
    apply iv_ext
    · show PP.snapLo _ I = PP.snapLo _ I
      unfold PP.snapLo
      rw [hf]
    · show PP.snapHi _ I = PP.snapHi _ I
      unfold PP.snapHi
      rw [hf]
  apply iv_ext
  · show PP.iterL _ d (PP.snap _ I).lo = PP.iterL cells d (PP.snap cells I).lo
    rw [hsnap]
    refine iterL_filter cells _ d _ fun c hcm z hz1 hz2 hl hh => ?_
    have : c.Meets Q := hc c hcm ⟨by
      show c.lo ≤ PP.iterR cells d (PP.snap cells I).hi
      have := PP.le_iterR cells d (PP.snap cells I).hi
      have := (PP.snap cells I).le
      omega, by show PP.iterL cells d (PP.snap cells I).lo ≤ c.hi; omega⟩
    simp [this]
  · show PP.iterR _ d (PP.snap _ I).hi = PP.iterR cells d (PP.snap cells I).hi
    rw [hsnap]
    refine iterR_filter cells _ d _ fun c hcm z hz1 hz2 hl hh => ?_
    have : c.Meets Q := hc c hcm ⟨by show c.lo ≤ PP.iterR cells d (PP.snap cells I).hi; omega, by
      show PP.iterL cells d (PP.snap cells I).lo ≤ c.hi
      have := PP.iterL_le cells d (PP.snap cells I).lo
      have := (PP.snap cells I).le
      omega⟩
    simp [this]

/-- **The mechanism of finding C1 at the interval level**: a stored cell `[2, 4]` that does not meet
`Q` changes the `3`-step preimage of `{0}` (right end `5` with the cell, `3` without). -/
theorem preimage_differs :
    (PP.preimage [⟨2, 4, by norm_num⟩] ⟨0, 0, le_rfl⟩ 3).hi = 5 ∧
      (PP.preimage [] ⟨0, 0, le_rfl⟩ 3).hi = 3 := by
  constructor <;> rfl

/-! ## 2. The registers of the two runs -/

section Reg
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

theorem F_runT (L : ℕ) (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist)
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (j : ℕ) :
    (runT F par' γ L ω μ H j).F = I1Geom.fReg F.par H j ∧ (runT F par' γ L ω μ H j).Y.st.k = j + 1 :=
  ⟨(GF.kF_wRunC (par := par') (W := WT F par' γ ω) (D := F.D L) (ω := ω) (o := 0)
      (Y0 := fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) (F0 := I1Geom.reg0) rfl rfl hs j).2,
    (GF.kF_wRunC (par := par') (W := WT F par' γ ω) (D := F.D L) (ω := ω) (o := 0)
      (Y0 := fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) (F0 := I1Geom.reg0) rfl rfl hs j).1⟩

theorem F_runL (L : ℕ) (e : CD.Key) (r : RowKey) (x : coords e → ℝ) (j : ℕ) :
    (runL F par' γ L e r x j).F = I1Geom.fReg F.par (decH r.1) j :=
  F_runT (F := F) (par' := par') (γ := γ) L (ofBox e x) (maskL e r) (decH r.1) (decH_sorted r.1) j |>.1

theorem fReg_before (par : PP.RegParams) (X : I1Hist.Hist) (j : ℕ) :
    I1Geom.fReg par (PX.FH.Hist.before X (j + 1)) j = I1Geom.fReg par X j := by
  unfold I1Geom.fReg PX.FH.Hist.before
  rw [List.filter_filter]
  congr 1
  refine List.filter_congr fun β _ => ?_
  by_cases h : β.k < j
  · simp [h, Nat.lt_succ_of_lt h]
  · simp [h]

/-- **At a row witness the local register has exactly the witness's stored cells meeting `Q`**, in
order (`I1HistLoc.fReg_restrict` at the admissible witness history). -/
theorem cells_runL {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j) :
    (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) j).F.cells =
      (runT F par' γ L ω μ H j).F.cells.filter fun c => decide (c.Meets (Qiv e)) := by
  have hA := (GF.adm_of_admC hW.2.1).1
  rw [F_runL, decH_of_rowWit hW, fReg_before, (F_runT L ω μ H hA.1 j).1]
  exact (I1HistLoc.fReg_restrict hA (Qiv e) j).2

end Reg

/-! ## 3. `ctx` -/

section Ctx
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **The locality hypothesis of `ctx`**: at a row witness with a principal, every stored cell of the
witness's register meeting the principal's collar preimage meets `Q = Qiv e`. -/
def CtxCells (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e n r ω H μ j, RowWit F par' γ L e r ω H μ j →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
      ∀ c ∈ (runT F par' γ L ω μ H j).F.cells,
        c.Meets (PP.preimage (runT F par' γ L ω μ H j).F.cells
          (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * (F.Pr γ ω).a (runT F par' γ L ω μ H j).Y.st.k)) → c.Meets (Qiv e)

/-- **The field `QULd.PrinRestD.ctx` from `CtxCells`.** -/
theorem ctx_of_cells (hsch : ∀ m, (F.P γ).a m = F.par.a m) (hC : CtxCells F par' γ) :
    ∀ L e n r ω H μ j, RowWit F par' γ L e r ω H μ j →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
      PP.preimage (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F.cells
          (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * (F.Pr γ ω).a (runT F par' γ L ω μ H j).Y.st.k) =
        PP.preimage (runT F par' γ L ω μ H j).F.cells
          (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * (F.Pr γ ω).a (runT F par' γ L ω μ H j).Y.st.k) := by
  intro L e n r ω H μ j hW i hi
  have hJ : jOf F.par e = j := jOf_eq ((hsch _).symm.trans hW.2.2.2.2.1)
  rw [hJ, cells_runL hW]
  exact preimage_filter _ _ _ _ (hC L e n r ω H μ j hW i hi)

/-! ### When `CtxCells` holds -/

theorem boxOf_lo_eq (L : ℕ) (J : PP.Iv) (r : ℕ) : (boxOf 0 L J r).lo = max (J.lo - r) 0 := by
  simp [boxOf, Birth.Geometry.Ival.clip, Birth.Geometry.Ival.ofEnds, absIv, Birth.Geometry.Ival.pad]

theorem ofEnds_hi' (a b : ℤ) : (Birth.Geometry.Ival.ofEnds a b).hi = max a b := by
  simp only [Birth.Geometry.Ival.ofEnds, Birth.Geometry.Ival.hi]
  rcases le_total a b with h | h
  · rw [max_eq_right h, Int.toNat_of_nonneg (by omega)]
    ring
  · rw [max_eq_left h, Int.toNat_eq_zero.2 (by omega)]
    simp

theorem boxOf_hi_eq (L : ℕ) (J : PP.Iv) (r : ℕ) :
    (boxOf 0 L J r).hi = max (max (J.lo - r) 0) (min (J.hi + r) ((L : ℤ) - 1)) := by
  have hJ := J.le
  show (Birth.Geometry.Ival.clip 0 L ((absIv 0 J).pad r)).hi = _
  unfold Birth.Geometry.Ival.clip
  rw [ofEnds_hi']
  have e1 : ((absIv 0 J).pad r).lo = J.lo - r := by
    simp [absIv, Birth.Geometry.Ival.pad, Birth.Geometry.Ival.ofEnds]
  have e2 : ((absIv 0 J).pad r).hi = J.hi + r := by
    simp only [absIv, Birth.Geometry.Ival.pad, Birth.Geometry.Ival.hi, Birth.Geometry.Ival.ofEnds,
      zero_add]
    push_cast
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  rw [e1, e2]
  simp

/-- The principal's box, read off `IsPrin`: `lo e + 1 = max (J.lo − r) 0` and
`hi e = max (lo e + 1) (min (J.hi + r) (L − 1))`, `J` the collar preimage, `r = reach + 1`. -/
theorem prin_box {e : CD.Key} {n : ℕ} {ω : Disorder} {X : State L} {Fr : PP.Reg} {i : X.ord.idx}
    (hi : IsPrin F γ ω e n X Fr i) :
    CD.lo e + 1 = max ((ctxG (F.Pr γ ω) Fr X i).lo - (reach F.bp (F.Pr γ ω) X.k + 1 : ℕ)) 0 ∧
      CD.hi e = max (CD.lo e + 1)
        (min ((ctxG (F.Pr γ ω) Fr X i).hi + (reach F.bp (F.Pr γ ω) X.k + 1 : ℕ)) ((L : ℤ) - 1)) := by
  have h1 := hi.2.2.1
  have h2 := hi.2.2.2
  unfold boxG at h1 h2
  rw [boxOf_lo_eq] at h1
  rw [boxOf_hi_eq] at h2
  refine ⟨h1.symm, ?_⟩
  rw [← h2, ← h1]

/-- **At an interior key the collar preimage lies inside `Q`**, so `CtxCells` holds there. -/
theorem ctx_sub_of_interior {e : CD.Key} {n : ℕ} {ω : Disorder} {X : State L} {Fr : PP.Reg}
    {i : X.ord.idx} (hi : IsPrin F γ ω e n X Fr i) (h0 : 0 ≤ CD.lo e) (h1 : CD.hi e + 1 < L) :
    (Qiv e).lo ≤ (ctxG (F.Pr γ ω) Fr X i).lo ∧ (ctxG (F.Pr γ ω) Fr X i).hi ≤ (Qiv e).hi := by
  obtain ⟨hl, hh⟩ := prin_box hi
  have hQlo : (Qiv e).lo ≤ CD.lo e + 1 := min_le_left _ _
  have hQhi : (Qiv e).hi = CD.hi e := rfl
  constructor
  · rcases le_total ((ctxG (F.Pr γ ω) Fr X i).lo - (reach F.bp (F.Pr γ ω) X.k + 1 : ℕ)) 0 with h | h
    · rw [max_eq_right h] at hl
      omega
    · rw [max_eq_left h] at hl
      omega
  · rw [hQhi]
    have hm : min ((ctxG (F.Pr γ ω) Fr X i).hi + (reach F.bp (F.Pr γ ω) X.k + 1 : ℕ)) ((L : ℤ) - 1) ≤
        CD.hi e := by
      rw [hh]
      exact le_max_right _ _
    rcases le_total ((ctxG (F.Pr γ ω) Fr X i).hi + (reach F.bp (F.Pr γ ω) X.k + 1 : ℕ))
      ((L : ℤ) - 1) with h | h
    · rw [min_eq_left h] at hm
      omega
    · rw [min_eq_right h] at hm
      omega

/-- **`CtxCells` holds at interior keys** (`0 ≤ lo e`, `hi e + 1 < L`). -/
theorem ctxCells_interior :
    ∀ L e n r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 ≤ CD.lo e → CD.hi e + 1 < L →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
      ∀ c ∈ (runT F par' γ L ω μ H j).F.cells,
        c.Meets (PP.preimage (runT F par' γ L ω μ H j).F.cells
          (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * (F.Pr γ ω).a (runT F par' γ L ω μ H j).Y.st.k)) → c.Meets (Qiv e) := by
  intro L e n r ω H μ j _ h0 h1 i hi c _ hc
  obtain ⟨hs1, hs2⟩ := ctx_sub_of_interior hi h0 h1
  have := (Qiv e).le
  exact ⟨le_trans hc.1 hs2, le_trans hs1 hc.2⟩

/-- **`CtxCells` holds at step `0`**: the witness's register at clock `0` has no stored cell. -/
theorem ctxCells_zero :
    ∀ L e n r ω H μ, RowWit F par' γ L e r ω H μ 0 →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H 0).Y.st (runT F par' γ L ω μ H 0).F i →
      ∀ c ∈ (runT F par' γ L ω μ H 0).F.cells, c.Meets (Qiv e) := by
  intro L e n r ω H μ _ i _ c hc
  exact absurd hc List.not_mem_nil

/-! ## 4. `bvol` at witnesses with a principal -/

theorem ivOf_lo_le (hL : 0 < L) (S : Finset (Fin L)) : (ivOf S).lo ≤ (L : ℤ) - 1 := by
  unfold ivOf
  split
  · rename_i h
    have := (S.min' h).isLt
    simp only
    omega
  · simp only
    omega

/-- **A principal puts the key inside `Λ`** (at positive volume): `0 ≤ lo e + 1 ≤ hi e < L`. -/
theorem qiv_in_of_prin (hL : 0 < L) {e : CD.Key} {n : ℕ} {ω : Disorder} {X : State L}
    {Fr : PP.Reg} {i : X.ord.idx} (hi : IsPrin F γ ω e n X Fr i) :
    0 ≤ (Qiv e).lo ∧ (Qiv e).hi < L := by
  obtain ⟨hl, hh⟩ := prin_box hi
  have hJ : (ctxG (F.Pr γ ω) Fr X i).lo ≤ (L : ℤ) - 1 := by
    unfold ctxG
    obtain ⟨hp1, -⟩ := preimage_le Fr.cells (ivOf (X.part.phys (X.ord.entry i).book))
      (12 * (F.Pr γ ω).a X.k)
    obtain ⟨hs1, -⟩ := snap_le Fr.cells (ivOf (X.part.phys (X.ord.entry i).book))
    have := ivOf_lo_le hL (X.part.phys (X.ord.entry i).book)
    omega
  have h0 : 0 ≤ CD.lo e + 1 := by rw [hl]; exact le_max_right _ _
  have hle : CD.lo e + 1 ≤ CD.hi e := by rw [hh]; exact le_max_left _ _
  have hlt : CD.hi e < L := by
    rw [hh]
    refine max_lt ?_ (lt_of_le_of_lt (min_le_right _ _) (by omega))
    rw [hl]
    refine max_lt (by omega) (by omega)
  have eQ : (Qiv e).lo = CD.lo e + 1 := min_eq_left hle
  exact ⟨by rw [eQ]; exact h0, hlt⟩

/-- **`GateRestD.bvol` at every row witness with a principal** (positive volume). -/
theorem bvol_prin :
    ∀ L e n r ω H μ j, 0 < L → RowWit F par' γ L e r ω H μ j →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
    ∀ β ∈ (H.restrict (Qiv e)).before (j + 1),
      (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e → (clip L β.B).Nonempty := by
  intro L e n r ω H μ j hL hW i hi
  obtain ⟨h0, h1⟩ := qiv_in_of_prin hL hi
  exact bvol_in L e r ω H μ j hW h0 h1

end Ctx

end QULj
