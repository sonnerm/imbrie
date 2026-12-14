import imbrie.QULaRefute
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPT1PriceCount
import imbrie.QPRLT1
import imbrie.QPConstExFam
import imbrie.QPConstExGeom
import imbrie.QXFinal3

/-! # QULaWit · a concrete failing row witness at `F3`: `T1Runs`, `T1Loc` and `Remaining3L` are false
(worker QULa)

Round of 2026-12-07 19:00, item 3 (root locality), defect F0 of `QU_GSEP_log.md`. Log `QU_LA_log.md`.

For EVERY disorder law `P`, parameter record `q`, filter `par'` and coupling `γ`, an explicit row
witness of the family `F3 P q` (`rowWit_W`) of the shape of `QULaRefute`:

* volume `L = 647`, key `e = (a_1, lo, hi) = (40, 5, 6)` (collared box `[5, 6]`, `Q = {6}`);
* sample `ωW`: `Γ_z = 1` at every `z ≠ 5`, `Γ_5 = 0`, no field, no bond (unit; the mask is SOFT at the
  collar site `5` only);
* history `HW = [β]`, one birth of clock 0: `C = [326, 326]`, `B = Clos_0(C) = [6, 646]` (collar
  `⌈K_0 a_0⌉ = 320` on each side), `S` = G5's guard of `B` on the state after the completed pass of
  clock 0 (`SW`, `5 ≤ S.lo`, `S.hi ≤ 646`). (A1)–(A5) hold (`admC_W`); the box of `β` leaves `Q`, so
  `BirthTestsIn` asks nothing (`birthTests_W`).

Hence, by `QULaRefute.not_t1Runs_of_wit`: **`QPLR.T1Runs (F3 P q) par' γ K Km` is false for all
`P, q, par', γ, K, Km`** (`not_t1Runs_F3`), so is `QPLR.T1Loc` (`not_t1Loc_F3`) and QUGSep's
`T1LocG`, `T1LocW`; and **`QPLR.Remaining3L P q` is false for all `P, q`** (`not_remaining3L`; its
field `t1loc` at any coupling of the range, which is nonempty by `S_pos`), as are QUGSep's
`Remaining3LG`, `Remaining3LW`, `Remaining3LS`. RLV's step hypothesis at clock 0 between the two
formal runs is false at this witness too (`not_hst_rlv_F3`).

Nothing is assumed: no hypothesis, no `sorry`. The fields `prin`, `gate`, `t2_rl` of
`QXFinal3.Remaining3` (the consumers of `T1Loc`, `T2Loc`) are NOT refuted here. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULa

open MBL ImbrieModel PX PX.PW PX.RS PX.SB PX.FH PX.RP I1WRun PX.FC QPRun
open QPT1Def QPT1Price QPT1PriceCount QPRLT1

/-! ## 1. Generic facts -/

section Generic
variable {L : ℕ}

theorem sub_guardIv {Z : GState L} {R : PP.Reg} (hR : R.cells = []) (B : PP.Iv) :
    B.Sub (guardIv Z R B) := by
  unfold guardIv
  rw [hR]
  show (hullS (PP.snap [] B) (asgSites Z B)).lo ≤ B.lo ∧ B.hi ≤ (hullS (PP.snap [] B) (asgSites Z B)).hi
  unfold hullS
  split_ifs with hne
  · exact ⟨min_le_left _ _, le_max_left _ _⟩
  · exact ⟨le_refl _, le_refl _⟩

theorem ivOf_hi_le {T : Finset (Fin L)} (hT : T.Nonempty) : (ivOf T).hi ≤ (L : ℤ) - 1 := by
  unfold ivOf
  split_ifs
  exact (by have := (T.max' hT).isLt; omega : (((T.max' hT).val : ℕ) : ℤ) ≤ (L : ℤ) - 1)

theorem guardIv_hi_le {Z : GState L} {R : PP.Reg} (hR : R.cells = []) {B : PP.Iv} {x : ℤ}
    (hB : B.hi ≤ x) (hL : (L : ℤ) - 1 ≤ x) : (guardIv Z R B).hi ≤ x := by
  unfold guardIv
  rw [hR]
  show (hullS (PP.snap [] B) (asgSites Z B)).hi ≤ x
  unfold hullS
  split_ifs with hne
  · exact max_le hB ((ivOf_hi_le hne).trans hL)
  · exact hB

theorem mem_boxOf_sites {J : PP.Iv} {r : ℕ} {z : ℤ} (h1 : J.lo ≤ z) (h2 : z ≤ J.hi) (h3 : 0 ≤ z)
    (h4 : z + 1 ≤ (L : ℤ)) : z ∈ (boxOf 0 L J r).sites := by
  have := J.le
  simp only [boxOf, Birth.Geometry.Ival.clip, absIv, Birth.Geometry.Ival.pad,
    Birth.Geometry.Ival.sites, Birth.Geometry.Ival.ofEnds, Birth.Geometry.Ival.hi, Finset.mem_Icc]
  omega

theorem iterL_nil (d : ℕ) (l : ℤ) : PP.iterL [] d l = l - d := by
  induction d generalizing l with
  | zero => simp [PP.iterL]
  | succ d ih =>
    show PP.iterL [] d (PP.stepL [] l) = _
    rw [ih]
    simp only [PP.stepL, List.find?_nil]
    push_cast
    ring

theorem iterR_nil (d : ℕ) (h : ℤ) : PP.iterR [] d h = h + d := by
  induction d generalizing h with
  | zero => simp [PP.iterR]
  | succ d ih =>
    show PP.iterR [] d (PP.stepR [] h) = _
    rw [ih]
    simp only [PP.stepR, List.find?_nil]
    push_cast
    ring

theorem iv_ext {I J : PP.Iv} (h1 : I.lo = J.lo) (h2 : I.hi = J.hi) : I = J := by
  obtain ⟨a, b, _⟩ := I
  obtain ⟨c, d, _⟩ := J
  simp only at h1 h2
  subst h1 h2
  rfl

end Generic

/-! ## 2. The witness -/

section F3
open QPConstEx QXFinal3

variable (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ)

/-- The witness sample: `Γ_z = 1` for `z ≠ 5`, `Γ_5 = 0`; no field, no bond. -/
def ωW : Disorder := (fun _ => 0, fun z => if z = 5 then 0 else 1, fun _ => 0)

/-- The key: scale `a_1 = 40`, collared box `[5, 6]` (`lo e = 5`, `Q = {6}`). -/
def eW : CD.Key := (40, 5, 6)

/-- The volume. -/
abbrev LW : ℕ := 647

/-- The waiting interval of the birth. -/
def CW : PP.Iv := ⟨326, 326, le_refl _⟩

/-- The quantum interval of the birth: `Clos_0(C) = C ± 320`. -/
def BW : PP.Iv := ⟨6, 646, by norm_num⟩

/-- The witness's mask (the rule's hard mask of `ωW`). -/
abbrev μW : ℤ → Bool := SB.mask ((F3 P q).n γ) ωW

/-- The witness's start (canonical start at `μW`). -/
abbrev Y0W : GState LW :=
  FC.fstartY ((F3 P q).Pr γ ωW) ((F3 P q).n γ) (μW P q γ) ωW 0 LW ((F3 P q).plus LW)

/-- The witness's run parameters. -/
abbrev WW : WPar := WT (F3 P q) par' γ ωW

/-- The state of the witness's completed run at clock 0 (any history). -/
abbrev X0W : WSt LW :=
  wRunC par' (WW P q par' γ) ((F3 P q).D LW) ωW 0 (Y0W P q γ) I1Geom.reg0 [] 0

/-- **The guard of the birth**: G5's guard of `BW` on the state after the completed pass of clock 0,
with the (empty) register of clock 0. -/
def SW : PP.Iv := guardIv (wPassC par' (WW P q par' γ) (X0W P q par' γ)) (X0W P q par' γ).F BW

/-- **The birth**: clock `0`, `(CW, BW, SW)`. -/
def βW : BirthRec := ⟨0, CW, BW, SW P q par' γ⟩

/-- **The history**: one birth. -/
abbrev HW : I1Hist.Hist := [βW P q par' γ]

/-- **The row key** read off the witness. -/
def rW : RowKey := (locKey (Qiv eW) (0 + 1) (HW P q par' γ), maskQ eW (μW P q γ), ∅, ∅)

theorem τ_pos : 0 < ((F3 P q).n γ).τ0 := τT_pos _

theorem bpτ_le : (F3 P q).bp.τ0 ≤ 1 := (τT_le _).trans (by norm_num)

/-- **The witness's mask is soft at the collar site `5`.** -/
theorem μW_five : μW P q γ 5 = false := by
  show decide (((F3 P q).n γ).τ0 ≤ |transverse ωW 5|) = false
  have h0 : transverse ωW 5 = 0 := by simp [transverse, ωW]
  rw [h0, abs_zero]
  exact decide_eq_false (not_le.2 (τ_pos P q γ))

theorem unitBox_W : AJGood.UnitBox ωW := by
  refine ⟨fun z => ?_, fun x => ?_, fun x => ?_⟩
  · simp only [transverse, ωW]
    split_ifs <;> norm_num
  · simp [field, ωW]
  · simp [bond, ωW]

theorem K_F3 : 2 ≤ PX.SB.K ((F3 P q).P γ) := by
  show 2 ≤ aT 1 - 1
  decide

/-- `5 ≤ S.lo`: the guard does not reach below the soft site `5` (`QULaMech`). -/
theorem SW_lo : (5 : ℤ) ≤ (SW P q par' γ).lo :=
  guardIv_lo_ge rfl (by show (5 : ℤ) ≤ 6; norm_num)
    (asgSites_ge (by show (6 : ℤ) = 5 + 1; norm_num)
      (above_wPass0 par' (WW P q par' γ) ((F3 P q).D LW) ωW I1Geom.reg0 [] (x := 5)
        (by rw [zero_add]; exact μW_five P q γ)))

theorem SW_hi : (SW P q par' γ).hi ≤ 646 :=
  guardIv_hi_le rfl (by show (646 : ℤ) ≤ 646; norm_num) (by norm_num)

theorem BW_sub : BW.Sub (SW P q par' γ) := sub_guardIv rfl BW

theorem preimage_nil_lo (C : PP.Iv) (d : ℕ) : (PP.preimage [] C d).lo = C.lo - d := by
  show PP.iterL [] d (PP.snap [] C).lo = _
  rw [iterL_nil]
  rfl

theorem preimage_nil_hi (C : PP.Iv) (d : ℕ) : (PP.preimage [] C d).hi = C.hi + d := by
  show PP.iterR [] d (PP.snap [] C).hi = _
  rw [iterR_nil]
  rfl

theorem closLoop_nil (sep : ℕ → ℕ) (B : PP.Iv) : closLoop sep [] 0 B = some B := rfl

/-- `B = Clos_0(C)` at the empty register: the collar `⌈K_0 a_0⌉ = 320` on each side. -/
theorem clos_W : Clos ((FPar.ofReg (F3 P q).par).cfg 0) CC.empty CW = some BW := by
  have hc : ((FPar.ofReg (F3 P q).par).cfg 0).collar = 320 := by
    show ⌈(8 : ℝ) * ((aT 1 : ℕ) : ℝ)⌉₊ = 320
    rw [aT_one]
    have : (8 : ℝ) * ((40 : ℕ) : ℝ) = ((320 : ℕ) : ℝ) := by norm_num
    rw [this, Nat.ceil_natCast]
  have e1 : Clos ((FPar.ofReg (F3 P q).par).cfg 0) CC.empty CW =
      some (PP.preimage [] CW ((FPar.ofReg (F3 P q).par).cfg 0).collar) :=
    closLoop_nil _ _
  rw [e1, hc]
  refine congrArg some (iv_ext ?_ ?_)
  · rw [preimage_nil_lo]
    show (326 : ℤ) - ((320 : ℕ) : ℤ) = 6
    norm_num
  · rw [preimage_nil_hi]
    show (326 : ℤ) + ((320 : ℕ) : ℤ) = 646
    norm_num

theorem span_W : PP.qcount CC.empty.cells BW ≤ (FPar.ofReg (F3 P q).par).span 0 := by
  have h1 : PP.qcount CC.empty.cells BW = 641 := by
    norm_num [PP.qcount, PP.qcountZ, BW, CC.empty]
  have h2 : (FPar.ofReg (F3 P q).par).span 0 = 1080 := by
    show ⌊(27 : ℝ) * ((aT 1 : ℕ) : ℝ)⌋₊ = 1080
    rw [aT_one]
    have : (27 : ℝ) * ((40 : ℕ) : ℝ) = ((1080 : ℕ) : ℝ) := by norm_num
    rw [this, Nat.floor_natCast]
  rw [h1, h2]
  norm_num

theorem glen_W : (SW P q par' γ).len ≤ (FPar.ofReg (F3 P q).par).gl ((FPar.ofReg (F3 P q).par).a 0) := by
  have h2 : (FPar.ofReg (F3 P q).par).gl ((FPar.ofReg (F3 P q).par).a 0) = 8640 := by
    show ⌊(216 : ℝ) * ((aT 1 : ℕ) : ℝ)⌋₊ = 8640
    rw [aT_one]
    have : (216 : ℝ) * ((40 : ℕ) : ℝ) = ((8640 : ℕ) : ℝ) := by norm_num
    rw [this, Nat.floor_natCast]
  rw [h2]
  have := SW_lo P q par' γ
  have := SW_hi P q par' γ
  unfold PP.Iv.len
  omega

theorem six_mem_box (r : ℕ) : (6 : ℤ) ∈ (boxOf 0 LW (SW P q par' γ) r).sites := by
  have h1 := (BW_sub P q par' γ).1
  have h2 := (BW_sub P q par' γ).2
  have e1 : BW.lo = 6 := rfl
  have e2 : BW.hi = 646 := rfl
  exact mem_boxOf_sites (by omega) (by omega) (by norm_num) (by norm_num)

/-- (A3): the site `6` of `B ⊆ S` is hard (`Γ_6 = 1 ≥ τ_0`). -/
theorem hard_W : PX.FH.hardRule (F3 P q).bp ((F3 P q).Pr γ ωW) ωW 0 LW 1 0 (SW P q par' γ) = true := by
  unfold PX.FH.hardRule
  simp only [decide_eq_true_eq]
  refine ⟨6, six_mem_box P q par' γ _, ?_⟩
  have h6 : transverse ωW 6 = 1 := by simp [transverse, ωW]
  rw [h6, abs_one]
  exact bpτ_le P q

/-- **(A0)–(A5) at the empty register: the witness history is `AdmC`.** -/
theorem admC_W : GF.AdmC par' (WW P q par' γ) ((F3 P q).D LW) ωW 0 (Y0W P q γ) I1Geom.reg0
    (HW P q par' γ) := by
  refine ⟨List.pairwise_singleton _ _, ?_, List.pairwise_singleton _ _⟩
  intro r hr
  rw [List.mem_singleton] at hr
  subst hr
  show PX.FH.RecOK (FPar.ofReg (F3 P q).par)
    (GF.gC par' (WW P q par' γ) ((F3 P q).D LW) ωW 0 (Y0W P q γ) I1Geom.reg0 (HW P q par' γ))
    (PX.FH.hardRule (F3 P q).bp ((F3 P q).Pr γ ωW) ωW 0 LW 1) CC.empty (βW P q par' γ)
  exact
    { CB := ⟨by show (6 : ℤ) ≤ 326; norm_num, by show (326 : ℤ) ≤ 646; norm_num⟩
      BS := BW_sub P q par' γ
      noCut := fun _ h => absurd h (by simp [CC.empty])
      clos := clos_W P q
      span := span_W P q
      guard := rfl
      cells := fun _ h => absurd h (by simp [CC.empty])
      contains := BW_sub P q par' γ
      hard := hard_W P q par' γ
      glen := glen_W P q par' γ }

/-- **The birth tests inside `Q` ask nothing**: the box of the only birth contains the site `7 ∉ Q`. -/
theorem birthTests_W : BirthTestsIn (F3 P q) par' γ LW ωW (μW P q γ) (HW P q par' γ) eW := by
  intro j' c hc hsub
  exfalso
  obtain ⟨β, hβ, -, rfl⟩ := I1TAdm.mem_birthsAt.1 hc
  rw [List.mem_singleton] at hβ
  subst hβ
  have h7 : (7 : ℤ) ∈ (I1WRun.boxS (F3 P q).bp ((F3 P q).Pr γ ωW) 0 LW
      (FC.wPassC par' (WT (F3 P q) par' γ ωW) (runT (F3 P q) par' γ LW ωW (μW P q γ) (HW P q par' γ)
        j')).st.k (SW P q par' γ)).sites :=
    mem_boxOf_sites (le_trans (BW_sub P q par' γ).1 (by show (6 : ℤ) ≤ 7; norm_num))
      (le_trans (by show (7 : ℤ) ≤ 646; norm_num) (BW_sub P q par' γ).2) (by norm_num) (by norm_num)
  have := hsub h7
  simp [resBox, eW, CD.lo, CD.hi] at this

/-- **The concrete row witness at `F3`** (every `P`, `q`, `par'`, `γ`). -/
theorem rowWit_W : RowWit (F3 P q) par' γ LW eW (rW P q par' γ) ωW (HW P q par' γ) (μW P q γ) 0 :=
  ⟨unitBox_W, admC_W P q par' γ, rfl, birthTests_W P q par' γ, rfl, rfl, rfl⟩

/-! ## 3. The refutations at `F3` -/

/-- **`QPLR.T1Runs` is false at `F3`**, for all `P, q, par', γ` and all box families. -/
theorem not_t1Runs_F3 (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) :
    ¬ QPLR.T1Runs (F3 P q) par' γ K Km :=
  not_t1Runs_of_wit (rowWit_W P q par' γ) (K_F3 P q γ) (by show (1 : ℤ) ≤ 5; norm_num)
    (by show (5 : ℤ) + 1 < 647; norm_num) (by show (5 : ℤ) + 1 ≤ 6; norm_num) (μW_five P q γ)
    (List.mem_singleton_self _) rfl (by show (6 : ℤ) = 5 + 1; norm_num)

/-- **`QPLR.T1Loc` is false at `F3`**, for all `P, q, par', γ`. -/
theorem not_t1Loc_F3 : ¬ QPLR.T1Loc (F3 P q) par' γ := by
  rintro ⟨K, Km, hr, -, -⟩
  exact not_t1Runs_F3 P q par' γ K Km hr

theorem not_t1LocG_F3 : ¬ QUGSep.T1LocG (F3 P q) par' γ :=
  not_t1LocG_of_wit (rowWit_W P q par' γ) (K_F3 P q γ) (by show (1 : ℤ) ≤ 5; norm_num)
    (by show (5 : ℤ) + 1 < 647; norm_num) (by show (5 : ℤ) + 1 ≤ 6; norm_num) (μW_five P q γ)
    (List.mem_singleton_self _) rfl (by show (6 : ℤ) = 5 + 1; norm_num)

theorem not_t1LocW_F3 : ¬ QUGSep.T1LocW (F3 P q) par' γ :=
  not_t1LocW_of_wit (rowWit_W P q par' γ) (K_F3 P q γ) (by show (1 : ℤ) ≤ 5; norm_num)
    (by show (5 : ℤ) + 1 < 647; norm_num) (by show (5 : ℤ) + 1 ≤ 6; norm_num) (μW_five P q γ)
    (List.mem_singleton_self _) rfl (by show (6 : ℤ) = 5 + 1; norm_num)

/-- **RLV's step hypothesis at clock 0 between the formal runs is false at the witness.** -/
theorem not_hst_rlv_F3 (P1 P2 : Params) (x x' : CC) (K Kv : Finset (Fin LW)) :
    ¬ QPRLV2.StepSt2 P1 P2
      (I1JPass.gpassF P1 (LR.fRun ((F3 P q).Pr γ ωW) ((F3 P q).D LW) (F3 P q).par ((F3 P q).n γ)
        (μW P q γ) ωW 0 ((F3 P q).plus LW) (HW P q par' γ) 0))
      (I1JPass.gpassF P2 (LR.fRun ((F3 P q).Pr γ (QPLR.wL eW ωW)) ((F3 P q).D LW) (F3 P q).par
        ((F3 P q).n γ) (maskL eW (rW P q par' γ)) (QPLR.wL eW ωW) 0 ((F3 P q).plus LW)
        (decH (rW P q par' γ).1) 0))
      ((HW P q par' γ).trips 0) ((decH (rW P q par' γ).1).trips 0) x x' K Kv :=
  not_hst_rlv_of_wit (rowWit_W P q par' γ) (K_F3 P q γ) (by show (1 : ℤ) ≤ 5; norm_num)
    (by show (5 : ℤ) + 1 < 647; norm_num) (by show (5 : ℤ) + 1 ≤ 6; norm_num) (μW_five P q γ)
    (List.mem_singleton_self _) rfl (by show (6 : ℤ) = 5 + 1; norm_num) P1 P2 x x' K Kv

/-- The range of `F3 P q` is nonempty when `q.S > 0`. -/
theorem exists_inRange (hS : 0 < q.S) : ∃ γ, (F3 P q).InRange γ := by
  have hb : 0 < (F3 P q).γb := FTc_γb_pos _ (QXFinal.FX_pos (εX3_pos P q hS))
  refine ⟨(F3 P q).γb / 2, ?_, ?_⟩
  · rw [abs_of_pos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-- **`QPLR.Remaining3L P q` is false, for every `P` and `q`**: its field `t1loc` at any coupling of
the range (nonempty by `S_pos`) is `T1Loc (F3 P q) q.par1 γ`, false by `not_t1Loc_F3`. -/
theorem not_remaining3L : ¬ QPLR.Remaining3L P q := by
  intro h
  obtain ⟨γ, hγ⟩ := exists_inRange P q h.S_pos
  exact not_t1Loc_F3 P q q.par1 γ (h.t1loc γ hγ)

theorem not_remaining3LG : ¬ QUGSep.Remaining3LG P q := by
  intro h
  obtain ⟨γ, hγ⟩ := exists_inRange P q h.S_pos
  exact not_t1LocG_F3 P q q.par1 γ (h.t1locG γ hγ)

theorem not_remaining3LW : ¬ QUGSep.Remaining3LW P q := by
  intro h
  obtain ⟨γ, hγ⟩ := exists_inRange P q h.S_pos
  exact not_t1LocW_F3 P q q.par1 γ (h.t1locW γ hγ)

theorem not_remaining3LS : ¬ QUGSep.Remaining3LS P q := by
  intro h
  obtain ⟨γ, hγ⟩ := exists_inRange P q h.S_pos
  exact not_t1LocW_F3 P q q.par1 γ (h.t1locW γ hγ)

end F3

end QULa
