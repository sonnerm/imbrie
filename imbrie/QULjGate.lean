import imbrie.QULdT1
import imbrie.QPT1Def
import imbrie.QPT1Price

/-! # QULjGate · `GateRestD.bvol` is FALSE as typed: a row witness at `L = 1` with a birth outside `Λ`
(worker QULj)

Round of 2026-12-07 20:00, Item 3, row `QULj`. Log: `QU_LJ_log.md` §0 (finding G1), §4.

**Mechanism.** `RowWit` does not place the key inside `Λ = [0, L)`, and `GF.AdmC` admits a birth whose
quantum interval `B` lies entirely outside `Λ`: at clock `0` the register is empty, `B = Clos_0(C)` is
`C` padded by the collar `c = ⌈K_0 a_1⌉` (no cell, no core), the guard oracle returns `B` itself (no atom
is assigned to a `B` with `clip L B = ∅`: `asgSites = ∅`, `hullS B ∅ = B`), and (A3) reads the birth box
`Q_B = (S padded) ∩ Λ` only, which meets `Λ`. The birth test `GapOK` holds trivially (the birth matrix
acts on `Inside ∅`, one configuration) once `ε > 0`.

**Witness (explicit, every rule family with `τ_0 ≤ 1`, `ε > 0`, `2c + 1 ≤ ⌊D_0 a_1⌋`, `2c + 1 ≤ ⌊G a_1⌋`).**
`L = 1`, the unit sample `ωJ` (fields `0`, transverse fields `1`, bonds `0`), its own mask, the
history `[βJ]` with `βJ = (0, C, B, S)`, `C = [c+1, c+1]`, `B = S = [1, 2c+1]`, the key
`eJ = (a_1, −1, 1)` (`Q = resBox eJ = [0, 1]`, which sticks out of `Λ = {0}`), `j = 0`: `rowWit_J`.
Its birth `βJ` meets `Qiv eJ = [0, 1]` at `1`, its box `boxS … S` (clipped to `Λ`) is `{0} ⊆ Q`, and
`clip 1 B = ∅`.

* `not_bvol_pos`: the clause `bvol` is false even restricted to positive volume (`0 < L`, QULc's
  repair of `L = 0` does not reach it).
* `not_gateRestD_of`: `¬ QULd.GateRestD F par' γ`; `not_gateRest_of`: `¬ QPLR.GateRest F par' γ Km`
  for EVERY box family `Km` (the same first conjunct). At `F3`: `QULjF3`.

The repair (log §4): ask the clause at keys inside `Λ` (`0 ≤ lo e + 1`, `hi e < L`), which every
witness with a principal satisfies (`boxG` is clipped to `Λ`); there it holds (`QULjBvol`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULj

open ImbrieModel PX PX.PW PX.RS PX.RP QPT1Def QPT1Price

/-! ## 1. Intervals with no cell -/

theorem stepL_nil (l : ℤ) : PP.stepL [] l = l - 1 := rfl

theorem stepR_nil (h : ℤ) : PP.stepR [] h = h + 1 := rfl

theorem iterL_nil (d : ℕ) : ∀ l, PP.iterL [] d l = l - d := by
  induction d with
  | zero => intro l; simp [PP.iterL]
  | succ d ih =>
    intro l
    show PP.iterL [] d (PP.stepL [] l) = _
    rw [ih, stepL_nil]
    push_cast
    ring

theorem iterR_nil (d : ℕ) : ∀ h, PP.iterR [] d h = h + d := by
  induction d with
  | zero => intro h; simp [PP.iterR]
  | succ d ih =>
    intro h
    show PP.iterR [] d (PP.stepR [] h) = _
    rw [ih, stepR_nil]
    push_cast
    ring

theorem snap_nil (I : PP.Iv) : PP.snap [] I = I := rfl

theorem preimage_nil_lo (I : PP.Iv) (d : ℕ) : (PP.preimage [] I d).lo = I.lo - d := by
  show PP.iterL [] d (PP.snap [] I).lo = _
  rw [iterL_nil, snap_nil]

theorem preimage_nil_hi (I : PP.Iv) (d : ℕ) : (PP.preimage [] I d).hi = I.hi + d := by
  show PP.iterR [] d (PP.snap [] I).hi = _
  rw [iterR_nil, snap_nil]

theorem qcount_nil (I : PP.Iv) : PP.qcount [] I = (I.hi - I.lo + 1).toNat := by
  have := I.le
  simp [PP.qcount, PP.qcountZ]
  omega

/-- **The guard of a `B` outside `Λ`, with no stored cell, is `B`**: no atom is assigned to it. -/
theorem guardIv_of_clip_empty {L : ℕ} (Z : GState L) {R : PP.Reg} (hR : R.cells = []) {B : PP.Iv}
    (hB : clip L B = ∅) : guardIv Z R B = B := by
  have hA : asgSites Z B = ∅ := by
    unfold asgSites
    have hf : (Finset.univ.filter fun j => AsgAtom Z B j ∧ ¬ (Z.st.atom j).IsTable) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun j _ hj => ?_
      have hj' := hj.1
      unfold AsgAtom at hj'
      split at hj'
      · rw [hB, Finset.inter_empty] at hj'
        exact Finset.not_nonempty_empty hj'
      · obtain ⟨c, -, hc⟩ := hj'
        rw [hB, Finset.inter_empty] at hc
        exact Finset.not_nonempty_empty hc
    rw [hf, Finset.biUnion_empty]
  unfold guardIv hullS
  rw [hA, hR]
  simp only [Finset.not_nonempty_empty, ↓reduceIte]
  rfl

/-! ## 2. The witness -/

/-- **The sample**: fields `0`, transverse fields `1`, bonds `0`. -/
def ωJ : Disorder := (fun _ => 0, fun _ => 1, fun _ => 0)

theorem unitBox_ωJ : AJGood.UnitBox ωJ :=
  ⟨fun z => by simp [ωJ, transverse], fun x => by simp [ωJ, field], fun x => by simp [ωJ, bond]⟩

theorem transverse_ωJ (x : ℤ) : transverse ωJ x = 1 := rfl

section Wit
variable (F : QPRun.RuleFam)

/-- The collar of clock `0`, `c = ⌈K_0 a_1⌉`. -/
abbrev cJ : ℕ := (PX.FH.FPar.ofReg F.par).collar 0

/-- The waiting interval `C = [c + 1, c + 1]`. -/
def CJ : PP.Iv := ⟨(cJ F : ℤ) + 1, (cJ F : ℤ) + 1, le_rfl⟩

/-- `B = S = Clos_0(C) = [1, 2c + 1]`. -/
def BJ : PP.Iv := PP.preimage [] (CJ F) (cJ F)

theorem BJ_lo : (BJ F).lo = 1 := by
  rw [BJ, preimage_nil_lo]
  simp [CJ]

theorem BJ_hi : (BJ F).hi = 2 * (cJ F : ℤ) + 1 := by
  rw [BJ, preimage_nil_hi]
  simp [CJ]
  ring

/-- **The birth outside `Λ`**: clock `0`, `C`, `B = S`. -/
def βJ : PX.FH.BirthRec := ⟨0, CJ F, BJ F, BJ F⟩

/-- **The key**: scale `a_1`, `box = [−1, 1]`, `Q = [0, 1]` (sticking out of `Λ = {0}`). -/
def eJ (γ : ℝ) : CD.Key := ((F.P γ).a 1, -1, 1)

/-- The row key read off the witness. -/
def rJ (γ : ℝ) : RowKey :=
  (QPT1PriceCount.locKey (Qiv (eJ F γ)) (0 + 1) [βJ F], maskQ (eJ F γ) (PX.SB.mask (F.n γ) ωJ), ∅, ∅)

theorem clip_BJ : clip 1 (BJ F) = ∅ := by
  ext i
  simp only [clip, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
    not_and, not_le, BJ_lo]
  intro h
  have := i.isLt
  omega

/-- The box of a set `S = [1, …]` in `Λ = {0}`, at every radius, has its sites in `{0, 1}`. -/
theorem boxOf_sites_BJ (r : ℕ) :
    ∀ z ∈ (boxOf 0 1 (BJ F) r).sites, 0 ≤ z ∧ z ≤ 1 := by
  intro z hz
  have hlo := BJ_lo F
  have hhi := BJ_hi F
  simp only [boxOf, Birth.Geometry.Ival.clip, Birth.Geometry.Ival.ofEnds, absIv,
    Birth.Geometry.Ival.pad, Birth.Geometry.Ival.sites, Birth.Geometry.Ival.hi, Finset.mem_Icc] at hz
  omega

theorem boxOf_lo_mem (J : PP.Iv) (r : ℕ) : (boxOf 0 1 J r).lo ∈ (boxOf 0 1 J r).sites := by
  simp only [Birth.Geometry.Ival.sites, Birth.Geometry.Ival.hi, Finset.mem_Icc]
  omega

theorem radius_ωJ_pos (Q : Birth.Geometry.Ival) : 0 < rad ωJ Q := by
  unfold rad Birth.Records.radius
  apply Real.sqrt_pos.2
  have h1 : (1 : ℝ) ≤ ∑ x ∈ Q.sites, (field ωJ x ^ 2 + transverse ωJ x ^ 2) := by
    have hm : Q.lo ∈ Q.sites := by
      simp only [Birth.Geometry.Ival.sites, Birth.Geometry.Ival.hi, Finset.mem_Icc]
      omega
    calc (1 : ℝ) = field ωJ Q.lo ^ 2 + transverse ωJ Q.lo ^ 2 := by simp [ωJ, field, transverse]
      _ ≤ _ := Finset.single_le_sum (f := fun x => field ωJ x ^ 2 + transverse ωJ x ^ 2)
          (fun x _ => by positivity) hm
  have h2 : (0 : ℝ) ≤ ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ωJ k ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- **The birth test of the outside birth holds**: `g_B > 0`, and the birth matrix acts on
`Inside ∅` (one configuration: no two distinct eigenvalue labels). -/
theorem gapOK_J (W : I1WRun.WPar) (hε : 0 < W.P.ε) (Z : GState 1) (q : PP.Iv × PP.Iv × PP.Iv)
    (hq : q.2.1 = BJ F) : I1WAgree.GapOK W ωJ 0 Z q := by
  refine ⟨?_, fun y a a' hne => absurd ?_ hne⟩
  · unfold I1WRun.gB
    have := radius_ωJ_pos (I1WRun.boxS W.bp W.P 0 1 Z.st.k q.2.2)
    have := Real.rpow_pos_of_pos hε (W.bp.κB * W.P.a Z.st.k)
    positivity
  · funext i
    exfalso
    obtain ⟨z, hz⟩ := i
    rw [hq, clip_BJ] at hz
    exact Finset.notMem_empty _ hz

variable (par' : I1FRun.Params) (γ : ℝ)

theorem fRegFrom_J : PX.FH.fRegFrom (PX.FH.FPar.ofReg F.par).a PX.FH.CC.empty [βJ F] 0 =
    PX.FH.CC.empty := rfl

theorem gC_J : GF.gC par' (WT F par' γ ωJ) (F.D 1) ωJ 0
    (FC.fstartY (F.Pr γ ωJ) (F.n γ) (PX.SB.mask (F.n γ) ωJ) ωJ 0 1 (F.plus 1)) I1Geom.reg0 [βJ F] 0
    (BJ F) = BJ F :=
  guardIv_of_clip_empty _ rfl (clip_BJ F)

/-- **The history `[βJ]` is admissible** (`GF.AdmC`) for the witness's completed run. -/
theorem admC_J (hτ : F.bp.τ0 ≤ 1)
    (hspan : 2 * cJ F + 1 ≤ (PX.FH.FPar.ofReg F.par).span 0)
    (hgl : 2 * cJ F + 1 ≤ (PX.FH.FPar.ofReg F.par).gl ((PX.FH.FPar.ofReg F.par).a 0)) :
    GF.AdmC par' (WT F par' γ ωJ) (F.D 1) ωJ 0
      (FC.fstartY (F.Pr γ ωJ) (F.n γ) (PX.SB.mask (F.n γ) ωJ) ωJ 0 1 (F.plus 1)) I1Geom.reg0
      [βJ F] := by
  have hlo := BJ_lo F
  have hhi := BJ_hi F
  refine ⟨List.pairwise_singleton _ _, ?_, List.pairwise_singleton _ _⟩
  intro rr hr
  rw [List.mem_singleton] at hr
  subst hr
  show PX.FH.RecOK _ _ _ (PX.FH.fRegFrom (PX.FH.FPar.ofReg F.par).a PX.FH.CC.empty [βJ F] 0) (βJ F)
  rw [fRegFrom_J]
  refine ⟨?_, ⟨le_rfl, le_rfl⟩, ?_, rfl, ?_, (gC_J F par' γ).symm, ?_, ⟨le_rfl, le_rfl⟩, ?_, ?_⟩
  · -- `C ⊆ B`
    show (BJ F).lo ≤ (cJ F : ℤ) + 1 ∧ (cJ F : ℤ) + 1 ≤ (BJ F).hi
    omega
  · intro P hP
    exact absurd hP List.not_mem_nil
  · -- the span: `2c + 1` cells
    show PP.qcount [] (BJ F) ≤ _
    rw [qcount_nil, hlo, hhi]
    have : (2 * (cJ F : ℤ) + 1 - 1 + 1).toNat = 2 * cJ F + 1 := by omega
    rw [this]
    exact hspan
  · intro c hc
    exact absurd hc List.not_mem_nil
  · -- (A3): the box has a hard site (transverse field `1 ≥ τ_0`)
    simp only [PX.FH.hardRule, decide_eq_true_eq]
    exact ⟨_, boxOf_lo_mem _ _, by rw [transverse_ωJ, abs_one]; exact hτ⟩
  · -- (A5)
    show (BJ F).len ≤ _
    unfold PP.Iv.len
    rw [hlo, hhi]
    have : (2 * (cJ F : ℤ) + 1 - 1 + 1).toNat = 2 * cJ F + 1 := by omega
    rw [this]
    exact hgl

/-- **The row witness at `L = 1`.** -/
theorem rowWit_J (hτ : F.bp.τ0 ≤ 1) (hε : 0 < (F.P γ).ε)
    (hspan : 2 * cJ F + 1 ≤ (PX.FH.FPar.ofReg F.par).span 0)
    (hgl : 2 * cJ F + 1 ≤ (PX.FH.FPar.ofReg F.par).gl ((PX.FH.FPar.ofReg F.par).a 0)) :
    QPRLT1.RowWit F par' γ 1 (eJ F γ) (rJ F γ) ωJ [βJ F] (PX.SB.mask (F.n γ) ωJ) 0 := by
  refine ⟨unitBox_ωJ, admC_J F par' γ hτ hspan hgl, rfl, ?_, rfl, rfl, rfl⟩
  intro k q hq _
  obtain ⟨β, hβ, -, rfl⟩ := I1TAdm.mem_birthsAt.1 hq
  rw [List.mem_singleton] at hβ
  subst hβ
  exact gapOK_J F _ hε _ _ rfl

theorem mem_restrict_J :
    βJ F ∈ PX.FH.Hist.before (I1Hist.Hist.restrict [βJ F] (Qiv (eJ F γ))) (0 + 1) := by
  have hlo := BJ_lo F
  have hhi := BJ_hi F
  have hm : (BJ F).Meets (Qiv (eJ F γ)) := by
    simp only [PP.Iv.Meets, Qiv, eJ, CD.lo, CD.hi]
    omega
  have hm' : (βJ F).S.Meets (Qiv (eJ F γ)) := hm
  unfold PX.FH.Hist.before I1Hist.Hist.restrict PX.FH.Hist.restrict
  rw [List.mem_filter, List.mem_filter]
  exact ⟨⟨List.mem_singleton_self _, decide_eq_true hm'⟩, decide_eq_true (by simp [βJ])⟩

theorem box_sub_J :
    (I1WRun.boxS F.bp (F.Pr γ ωJ) 0 1 ((βJ F).k + 1) (βJ F).S).sites ⊆ resBox (eJ F γ) := by
  intro z hz
  have h := boxOf_sites_BJ F _ z hz
  simp only [resBox, eJ, CD.lo, CD.hi, Finset.mem_Icc]
  omega

end Wit

/-! ## 3. The refutations -/

section Refute
variable {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **The clause `bvol` is false, even at positive volume**: at the witness `rowWit_J` the birth `βJ`
lies in the restricted history, its box lies in `resBox e`, and `clip 1 B = ∅`. -/
theorem not_bvol_pos (hτ : F.bp.τ0 ≤ 1) (hε : 0 < (F.P γ).ε)
    (hspan : 2 * cJ F + 1 ≤ (PX.FH.FPar.ofReg F.par).span 0)
    (hgl : 2 * cJ F + 1 ≤ (PX.FH.FPar.ofReg F.par).gl ((PX.FH.FPar.ofReg F.par).a 0)) :
    ¬ (∀ L e r ω H μ j, 0 < L → QPRLT1.RowWit F par' γ L e r ω H μ j →
      ∀ β ∈ (H.restrict (Qiv e)).before (j + 1),
        (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e →
          (clip L β.B).Nonempty) := by
  intro h
  have hB := h 1 (eJ F γ) (rJ F γ) ωJ [βJ F] _ 0 one_pos (rowWit_J F par' γ hτ hε hspan hgl)
    (βJ F) (mem_restrict_J F γ) (box_sub_J F γ)
  have e : (βJ F).B = BJ F := rfl
  rw [e, clip_BJ] at hB
  exact Finset.not_nonempty_empty hB

/-- **`QULd.GateRestD` is false** (its only field `bvol`). -/
theorem not_gateRestD_of (hτ : F.bp.τ0 ≤ 1) (hε : 0 < (F.P γ).ε)
    (hspan : 2 * cJ F + 1 ≤ (PX.FH.FPar.ofReg F.par).span 0)
    (hgl : 2 * cJ F + 1 ≤ (PX.FH.FPar.ofReg F.par).gl ((PX.FH.FPar.ofReg F.par).a 0)) :
    ¬ QULd.GateRestD F par' γ := fun G =>
  not_bvol_pos hτ hε hspan hgl fun L e r ω H μ j _ hW β hβ hbox => G.bvol L e r ω H μ j hW β hβ hbox

/-- **`QPLR.GateRest` is false for every box family `Km`** (its first conjunct is `bvol`). -/
theorem not_gateRest_of (hτ : F.bp.τ0 ≤ 1) (hε : 0 < (F.P γ).ε)
    (hspan : 2 * cJ F + 1 ≤ (PX.FH.FPar.ofReg F.par).span 0)
    (hgl : 2 * cJ F + 1 ≤ (PX.FH.FPar.ofReg F.par).gl ((PX.FH.FPar.ofReg F.par).a 0))
    (Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : ¬ QPLR.GateRest F par' γ Km := fun G =>
  not_bvol_pos hτ hε hspan hgl fun L e r ω H μ j _ hW β hβ hbox =>
    (G.loc L e r ω H μ j hW β hβ hbox).1

end Refute

end QULj
