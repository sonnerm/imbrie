import imbrie.QRCovFar
import imbrie.QRCSEdge
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QXFinal3

/-! # QRCLEdge · EdgeReads at every clock: the run invariant, its step lemmas, and the induction

Round of 2026-12-09, item `QRCL` (collar at clocks `≥ 1`). Log: `QR_CL_log.md`. Work order: `QRCL_workorder.md`.

`QRCov.EdgeReadsPos` asks every non-table atom of the local completed run to act trivially at every
decoupled free site. The paper argument (`QR_CS_log.md` §1, re-checked in `QR_CL_log.md` §1): at a
decoupled site `z` the local Hamiltonian commutes with `X_z`, and every operator the run builds from it
commutes with `X_z` as well (`QRCS.FlipInv`); a diagonal flip-invariant operator acts trivially at `z`.

This file:

* the invariant `FlipSt z X` (atoms, ordinary records, pending records, cell gates and weak frame of a
  state are flip-invariant at `z`) and `PrimFlip z π` (the primitives of a pass are);
* **proved here**: `flipInv_adFun` (the functional calculus `adFun K φ` of a flip-invariant `K` keeps flip
  invariance: the core of `T_B`), `supp_off_of_diag` (diagonal + flip-invariant at `z` ⇒ trivial at `z`),
  `supp_compl_of_sites`, `free_cpassC_iff` (the pass does not change the partition), and the induction
  **`flipSt_runLD`** / **`edgeReadsAll_of`**: `EdgeReadsAll` (EdgeReads at EVERY clock `t ≤ jOf`, all
  births, which contains `QRCov.EdgeReadsPos` and the clock `jOf` needed by `CollarOpInJ`) from the named
  step leaves;
* **frozen leaves** (hypotheses, see the work order): `StartFlip` (the start), `CpassFlip` (the pass from
  its primitives), `CompPrimFlip` (the completed primitives `compPrimT`: `splitT` and `shellS`),
  `StepFlip` (the births: `stepData`), and three run facts on the local run, `FreeBack`, `CoreFree`,
  `PassDiag`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRCL

open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun PX.FC PX.GF QPRun QPT1Def QPT1Price QPRLT1
  QPRLK QXFinal3
open Finset
open Birth.Stage (Numerics)

variable {L : ℕ}

/-! ## 1. The invariant -/

/-- `z` lies in a free (uncommitted) cell of the state. -/
def FreeAt (z : Fin L) (X : PX.State L) : Prop := X.isPart (X.part.cellOf z) = false

/-- **The run invariant of EdgeReads at a site `z`**: every operator stored in the state commutes with
`X_z` (`QRCS.flipInv_iff_commute`): atoms, ordinary and pending records, the cell gates and the weak frame. -/
structure FlipSt (z : Fin L) (X : PX.State L) : Prop where
  atom : ∀ j, QRCS.FlipInv z (X.atom j).op
  ord : ∀ i, QRCS.FlipInv z (X.ord.entry i).op
  pend : ∀ q, QRCS.FlipInv z (X.pend.entry q).op
  gate : ∀ c, QRCS.FlipInv z ((X.gate c : Matrix.unitaryGroup (Config L) ℂ) : Op L)
  U : QRCS.FlipInv z ((X.U : Matrix.unitaryGroup (Config L) ℂ) : Op L)

/-- **The primitives of a pass are flip-invariant at `z`**: the split parts `gd` and the shell generators `A`. -/
structure PrimFlip (z : Fin L) {X : PX.State L} (π : I1WPass.Prim X) : Prop where
  gd : ∀ i, QRCS.FlipInv z (π.gd i)
  A : ∀ i t, QRCS.FlipInv z (π.A i t)

/-! ## 2. Algebra proved here -/

/-- **The functional calculus of `ad K` keeps flip invariance** when `K` is flip-invariant
(`adFun_mul_left/right`: `X_z` commutes with `K`). This is the core of `T_B` (`I1FRun.Tcore`). -/
theorem flipInv_adFun {z : Fin L} {K W : Op L} (φ : ℝ → ℂ) (hK : QRCS.FlipInv z K)
    (hW : QRCS.FlipInv z W) : QRCS.FlipInv z (I1FCalc.adFun K φ W) := by
  rw [QRCS.flipInv_iff_commute] at hK hW ⊢
  show siteOp z QRCS.sx * I1FCalc.adFun K φ W = I1FCalc.adFun K φ W * siteOp z QRCS.sx
  rw [← I1FSplit.adFun_mul_left φ hK, ← I1FSplit.adFun_mul_right φ hK, hW.eq]

/-- **A diagonal operator that is flip-invariant at `z` acts trivially at `z`.** -/
theorem supp_off_of_diag {z : Fin L} {A : Op L} (hd : A.IsDiag) (hA : QRCS.FlipInv z A) :
    MFI.SupportedOn ({z} : Finset (Fin L))ᶜ A := by
  have hp : PX.pinch A = A := by
    unfold PX.pinch
    exact hd.diagonal_diag
  rw [← hp]
  exact QRCS.supp_pinch_single hA

/-- Support off every site of `Z` separately is support on `Zᶜ`. -/
theorem supp_compl_of_sites {Z : Finset (Fin L)} {A : Op L}
    (h : ∀ z ∈ Z, MFI.SupportedOn ({z} : Finset (Fin L))ᶜ A) : MFI.SupportedOn Zᶜ A := by
  intro z hz P
  have hzZ : z ∈ Z := by simpa using hz
  exact h z hzZ z (by simp) P

/-- The pass keeps the partition and its flags: `z` is free after the pass iff before. -/
theorem free_cpassC_iff (P : PX.Params) (Y : GState L) (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)
    (z : Fin L) : FreeAt z (cpassC P Y π lng).st ↔ FreeAt z Y.st := Iff.rfl

/-- A site of `freeDec` is decoupled in the local sample. -/
theorem dec_of_freeDec {e : CD.Key} {x : coords e → ℝ} {Z : GState L} {z : Fin L}
    (hz : z ∈ QRCov.freeDec Z e) : QUSup.Dec (ofBox e x) 0 z := by
  have h := (Finset.mem_filter.1 hz).2.1
  apply QUSup.dec_ofBox
  · simp only [CD.box, Finset.mem_Icc]
    omega
  · simp only [CD.box, Finset.mem_Icc]
    omega

/-- A site of `freeDec` is free. -/
theorem free_of_freeDec {e : CD.Key} {Z : GState L} {z : Fin L} (hz : z ∈ QRCov.freeDec Z e) :
    FreeAt z Z.st := (Finset.mem_filter.1 hz).2.2

/-! ## 3. The frozen step leaves (generic in the state; no run hypothesis) -/

/-- **(E1) The start.** At a decoupled site (`QUSup.Dec`), the canonical start at any mask is flip-invariant.
Paper: `QUSupDec`'s `Qd` (zero, a single letter at a decoupled site, or off the decoupled sites) implies
flip invariance; gates and `U` are `1`. -/
def StartFlip : Prop :=
  ∀ (P : PX.Params) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (L : ℕ) (plus : Config L)
    (z : Fin L), QUSup.Dec ω o z → FlipSt z (startStYm P n μ ω o L plus)

/-- **(E2a) The pass from its primitives.** `cpassC` builds every new item from the old ones and the
primitives by sums, scalar multiples, products, commutators (`nest`), `exp` (the frame `U`) and
conjugation by the gates (`gen`). -/
def CpassFlip : Prop :=
  ∀ (P : PX.Params) (L : ℕ) (Y : GState L) (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop) (z : Fin L),
    FlipSt z Y.st → PrimFlip z π → FlipSt z (cpassC P Y π lng).st

/-- **(E2b) The completed primitives.** `splitT` (`S · TmapL · S*`, `TmapL` = the partial pinch on the
free sites then `Tcore` per core: `adFun` (`flipInv_adFun`) and `tau`) and `shellS` (Definition S, with the
exterior labels at `plus`) are flip-invariant at a free site that lies in no core of the register. -/
def CompPrimFlip : Prop :=
  ∀ (par' : I1FRun.Params) (P : PX.Params) (L : ℕ) (Fr : PP.Reg) (gt : PP.Iv → ℝ × ℝ) (X : PX.State L)
    (z : Fin L), FlipSt z X → FreeAt z X → (∀ c ∈ Fr.cores, z ∉ clip L c.iv) →
      PrimFlip z (I1WTRun.compPrimT par' P Fr gt X)

/-- **(E3) The births.** If no birth's `B` or guard `S` contains `z`, the step datum keeps flip
invariance: unassigned items are carried (rebooked, conjugated by rotations supported on the guards), new
tables are rotated sums of flip-invariant items, rotations are controlled on contexts read inside `S`
(`ctxOut`, `0` off `S`), new gates sit on new cells. Any rule `D`. -/
def StepFlip : Prop :=
  ∀ (P : PX.Params) (L : ℕ) (D : Diag L) (Z : GState L) (R' : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (z : Fin L), FlipSt z Z.st →
      (∀ β ∈ bs, z ∉ clip L β.2.1 ∧ z ∉ clip L β.2.2) → FreeAt z (stepData P D Z R' bs).out.st →
      FlipSt z (stepData P D Z R' bs).out.st

/-! ## 4. The frozen run facts on the local run -/

section Run
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)

/-- **(E4) Freeness goes backwards, and a site free after a step is in no birth's `B`, `S`** of that step
(local run, row witness, clocks up to the row's). -/
def FreeBack : Prop :=
  ∀ L e (r : RowKey) ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ (D : Diag L) (x : coords e → ℝ),
    ∀ k < j, ∀ z : Fin L, FreeAt z (QUGCbStmt.runLD F par' γ L e r D x (k + 1)).Y.st →
      FreeAt z (QUGCbStmt.runLD F par' γ L e r D x k).Y.st ∧
      ∀ β ∈ birthsAt (decH r.1) k, z ∉ clip L β.2.1 ∧ z ∉ clip L β.2.2

/-- **(E5) A free site is in no core of the register** (local run; PCoh's free clause, `QUGCdReg2.pcoh_runLD`,
plus cores inside register cells). -/
def CoreFree : Prop :=
  ∀ L e (r : RowKey) ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ (D : Diag L) (x : coords e → ℝ),
    ∀ k ≤ j, ∀ z : Fin L, FreeAt z (QUGCbStmt.runLD F par' γ L e r D x k).Y.st →
      ∀ c ∈ (QUGCbStmt.runLD F par' γ L e r D x k).F.cores, z ∉ clip L c.iv

/-- **(E6) Non-table atoms after the pass are diagonal** (local run; (J9), `I1MPass.SInv.diag` through
`GFSP2Pass.sinv_cpassC` / `I1WTSupp.sinv_wPassT`). -/
def PassDiag : Prop :=
  ∀ L e (r : RowKey) ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ (D : Diag L) (x : coords e → ℝ),
    ∀ k ≤ j, ∀ i : (QUGCdStmt.passD F par' γ L e r D x k).st.aIdx,
      ¬ ((QUGCdStmt.passD F par' γ L e r D x k).st.atom i).IsTable →
      ((QUGCdStmt.passD F par' γ L e r D x k).st.atom i).op.IsDiag

end Run

/-! ## 5. The induction -/

section Ind
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}

/-- The pass state of clock `k` is `cpassC` of the run state with the completed primitives. -/
theorem passD_eq (D : Diag L) (x : coords e → ℝ) (k : ℕ) :
    QUGCdStmt.passD F par' γ L e r D x k =
      cpassC (WT F par' γ (ofBox e x)).P (QUGCbStmt.runLD F par' γ L e r D x k).Y
        (I1WTRun.compPrimT par' (WT F par' γ (ofBox e x)).P (QUGCbStmt.runLD F par' γ L e r D x k).F
          (QUGCbStmt.runLD F par' γ L e r D x k).gt (QUGCbStmt.runLD F par' γ L e r D x k).Y.st)
        (I1JPass.IsLongF (WT F par' γ (ofBox e x)).P (QUGCbStmt.runLD F par' γ L e r D x k).Y.st) := rfl

/-- **The induction through the local run**: at a decoupled site `z` that stays free and outside every
core and every birth up to clock `t`, every run state and every pass state up to clock `t` satisfies the
invariant. -/
theorem flipSt_runLD (hS : StartFlip) (hC : CpassFlip) (hP : CompPrimFlip) (hT : StepFlip)
    (D : Diag L) (x : coords e → ℝ) (z : Fin L) (hdec : QUSup.Dec (ofBox e x) 0 z) (t : ℕ)
    (hfree : ∀ k ≤ t, FreeAt z (QUGCbStmt.runLD F par' γ L e r D x k).Y.st)
    (hcore : ∀ k ≤ t, ∀ c ∈ (QUGCbStmt.runLD F par' γ L e r D x k).F.cores, z ∉ clip L c.iv)
    (hbs : ∀ k < t, ∀ β ∈ birthsAt (decH r.1) k, z ∉ clip L β.2.1 ∧ z ∉ clip L β.2.2) :
    ∀ k ≤ t, FlipSt z (QUGCbStmt.runLD F par' γ L e r D x k).Y.st ∧
      FlipSt z (QUGCdStmt.passD F par' γ L e r D x k).st := by
  have hpass : ∀ k ≤ t, FlipSt z (QUGCbStmt.runLD F par' γ L e r D x k).Y.st →
      FlipSt z (QUGCdStmt.passD F par' γ L e r D x k).st := by
    intro k hk h
    rw [passD_eq]
    exact hC _ _ _ _ _ z h (hP par' _ _ _ _ _ z h (hfree k hk) (hcore k hk))
  intro k
  induction k with
  | zero =>
    intro h0
    have h : FlipSt z (QUGCbStmt.runLD F par' γ L e r D x 0).Y.st :=
      hS (WT F par' γ (ofBox e x)).P (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L) z hdec
    exact ⟨h, hpass 0 h0 h⟩
  | succ k ih =>
    intro hk
    have hprev := (ih (by omega)).2
    have h : FlipSt z (QUGCbStmt.runLD F par' γ L e r D x (k + 1)).Y.st := by
      have hf := hfree (k + 1) hk
      rw [QUGCdStmt.runLD_succ_Y] at hf ⊢
      exact hT _ _ _ _ _ _ z hprev (hbs k (by omega)) hf
    exact ⟨h, hpass (k + 1) hk h⟩

/-- **EdgeReads at every clock up to the row's, for every point of `Dr''`** (generic in the family): every
non-table atom of the local completed run after the pass of a clock `t ≤ jOf` acts trivially at every
decoupled free site. Contains `QRCov.EdgeReadsPos` (`edgeReadsPos_of_all`) and the clock `jOf`. -/
def EdgeReadsAll (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty →
    ∀ y ∈ Dr'' F par' γ L e n r, ∀ t ≤ jOf F.par e,
      ∀ i : (QUGCdStmt.passD F par' γ L e r.1 (F.D L) y t).st.aIdx,
        ¬ ((QUGCdStmt.passD F par' γ L e r.1 (F.D L) y t).st.atom i).IsTable →
        MFI.SupportedOn (QRCov.freeDec (QUGCdStmt.passD F par' γ L e r.1 (F.D L) y t) e)ᶜ
          ((QUGCdStmt.passD F par' γ L e r.1 (F.D L) y t).st.atom i).op

/-- **`EdgeReadsAll` from the step leaves and the run facts** (any family whose row clock is the witness's,
`hJ`; at `F3`/`F3g` this is `QUSur.jOf_wit`). -/
theorem edgeReadsAll_of (hJ : ∀ {L e} {r : RowKey} {ω H μ j}, RowWit F par' γ L e r ω H μ j → jOf F.par e = j)
    (hS : StartFlip) (hC : CpassFlip) (hP : CompPrimFlip) (hT : StepFlip)
    (hB : FreeBack F par' γ) (hcf : CoreFree F par' γ) (hd : PassDiag F par' γ) :
    EdgeReadsAll F par' γ := by
  intro L e n r hr y hy t ht i hnt
  obtain ⟨ω, H, μ, j, hW⟩ := QPD7.rowWit_of_base hr
  have hj : jOf F.par e = j := hJ hW
  rw [hj] at ht
  apply supp_compl_of_sites
  intro z hz
  have hdec : QUSup.Dec (ofBox e y) 0 z := dec_of_freeDec hz
  have hft : FreeAt z (QUGCbStmt.runLD F par' γ L e r.1 (F.D L) y t).Y.st := free_of_freeDec hz
  -- freeness at every earlier clock, and outside the births
  have hfree : ∀ k ≤ t, FreeAt z (QUGCbStmt.runLD F par' γ L e r.1 (F.D L) y k).Y.st := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => exact hft
    | of_succ k hk' ih => exact (hB L e r.1 ω H μ j hW (F.D L) y k (by omega) z ih).1
  have hbs : ∀ k < t, ∀ β ∈ birthsAt (decH r.1.1) k, z ∉ clip L β.2.1 ∧
      z ∉ clip L β.2.2 :=
    fun k hk => (hB L e r.1 ω H μ j hW (F.D L) y k (by omega) z (hfree (k + 1) hk)).2
  have hcore : ∀ k ≤ t, ∀ c ∈ (QUGCbStmt.runLD F par' γ L e r.1 (F.D L) y k).F.cores,
      z ∉ clip L c.iv :=
    fun k hk => hcf L e r.1 ω H μ j hW (F.D L) y k (by omega) z (hfree k hk)
  have hfl := (flipSt_runLD hS hC hP hT (F.D L) y z hdec t hfree hcore hbs t le_rfl).2
  exact supp_off_of_diag (hd L e r.1 ω H μ j hW (F.D L) y t ht i hnt) (hfl.atom i)

end Ind

/-- **`QRCov.EdgeReadsPos` from `EdgeReadsAll`** (restriction to `1 ≤ t < jOf`). -/
theorem edgeReadsPos_of_all {P : DisorderLaw} {q : Par} {par' : I1FRun.Params} {γ : ℝ}
    (h : EdgeReadsAll (F3 P q) par' γ) : QRCov.EdgeReadsPos P q par' γ :=
  fun L e n r hr y hy t ht _ i hnt => h L e n r hr y hy t ht.le i hnt

end QRCL
