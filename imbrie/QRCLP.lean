import imbrie.QRCLRun
import imbrie.QRCLStep
import imbrie.QRCLStart
import imbrie.QRCLCpass
import imbrie.QRCL0g
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QXFinal3

/-! # QRCLP · EdgeReads inside the joint clock induction (`PassDiag` restructured)

Round of 2026-12-09, item `QRCLP`. Log: `QR_CL_log.md`, section "PassDiag restructuring". Work order:
`QRCLP_workorder.md`.

`QRCLEdge.PassDiag` (items 9–10) was stuck: the promoted atoms of `passD k` have operator `splitT`, whose
diagonality (`SP2.diagC`) is derived only inside the joint induction of `QUGCdRun.ClockLoc`, whose `opIn`
clause at `F3` is the collar `OpIn`, itself derived from `EdgeReadsAll`. The cycle is broken by staging one
clock `t` of the local run as

1. `ClockLoc` at the clocks `< t`   (induction hypothesis)
2. ⇒ `RunSC t`, DT's frame clauses at `t` (`QUGCdRun.h1_wRunC`, `QULp.dtf_wRunC`: clocks `< t` only)
3. ⇒ `diagC t` (DT2 at `t`; the register clause at `t` is QUGCd's theorem `reg_runLD`)
4. ⇒ `SInv (passD t)`, in particular EVERY atom of `passD t` is diagonal (**`passDiagLow`**, proved)
5. ⇒ EdgeReads at `t` (flip invariance, `QRCLEdge`'s step leaves; **`edgeReadsAt_of`**)
6. ⇒ `OpInLoc t` (zone ∩ EdgeReads ∩ strip at `t`, **`opInLoc_at_F3`**; clock `0` needs no EdgeReads)
7. ⇒ `ClockLoc t` (`QUSur.clockLoc_upto`: the other clauses are proved).

No stage at `t` reads a later stage at `t`; stages 2–4 read only `ClockLoc` below `t`. At `t = jOf` only stages
1–5 are needed (EdgeReads at `jOf`), and they read `ClockLoc` at clocks `< jOf` = `LocRunHyp`: the boundary
`k ≤ j` vs `k < jOf` disappears (`jOf = j` at a witness).

* `PassDiagLow` (the restated leaf) and **`passDiagLow`** (proved, any family with `0 ≤ ε`);
* `CompPrimFlipS` (`CompPrimFlip` with the run invariants `SInv`, `HermSt` of the state as extra hypotheses:
  weaker, so easier for item 5), `compPrimFlipS_of`;
* `EdgeReadsAt` (one clock, one input, one rule), **`edgeReadsAt_of`**, **`joint_local`** (generic family:
  `LocRunHyp` and EdgeReads at every clock `≤ jOf` from a per-clock `EdgeReads ⇒ OpInLoc` step);
* at `F3`: **`edgeReadsAll_F3'`**, **`locRunHyp_F3'`**, **`collarOpIn_F3_of'`**, **`collarOpInJ_F3_of'`**,
  **`opInSrcO_of'`**; at `F3g Crec`: **`edgeReadsAll_F3g'`**, **`collarOpIn_F3g_of'`**. Hypotheses: only
  `CompPrimFlipS` and the strip.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRCLP

open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun PX.FC PX.GF QPRun QPT1Def QPT1Price QPRLT1
  QPRLK QXFinal3 QRCL
open Finset

variable {L : ℕ}

/-! ## 1. The restated `PassDiag` (proved) -/

/-- `ClockLoc` of clock `s` of the local run (input `x`, rule `D`). -/
abbrev LocClk (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (D : Diag L)
    (x : coords e → ℝ) (s : ℕ) : Prop :=
  QUGCdRun.ClockLoc par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0
    (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0 (decH r.1) s

/-- **(E6') `PassDiag` in induction form**: at a clock `k ≤ j` of the local run, if `ClockLoc` holds at every
clock BELOW `k`, every atom of the pass state of clock `k` is diagonal (tables included). Replaces the frozen
`QRCLEdge.PassDiag`, which asked the same with no hypothesis on the earlier clocks. -/
def PassDiagLow (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e (r : RowKey) ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ (D : Diag L) (x : coords e → ℝ),
    ∀ k ≤ j, (∀ s < k, LocClk F par' γ L e r D x s) →
      ∀ i : (QUGCdStmt.passD F par' γ L e r D x k).st.aIdx,
        ((QUGCdStmt.passD F par' γ L e r D x k).st.atom i).op.IsDiag

section Gen
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- `RunSC` and `TabSupp` at clock `k` from `ClockLoc` below `k`. -/
theorem runSC_low {e : CD.Key} {r : RowKey} (D : Diag L) (x : coords e → ℝ) {k : ℕ}
    (hlow : ∀ s < k, LocClk F par' γ L e r D x s) :
    SP2.RunSC par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0
      (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) k :=
  (QUGCdRun.h1_wRunC (QUSup.locRun_start F γ L e r x) rfl k hlow k le_rfl).1.1

/-- **`PassDiagLow` is a theorem** (any family with `0 ≤ ε`): stages 2–4 of the clock. -/
theorem passDiagLow (hε : 0 ≤ (F.P γ).ε) : PassDiagLow F par' γ := by
  intro L e r ω H μ j hW D x k hk hlow i
  have h0 := QUSup.locRun_start F γ L e r x
  have hε' : 0 ≤ (WT F par' γ (ofBox e x)).P.ε := hε
  have hsingle : ∀ c, ∃ i, (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L
      (F.plus L)).st.part.cell c = {i} := fun c => ⟨c, Partition.single_cell c⟩
  have hB0 : I1VFrame.FBf (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L
      (F.plus L)).st (cc I1Geom.reg0) := I1VAlong.FBf_of_gates_one _ _ fun _ => rfl
  have hI := QULp.dtf_wRunC (par := par') (W := WT F par' γ (ofBox e x)) (D := D)
    (ω := ofBox e x) (o := 0) (F0 := I1Geom.reg0) (H := decH r.1) rfl hε' h0 hsingle rfl k hlow k le_rfl
  have hR := runSC_low D x hlow
  have hreg := QUGCdReg.reg_runLD hW D x (t := k) (by omega)
  have hd := PX.DT.diagAll_of par' hI.frame hreg.regDisj hI.ord
    (PX.DT.wRunC_FBf par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0
      (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) hB0 k) (fun k => hR.s.diag k) hR.herm hI.tabLoc hI.gap
  have hπ := SP2.primOK_TC par' (WT F par' γ (ofBox e x)).P _ hR.s.passSupp hR.FA hR.herm hR.x2
    (QUGCdReg2.gcell_runLD hW D x (t := k) (by omega)) hreg.K3 (PX.DT.gd_diag_of_diagAll hd)
  exact (SP2.sinv_cpassC (WT F par' γ (ofBox e x)).P _ _ _ hπ hR.s).diag i

end Gen

/-! ## 2. EdgeReads at one clock -/

/-- **(E2b') The completed primitives, with the run invariants of the state available.** As
`QRCLEdge.CompPrimFlip`, with `SInv X` (supports, diagonal atoms) and `HermSt X` as extra hypotheses (inside the
joint induction both hold at every clock: `RunSC`). Weaker than `CompPrimFlip` (`compPrimFlipS_of`). -/
def CompPrimFlipS : Prop :=
  ∀ (par' : I1FRun.Params) (P : PX.Params) (L : ℕ) (Fr : PP.Reg) (gt : PP.Iv → ℝ × ℝ) (X : PX.State L)
    (z : Fin L), I1MPass.SInv X → I1WHerm.HermSt X → FlipSt z X → FreeAt z X →
      (∀ c ∈ Fr.cores, z ∉ clip L c.iv) → PrimFlip z (I1WTRun.compPrimT par' P Fr gt X)

theorem compPrimFlipS_of (h : CompPrimFlip) : CompPrimFlipS :=
  fun par' P L Fr gt X z _ _ h1 h2 h3 => h par' P L Fr gt X z h1 h2 h3

/-- **EdgeReads at one clock `t` of the local run** (input `x`, rule `D`). -/
def EdgeReadsAt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (D : Diag L)
    (x : coords e → ℝ) (t : ℕ) : Prop :=
  ∀ i : (QUGCdStmt.passD F par' γ L e r D x t).st.aIdx,
    ¬ ((QUGCdStmt.passD F par' γ L e r D x t).st.atom i).IsTable →
    MFI.SupportedOn (QRCov.freeDec (QUGCdStmt.passD F par' γ L e r D x t) e)ᶜ
      ((QUGCdStmt.passD F par' γ L e r D x t).st.atom i).op

section Ind
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}

/-- `QRCLEdge.flipSt_runLD` with `CompPrimFlipS` (the run invariants supplied at every clock `≤ t`). -/
theorem flipSt_runLD' (hP : CompPrimFlipS) (D : Diag L) (x : coords e → ℝ) (z : Fin L)
    (hdec : QUSup.Dec (ofBox e x) 0 z) (t : ℕ)
    (hinv : ∀ k ≤ t, I1MPass.SInv (QUGCbStmt.runLD F par' γ L e r D x k).Y.st ∧
      I1WHerm.HermSt (QUGCbStmt.runLD F par' γ L e r D x k).Y.st)
    (hfree : ∀ k ≤ t, FreeAt z (QUGCbStmt.runLD F par' γ L e r D x k).Y.st)
    (hcore : ∀ k ≤ t, ∀ c ∈ (QUGCbStmt.runLD F par' γ L e r D x k).F.cores, z ∉ clip L c.iv)
    (hbs : ∀ k < t, ∀ β ∈ birthsAt (decH r.1) k, z ∉ clip L β.2.1 ∧ z ∉ clip L β.2.2) :
    ∀ k ≤ t, FlipSt z (QUGCbStmt.runLD F par' γ L e r D x k).Y.st ∧
      FlipSt z (QUGCdStmt.passD F par' γ L e r D x k).st := by
  have hpass : ∀ k ≤ t, FlipSt z (QUGCbStmt.runLD F par' γ L e r D x k).Y.st →
      FlipSt z (QUGCdStmt.passD F par' γ L e r D x k).st := by
    intro k hk h
    rw [passD_eq]
    exact cpassFlip _ _ _ _ _ z h
      (hP par' _ _ _ _ _ z (hinv k hk).1 (hinv k hk).2 h (hfree k hk) (hcore k hk))
  intro k
  induction k with
  | zero =>
    intro h0
    have h : FlipSt z (QUGCbStmt.runLD F par' γ L e r D x 0).Y.st :=
      startFlip (WT F par' γ (ofBox e x)).P (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L) z hdec
    exact ⟨h, hpass 0 h0 h⟩
  | succ k ih =>
    intro hk
    have hprev := (ih (by omega)).2
    have h : FlipSt z (QUGCbStmt.runLD F par' γ L e r D x (k + 1)).Y.st := by
      have hf := hfree (k + 1) hk
      rw [QUGCdStmt.runLD_succ_Y] at hf ⊢
      exact stepFlip _ _ _ _ _ _ z hprev (hbs k (by omega)) hf
    exact ⟨h, hpass (k + 1) hk h⟩

/-- **EdgeReads at one clock `t ≤ j`** from `CompPrimFlipS`, the run invariants at the clocks `≤ t` and the
diagonality of the atoms of `passD t` (the other step leaves and run facts are proved: `startFlip`,
`cpassFlip`, `stepFlip`, `freeBack_proof`, `coreFree_proof`). -/
theorem edgeReadsAt_of (hP : CompPrimFlipS) {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) {t : ℕ} (ht : t ≤ j)
    (hinv : ∀ k ≤ t, I1MPass.SInv (QUGCbStmt.runLD F par' γ L e r D x k).Y.st ∧
      I1WHerm.HermSt (QUGCbStmt.runLD F par' γ L e r D x k).Y.st)
    (hd : ∀ i : (QUGCdStmt.passD F par' γ L e r D x t).st.aIdx,
      ((QUGCdStmt.passD F par' γ L e r D x t).st.atom i).op.IsDiag) :
    EdgeReadsAt F par' γ L e r D x t := by
  intro i hnt
  apply supp_compl_of_sites
  intro z hz
  have hdec : QUSup.Dec (ofBox e x) 0 z := dec_of_freeDec hz
  have hft : FreeAt z (QUGCbStmt.runLD F par' γ L e r D x t).Y.st := free_of_freeDec hz
  have hfree : ∀ k ≤ t, FreeAt z (QUGCbStmt.runLD F par' γ L e r D x k).Y.st := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => exact hft
    | of_succ k hk' ih => exact (freeBack_proof F par' γ L e r ω H μ j hW D x k (by omega) z ih).1
  have hbs : ∀ k < t, ∀ β ∈ birthsAt (decH r.1) k, z ∉ clip L β.2.1 ∧ z ∉ clip L β.2.2 :=
    fun k hk => (freeBack_proof F par' γ L e r ω H μ j hW D x k (by omega) z (hfree (k + 1) hk)).2
  have hcore : ∀ k ≤ t, ∀ c ∈ (QUGCbStmt.runLD F par' γ L e r D x k).F.cores, z ∉ clip L c.iv :=
    fun k hk => coreFree_proof F par' γ L e r ω H μ j hW D x k (by omega) z (hfree k hk)
  have hfl := (flipSt_runLD' hP D x z hdec t hinv hfree hcore hbs t le_rfl).2
  exact supp_off_of_diag (hd i) (hfl.atom i)

/-- **Stages 1–5 at one clock**: EdgeReads at a clock `t ≤ j` from `ClockLoc` below `t`. -/
theorem edgeReadsAt_low (hε : 0 ≤ (F.P γ).ε) (hP : CompPrimFlipS) {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) {t : ℕ}
    (ht : t ≤ j) (hlow : ∀ s < t, LocClk F par' γ L e r D x s) : EdgeReadsAt F par' γ L e r D x t := by
  refine edgeReadsAt_of hP hW D x ht (fun k hk => ?_) (passDiagLow hε L e r ω H μ j hW D x t ht hlow)
  have hR := runSC_low (F := F) (par' := par') (γ := γ) D x (k := k) (fun s hs => hlow s (by omega))
  exact ⟨hR.s, hR.herm⟩

/-- **The joint clock induction of the local run** (generic family): given, at every clock `t < jOf`, a
step `EdgeReads at t ⇒ OpInLoc at t` (at `F3`: zone ∩ EdgeReads ∩ strip), the local run satisfies
`LocRunHyp` (`ClockLoc` at every clock `< jOf`) and EdgeReads at every clock `≤ jOf`. -/
theorem joint_local {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hCA : (F.P γ).Cph * F.par.qp + 2 * F.par.G ≤ F.par.A) (hP : CompPrimFlipS)
    {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    (D : Diag L) (x : coords e → ℝ)
    (hop : ∀ t < jOf F.par e, EdgeReadsAt F par' γ L e r D x t → QUSur.OpInLoc F par' γ L e r D x t) :
    QUGCdRun.LocRunHyp F par' γ L e r D x ∧ ∀ t ≤ jOf F.par e, EdgeReadsAt F par' γ L e r D x t := by
  have hJ : jOf F.par e = j := QUSur.jOf_wit hL hW
  have hε : 0 ≤ (F.P γ).ε := hL.valid.ε_pos.le
  have h0 := QUSup.locRun_start F γ L e r x
  have hopAll : ∀ t < jOf F.par e, QUSur.OpInLoc F par' γ L e r D x t := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht
      have hlow : ∀ s < t, LocClk F par' γ L e r D x s :=
        QUSur.clockLoc_upto hL hCA hW D x h0 (M := t) (by omega) (fun s hs => ih s hs (by omega))
      exact hop t ht (edgeReadsAt_low hε hP hW D x (by omega) hlow)
  have hloc := QUSur.locRunHyp_of_opIn hL hCA hW D x h0 hopAll
  exact ⟨hloc, fun t ht => edgeReadsAt_low hε hP hW D x (by omega)
    (fun s hs => hloc.clock s (by omega))⟩

end Ind

/-! ## 3. At `F3` -/

section F3
variable (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}

/-- **Stage 6 at one clock** (`QRCL.opInLoc_all_F3` with EdgeReads at the clock `t` only). -/
theorem opInLoc_at_F3 (hγ : (F3 P q).InRange γ) (hs : CollarStripLe P q par' γ) {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} (hr : (rowBase'' (F3 P q) par' γ L e n r).Nonempty) {y : coords e → ℝ}
    (hy : y ∈ Dr'' (F3 P q) par' γ L e n r) {t : ℕ} (ht : t ≤ jOf (F3 P q).par e)
    (he : EdgeReadsAt (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t) :
    QUSur.OpInLoc (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t := by
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · intro τ i _ _ j hj
    exact j.elim0
  obtain ⟨ω, H, μ, j, hW⟩ := QPD7.rowWit_of_base hr
  have hJ : jOf (F3 P q).par e = j := QUSur.jOf_wit (QUDRFin.legal_F3 P q hγ) hW
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · exact QUSw.opInLoc0_F3_of_chain P q hγ hW (QUSw.hQ_of_rowBase'' hr)
      (QRCol0.chain0_F3 P q par' γ L e ω μ H) ((F3 P q).D L) y
  have hz := QUZi.opInLoc_zone_F3B P q hγ hW hL0 (cp := 833) (r0 := 0) le_rfl (by norm_num)
    (by norm_num) hy.1 (k := t) (by omega)
  intro τ i hi hnt
  by_cases hb : (boxS (F3 P q).bp ((F3 P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e
  · refine hz.2 τ ?_ i hi
    have := QUFinP.hSm_B P q γ (cp := 833) (r0 := 0) (by norm_num) (by norm_num) L e j (ofBox e y) t
      (I1VCompose.tS τ) hb
    rw [hJ] at *
    exact this
  · have h1 := (he i hnt).mono
      (Finset.subset_union_right (s₁ := clip L (I1VCompose.tS τ) ∪ QUFinP.KmB P q 833 0 L e j t))
    have hfar := QRCov.supp_of_compl h1 (hs L e n r hr ω H μ j hW y hy t ht ht1 τ i hb hi hnt)
    exact QRCov.supp_of_compl (hz.1 τ i hi) hfar

/-- The joint induction at `F3` at one point of `Dr''`. -/
theorem joint_F3 (hγ : (F3 P q).InRange γ) (hP : CompPrimFlipS) (hs : CollarStripLe P q par' γ) {L : ℕ}
    {e : CD.Key} {n : ℕ} {r : RowKey''} (hr : (rowBase'' (F3 P q) par' γ L e n r).Nonempty)
    {y : coords e → ℝ} (hy : y ∈ Dr'' (F3 P q) par' γ L e n r) :
    QUGCdRun.LocRunHyp (F3 P q) par' γ L e r.1 ((F3 P q).D L) y ∧
      ∀ t ≤ jOf (F3 P q).par e, EdgeReadsAt (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t := by
  obtain ⟨ω, H, μ, j, hW⟩ := QPD7.rowWit_of_base hr
  exact joint_local (QUDRFin.legal_F3 P q hγ) (QUSur.hCA_F3 P q γ) hP hW ((F3 P q).D L) y
    fun t ht he => opInLoc_at_F3 P q par' hγ hs hr hy ht.le he

/-- **`EdgeReadsAll` at `F3`** from `CompPrimFlipS` and the strip (no `PassDiag`, no circular input). -/
theorem edgeReadsAll_F3' (hγ : (F3 P q).InRange γ) (hP : CompPrimFlipS) (hs : CollarStripLe P q par' γ) :
    EdgeReadsAll (F3 P q) par' γ :=
  fun _ _ _ _ hr _ hy t ht => (joint_F3 P q par' hγ hP hs hr hy).2 t ht

/-- **QUGCd's `LocRunHyp` of the local run at `F3`, every point of `Dr''`** (rule `F.D L`), from the same. -/
theorem locRunHyp_F3' (hγ : (F3 P q).InRange γ) (hP : CompPrimFlipS) (hs : CollarStripLe P q par' γ)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (hr : (rowBase'' (F3 P q) par' γ L e n r).Nonempty)
    {y : coords e → ℝ} (hy : y ∈ Dr'' (F3 P q) par' γ L e n r) :
    QUGCdRun.LocRunHyp (F3 P q) par' γ L e r.1 ((F3 P q).D L) y :=
  (joint_F3 P q par' hγ hP hs hr hy).1

/-- **`QRD7.CollarOpIn` at `F3`** from `CompPrimFlipS` and the strip. -/
theorem collarOpIn_F3_of' (hγ : (F3 P q).InRange γ) (hP : CompPrimFlipS) (hs : CollarStripLe P q par' γ) :
    QRD7.CollarOpIn P q par' γ :=
  collarOpIn_F3_of P q par' hγ (edgeReadsAll_F3' P q par' hγ hP hs) hs

/-- **`QRD4W.CollarOpInJ` at `F3`** from `CompPrimFlipS` and the strip. -/
theorem collarOpInJ_F3_of' (hγ : (F3 P q).InRange γ) (hP : CompPrimFlipS) (hs : CollarStripLe P q par' γ) :
    QRD4W.CollarOpInJ P q par' γ :=
  collarOpInJ_F3_of P q par' hγ (edgeReadsAll_F3' P q par' hγ hP hs) hs

/-- **`QRColP.CollarOpInPos`** from `CompPrimFlipS` and the strip. -/
theorem collarOpInPos_of' (hγ : (F3 P q).InRange γ) (hP : CompPrimFlipS) (hs : CollarStripLe P q par' γ) :
    QRColP.CollarOpInPos P q par' γ :=
  collarOpInPos_of P q par' hγ (edgeReadsAll_F3' P q par' hγ hP hs) hs

end F3

/-- **D4's three facts** (`QRD4O.OpInSrcO`) from `CompPrimFlipS`, the strip and `SampleInDr`. -/
theorem opInSrcO_of' (P : DisorderLaw) (hP : CompPrimFlipS)
    (hs : ∀ γ, (F3 P QUConst.qStar).InRange γ → CollarStripLe P QUConst.qStar QUConst.qStar.par1 γ)
    (hsamp : ∀ γ, (F3 P QUConst.qStar).InRange γ → QRD4W.SampleInDr P γ) : QRD4O.OpInSrcO P :=
  opInSrcO_of P (fun γ hγ => edgeReadsAll_F3' P _ _ hγ hP (hs γ hγ)) hs hsamp

/-! ## 4. At `F3g Crec` -/

section Gen
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}

/-- Stage 6 at one clock at `F3g Crec` (clock `0` is the proved port `QRCL.collarOpIn0g`). -/
theorem opInLoc_at_F3g (hγ : (F3g Crec P q).InRange γ) (hs : CollarStripLeg Crec P q par' γ) {L : ℕ}
    {e : CD.Key} {n : ℕ} {r : RowKey''} (hr : (rowBase'' (F3g Crec P q) par' γ L e n r).Nonempty)
    {y : coords e → ℝ} (hy : y ∈ Dr'' (F3g Crec P q) par' γ L e n r) {t : ℕ}
    (ht : t ≤ jOf (F3g Crec P q).par e)
    (he : EdgeReadsAt (F3g Crec P q) par' γ L e r.1 ((F3g Crec P q).D L) y t) :
    QUSur.OpInLoc (F3g Crec P q) par' γ L e r.1 ((F3g Crec P q).D L) y t := by
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · intro τ i _ _ j hj
    exact j.elim0
  obtain ⟨ω, H, μ, j, hW⟩ := QPD7.rowWit_of_base hr
  have hJ : jOf (F3g Crec P q).par e = j := QUSur.jOf_wit (QUDRFin.legal_F3g P q hγ) hW
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · exact collarOpIn0g P q par' hγ L e n r hr y hy
  have hz := QUZi.opInLoc_zone_F3Bg P q hγ hW hL0 (cp := 833) (r0 := 0) le_rfl (by norm_num)
    (by norm_num) hy.1 (k := t) (by omega)
  intro τ i hi hnt
  by_cases hb : (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆
      resBox e
  · refine hz.2 τ ?_ i hi
    have := QUFinP.hSm_Bg (Crec := Crec) P q γ (cp := 833) (r0 := 0) (by norm_num) (by norm_num) L e j
      (ofBox e y) t (I1VCompose.tS τ) hb
    rw [hJ] at *
    exact this
  · have h1 := (he i hnt).mono
      (Finset.subset_union_right (s₁ := clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg Crec P q 833 0 L e j t))
    have hfar := QRCov.supp_of_compl h1 (hs L e n r hr ω H μ j hW y hy t ht ht1 τ i hb hi hnt)
    exact QRCov.supp_of_compl (hz.1 τ i hi) hfar

/-- The joint induction at `F3g Crec` at one point of `Dr''`. -/
theorem joint_F3g (hγ : (F3g Crec P q).InRange γ) (hP : CompPrimFlipS) (hs : CollarStripLeg Crec P q par' γ)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (hr : (rowBase'' (F3g Crec P q) par' γ L e n r).Nonempty)
    {y : coords e → ℝ} (hy : y ∈ Dr'' (F3g Crec P q) par' γ L e n r) :
    QUGCdRun.LocRunHyp (F3g Crec P q) par' γ L e r.1 ((F3g Crec P q).D L) y ∧
      ∀ t ≤ jOf (F3g Crec P q).par e, EdgeReadsAt (F3g Crec P q) par' γ L e r.1 ((F3g Crec P q).D L) y t := by
  obtain ⟨ω, H, μ, j, hW⟩ := QPD7.rowWit_of_base hr
  exact joint_local (QUDRFin.legal_F3g P q hγ) (QUSur.hCA_F3g (Crec := Crec) P q γ) hP hW
    ((F3g Crec P q).D L) y fun t ht he => opInLoc_at_F3g P q par' hγ hs hr hy ht.le he

/-- **`EdgeReadsAll` at `F3g Crec`** from `CompPrimFlipS` and the strip. -/
theorem edgeReadsAll_F3g' (hγ : (F3g Crec P q).InRange γ) (hP : CompPrimFlipS)
    (hs : CollarStripLeg Crec P q par' γ) : EdgeReadsAll (F3g Crec P q) par' γ :=
  fun _ _ _ _ hr _ hy t ht => (joint_F3g P q par' hγ hP hs hr hy).2 t ht

/-- **`QRD7.CollarOpIng Crec`** from `CompPrimFlipS` and the strip (the clock-0 port is proved). -/
theorem collarOpIn_F3g_of' (hγ : (F3g Crec P q).InRange γ) (hP : CompPrimFlipS)
    (hs : CollarStripLeg Crec P q par' γ) : (QRD7.CollarOpIng Crec) P q par' γ :=
  collarOpIn_F3g_of P q par' hγ (edgeReadsAll_F3g' P q par' hγ hP hs) hs (collarOpIn0g P q par' hγ)

end Gen

end QRCLP
