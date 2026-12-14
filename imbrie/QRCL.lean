import imbrie.QRCLEdge
import imbrie.QRCC0
import imbrie.QRD4O
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QXFinal3
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPRLT2
import imbrie.QRCovFar

/-! # QRCL · the collar at clocks ≥ 1: root theorems from named leaves

Round of 2026-12-09, item `QRCL`. Log: `QR_CL_log.md`. Work order: `QRCL_workorder.md`.

The collar clause at clocks `t ≥ 1` is the intersection of three supports (all site by site):
the zone form (`QUZi.opInLoc_zone_F3B`, proved, support in `clip S_τ ∪ (KmB t)ᶜ`), EdgeReads (support
off the decoupled free sites, `QRCLEdge.EdgeReadsAll`, reduced there to step leaves) and the strip
(`CollarStripLe`, the roster shadow, OPEN and the doubtful item). This file states the strip at EVERY clock
`1 ≤ t ≤ jOf` (so the clock `jOf` of `QRD4W.CollarOpInJ` is the same leaf) and proves:

* `opInLoc_all_F3`: `QUSur.OpInLoc` at every clock `t ≤ jOf` of every witnessed row (clock `0` by
  `QUSw.opInLoc0_F3_of_chain` + `QRCol0.chain0_F3`, which needs no `jOf ≠ 0`);
* **`collarOpIn_F3_of`** (`QRD7.CollarOpIn`), **`collarOpInJ_F3_of`** (`QRD4W.CollarOpInJ`, including
  `jOf = 0`), **`opInSrcO_of`** (`QRD4O.OpInSrcO`, D4's three facts, with `SampleInDr` as given);
* the generic sibling **`collarOpIn_F3g_of`** (`QRD7.CollarOpIng Crec`, the form the generic cone of
  `QRSM.qaStatement_topg` reads), with the clock-0 port `CollarOpIn0g` as a leaf;
* class runs (D3): `ClsEdgeReads`, `ClsStrip` ⇒ `QRCov.ClsFarPos` (`clsFarPos_of`) ⇒
  `QRColP.ClsCollarPos` (`clsCollarPos_of`, with `ClsZone`) ⇒ `QPS6eIv.ClsStepF` (`clsStepF_F3_of`, with
  `QRCC0.clsCollar0_F3`);
* `aT_m1_margin`: the schedule margin used by the `m = 1` case of the paper argument (`QR_CS_log.md` §2.3).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRCL

open MBL ImbrieModel PX PX.RS I1OpStep I1OpRun I1WRun QPRun QPT1Def QPT1Price QPRLT1
  QPRLK QXFinal3

/-! ## 1. The strip at every clock `1 ≤ t ≤ jOf` (OPEN; the roster shadow) -/

/-- **The strip form at every clock `1 ≤ t ≤ jOf`** (`QRCov.CollarStripPos` with `t ≤ jOf` in place of
`t < jOf`): a local non-table atom assigned to a birth `τ` of clock `t` whose box leaves `Q` acts inside
`clip S_τ ∪ KmB t ∪ freeDec`. This is `Dom`. OPEN; see `QR_CL_log.md` §2 for the paper status. -/
def CollarStripLe (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty →
    ∀ ω H μ j, RowWit (F3 P q) par' γ L e r.1 ω H μ j →
    ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, ∀ t ≤ jOf (F3 P q).par e, 1 ≤ t →
      ∀ (τ : TIx L (birthsAt (decH r.1.1) t))
        (i : (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.aIdx),
        ¬ (boxS (F3 P q).bp ((F3 P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QUFinP.KmB P q 833 0 L e j t) ∪
            QRCov.freeDec (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t) e)
          ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.atom i).op

/-- **The strip at ONE clock `t`** (for the work order: `t = 1` involves only start records and words formed
at the first pass, `QR_CL_log.md` §2; `t ≥ 2` needs the recursive shadow lemma). -/
def CollarStripAt (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) (t : ℕ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty →
    ∀ ω H μ j, RowWit (F3 P q) par' γ L e r.1 ω H μ j →
    ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, t ≤ jOf (F3 P q).par e →
      ∀ (τ : TIx L (birthsAt (decH r.1.1) t))
        (i : (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.aIdx),
        ¬ (boxS (F3 P q).bp ((F3 P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QUFinP.KmB P q 833 0 L e j t) ∪
            QRCov.freeDec (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t) e)
          ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.atom i).op

/-- The strip at every clock from the strip clock by clock. -/
theorem collarStripLe_of_at {P : DisorderLaw} {q : Par} {par' : I1FRun.Params} {γ : ℝ}
    (h : ∀ t, 1 ≤ t → CollarStripAt P q par' γ t) : CollarStripLe P q par' γ :=
  fun L e n r hr ω H μ j hW y hy t ht ht1 => h t ht1 L e n r hr ω H μ j hW y hy ht

/-- `CollarStripLe` contains `QRCov.CollarStripPos`. -/
theorem collarStripPos_of_le {P : DisorderLaw} {q : Par} {par' : I1FRun.Params} {γ : ℝ}
    (h : CollarStripLe P q par' γ) : QRCov.CollarStripPos P q par' γ :=
  fun L e n r hr ω H μ j hW y hy t ht ht1 => h L e n r hr ω H μ j hW y hy t ht.le ht1

/-! ## 2. The clause at every clock (F3) -/

section F3
variable (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}

/-- **`QUSur.OpInLoc` at every clock `t ≤ jOf`** of every witnessed row and every point of `Dr''`, from
EdgeReads and the strip. Clock `0` is QUSup/QUSw's cover with `QRCol0.chain0_F3`; tested births are the
zone's inside clause; the other births at `t ≥ 1` are zone ∩ EdgeReads ∩ strip. -/
theorem opInLoc_all_F3 (hγ : (F3 P q).InRange γ) (he : EdgeReadsAll (F3 P q) par' γ)
    (hs : CollarStripLe P q par' γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hr : (rowBase'' (F3 P q) par' γ L e n r).Nonempty) {y : coords e → ℝ}
    (hy : y ∈ Dr'' (F3 P q) par' γ L e n r) {t : ℕ} (ht : t ≤ jOf (F3 P q).par e) :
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
  · have h1 := (he L e n r hr y hy t ht i hnt).mono
      (Finset.subset_union_right (s₁ := clip L (I1VCompose.tS τ) ∪ QUFinP.KmB P q 833 0 L e j t))
    have hfar := QRCov.supp_of_compl h1 (hs L e n r hr ω H μ j hW y hy t ht ht1 τ i hb hi hnt)
    exact QRCov.supp_of_compl (hz.1 τ i hi) hfar

/-- **`QRD7.CollarOpIn` at `F3`** from EdgeReads and the strip (every clock `t < jOf`). -/
theorem collarOpIn_F3_of (hγ : (F3 P q).InRange γ) (he : EdgeReadsAll (F3 P q) par' γ)
    (hs : CollarStripLe P q par' γ) : QRD7.CollarOpIn P q par' γ := by
  intro L e n r hr _ y hy t ht τ i _ hi hnt
  exact opInLoc_all_F3 P q par' hγ he hs hr hy ht.le τ i hi hnt

/-- **`QRD4W.CollarOpInJ` at `F3`** (the clock `jOf`, including `jOf = 0`) from the same two leaves. -/
theorem collarOpInJ_F3_of (hγ : (F3 P q).InRange γ) (he : EdgeReadsAll (F3 P q) par' γ)
    (hs : CollarStripLe P q par' γ) : QRD4W.CollarOpInJ P q par' γ := by
  intro L e n r hr y hy τ i _ hi hnt
  exact opInLoc_all_F3 P q par' hγ he hs hr hy le_rfl τ i hi hnt

/-- **`QRColP.CollarOpInPos`** from the same two leaves. -/
theorem collarOpInPos_of (hγ : (F3 P q).InRange γ) (he : EdgeReadsAll (F3 P q) par' γ)
    (hs : CollarStripLe P q par' γ) : QRColP.CollarOpInPos P q par' γ := by
  intro L e n r hr _ y hy t ht _ τ i _ hi hnt
  exact opInLoc_all_F3 P q par' hγ he hs hr hy ht.le τ i hi hnt

end F3

/-- **D4's three facts** (`QRD4O.OpInSrcO`) from EdgeReads, the strip and `SampleInDr`. -/
theorem opInSrcO_of (P : DisorderLaw)
    (he : ∀ γ, (F3 P QUConst.qStar).InRange γ → EdgeReadsAll (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (hs : ∀ γ, (F3 P QUConst.qStar).InRange γ → CollarStripLe P QUConst.qStar QUConst.qStar.par1 γ)
    (hsamp : ∀ γ, (F3 P QUConst.qStar).InRange γ → QRD4W.SampleInDr P γ) : QRD4O.OpInSrcO P :=
  ⟨fun γ hγ => collarOpIn_F3_of P _ _ hγ (he γ hγ) (hs γ hγ),
    fun γ hγ => collarOpInJ_F3_of P _ _ hγ (he γ hγ) (hs γ hγ), hsamp⟩

/-- **EdgeReads at `F3` from the step leaves and the run facts.** -/
theorem edgeReadsAll_F3 (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3 P q).InRange γ) (hS : StartFlip) (hC : CpassFlip) (hP : CompPrimFlip) (hT : StepFlip)
    (hB : FreeBack (F3 P q) par' γ) (hcf : CoreFree (F3 P q) par' γ) (hd : PassDiag (F3 P q) par' γ) :
    EdgeReadsAll (F3 P q) par' γ :=
  edgeReadsAll_of (fun hW => QUSur.jOf_wit (QUDRFin.legal_F3 P q hγ) hW) hS hC hP hT hB hcf hd

/-! ## 3. Generic siblings at a constant record -/

section Gen
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **The strip at every clock `1 ≤ t ≤ jOf`, at `F3g Crec`.** OPEN (same content as `CollarStripLe`). -/
def CollarStripLeg (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) (q : Par) (par' : I1FRun.Params)
    (γ : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' (F3g Crec P q) par' γ L e n r).Nonempty →
    ∀ ω H μ j, RowWit (F3g Crec P q) par' γ L e r.1 ω H μ j →
    ∀ y ∈ Dr'' (F3g Crec P q) par' γ L e n r, ∀ t ≤ jOf (F3g Crec P q).par e, 1 ≤ t →
      ∀ (τ : TIx L (birthsAt (decH r.1.1) t))
        (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r.1 ((F3g Crec P q).D L) y t).st.aIdx),
        ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r.1 ((F3g Crec P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r.1 ((F3g Crec P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg Crec P q 833 0 L e j t) ∪
            QRCov.freeDec (QUGCdStmt.passD (F3g Crec P q) par' γ L e r.1 ((F3g Crec P q).D L) y t) e)
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r.1 ((F3g Crec P q).D L) y t).st.atom i).op

/-- **The clock-0 clause at `F3g Crec`** (port of `QRCol0.collarOpIn_clock0` / `QUSw.opInLoc0_F3_of_chain`
to the generic family). A leaf: mechanical port. -/
def CollarOpIn0g (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) (q : Par) (par' : I1FRun.Params)
    (γ : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' (F3g Crec P q) par' γ L e n r).Nonempty →
    ∀ y ∈ Dr'' (F3g Crec P q) par' γ L e n r,
      QUSur.OpInLoc (F3g Crec P q) par' γ L e r.1 ((F3g Crec P q).D L) y 0

/-- **`QUSur.OpInLoc` at every clock `t ≤ jOf` at `F3g Crec`.** -/
theorem opInLoc_all_F3g (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (he : EdgeReadsAll (F3g Crec P q) par' γ)
    (hs : CollarStripLeg Crec P q par' γ) (h0 : CollarOpIn0g Crec P q par' γ) {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} (hr : (rowBase'' (F3g Crec P q) par' γ L e n r).Nonempty) {y : coords e → ℝ}
    (hy : y ∈ Dr'' (F3g Crec P q) par' γ L e n r) {t : ℕ} (ht : t ≤ jOf (F3g Crec P q).par e) :
    QUSur.OpInLoc (F3g Crec P q) par' γ L e r.1 ((F3g Crec P q).D L) y t := by
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · intro τ i _ _ j hj
    exact j.elim0
  obtain ⟨ω, H, μ, j, hW⟩ := QPD7.rowWit_of_base hr
  have hJ : jOf (F3g Crec P q).par e = j := QUSur.jOf_wit (QUDRFin.legal_F3g P q hγ) hW
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · exact h0 L e n r hr y hy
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
  · have h1 := (he L e n r hr y hy t ht i hnt).mono
      (Finset.subset_union_right (s₁ := clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg Crec P q 833 0 L e j t))
    have hfar := QRCov.supp_of_compl h1 (hs L e n r hr ω H μ j hW y hy t ht ht1 τ i hb hi hnt)
    exact QRCov.supp_of_compl (hz.1 τ i hi) hfar

/-- **`QRD7.CollarOpIng Crec`** (the generic cone's collar input) from EdgeReads, the strip and the
clock-0 port. -/
theorem collarOpIn_F3g_of (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (he : EdgeReadsAll (F3g Crec P q) par' γ)
    (hs : CollarStripLeg Crec P q par' γ) (h0 : CollarOpIn0g Crec P q par' γ) :
    (QRD7.CollarOpIng Crec) P q par' γ := by
  intro L e n r hr _ y hy t ht τ i _ hi hnt
  exact opInLoc_all_F3g P q par' hγ he hs h0 hr hy ht.le τ i hi hnt

/-- **EdgeReads at `F3g Crec`** from the step leaves and the run facts. -/
theorem edgeReadsAll_F3g (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (hS : StartFlip) (hC : CpassFlip) (hP : CompPrimFlip) (hT : StepFlip)
    (hB : FreeBack (F3g Crec P q) par' γ) (hcf : CoreFree (F3g Crec P q) par' γ)
    (hd : PassDiag (F3g Crec P q) par' γ) : EdgeReadsAll (F3g Crec P q) par' γ :=
  edgeReadsAll_of (fun hW => QUSur.jOf_wit (QUDRFin.legal_F3g P q hγ) hW) hS hC hP hT hB hcf hd

end Gen

/-! ## 4. The class runs (D3), clocks `1 ≤ k ≤ j` -/

section Cls
open QPT2Cat QPT2Cover QPRLT2
open QRCov (KmC ZC ZF)

/-- **EdgeReads on the two class states** (completed filtered `ZC`, formal `ZF`) at clocks `1 ≤ k ≤ j`:
every non-table atom acts trivially at the decoupled free sites (outside `[lo e, hi e + 1]`, `e` the class
key; the class sample `ext (QuC e) ω` is decoupled there, `QRCol.ext_out`). OPEN: the same invariant
`FlipSt` through `R2F` (filter `flC`) and through `gpassF` (rule primitives). -/
def ClsEdgeReads (T : T2Par) (F : RuleFam) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k →
      (∀ a : (ZC T F γ L ω j i c k).st.aIdx, ¬ ((ZC T F γ L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn (QRCov.freeDec (ZC T F γ L ω j i c k) (key F γ ω L j i))ᶜ
          ((ZC T F γ L ω j i c k).st.atom a).op) ∧
      (∀ a : (ZF T F γ L ω j i c k).st.aIdx, ¬ ((ZF T F γ L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn (QRCov.freeDec (ZF T F γ L ω j i c k) (key F γ ω L j i))ᶜ
          ((ZF T F γ L ω j i c k).st.atom a).op)

/-- **The class strip** (the class `Dom`): the class far form with the decoupled free sites added. OPEN. -/
def ClsStrip (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k →
      (∀ τ : TIx L (birthsAt c.hist k), ¬ clip L (I1VCompose.tS τ) ⊆ KmC F γ r0 cp L ω j i c k →
        ∀ a : (ZC T F γ L ω j i c k).st.aIdx, AsgAtom (ZC T F γ L ω j i c k) (tB τ) a →
        ¬ ((ZC T F γ L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ KmC F γ r0 cp L ω j i c k) ∪
            QRCov.freeDec (ZC T F γ L ω j i c k) (key F γ ω L j i))
          ((ZC T F γ L ω j i c k).st.atom a).op) ∧
      (∀ τ : TIx L (birthsAt c.hist k), ¬ clip L (I1VCompose.tS τ) ⊆ KmC F γ r0 cp L ω j i c k →
        ∀ a : (ZF T F γ L ω j i c k).st.aIdx, AsgAtom (ZF T F γ L ω j i c k) (tB τ) a →
        ¬ ((ZF T F γ L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ KmC F γ r0 cp L ω j i c k) ∪
            QRCov.freeDec (ZF T F γ L ω j i c k) (key F γ ω L j i))
          ((ZF T F γ L ω j i c k).st.atom a).op)

/-- **The class far form from class EdgeReads and the class strip.** -/
theorem clsFarPos_of {T : T2Par} {F : RuleFam} {γ : ℝ} {r0 cp : ℕ} (he : ClsEdgeReads T F γ)
    (hs : ClsStrip T F γ r0 cp) : QRCov.ClsFarPos T F γ r0 cp := by
  intro L ω j i t hj hfl c hcd k hk hk1
  obtain ⟨e1, e2⟩ := he L ω j i t hj hfl c hcd k hk hk1
  obtain ⟨s1, s2⟩ := hs L ω j i t hj hfl c hcd k hk hk1
  refine ⟨fun τ hτ a ha hnt => ?_, fun τ hτ a ha hnt => ?_⟩
  · exact QRCov.supp_of_compl ((e1 a hnt).mono Finset.subset_union_right) (s1 τ hτ a ha hnt)
  · exact QRCov.supp_of_compl ((e2 a hnt).mono Finset.subset_union_right) (s2 τ hτ a ha hnt)

/-- **`QRColP.ClsCollarPos`** from the class zone bundle, class EdgeReads and the class strip. -/
theorem clsCollarPos_of {T : T2Par} {F : RuleFam} {γ : ℝ} {r0 cp : ℕ} (hz : QRD3.ClsZone T F γ r0 cp)
    (he : ClsEdgeReads T F γ) (hs : ClsStrip T F γ r0 cp) : QRColP.ClsCollarPos T F γ r0 cp :=
  QRCov.clsCollarPos_of_far hz (clsFarPos_of he hs)

/-- **D3's `ClsStepF` at `F3`** from `ClsZone`, class EdgeReads and the class strip (clock 0 is
`QRCC0.clsCollar0_F3`). -/
theorem clsStepF_F3_of (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp : 762 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) (hz : QRD3.ClsZone (T3 P q) (F3 P q) γ r0 cp)
    (he : ClsEdgeReads (T3 P q) (F3 P q) γ) (hs : ClsStrip (T3 P q) (F3 P q) γ r0 cp) :
    QPS6eIv.ClsStepF (T3 P q) (F3 P q) γ r0 cp :=
  QRColP.clsStepF_F3_of_split P q hγ hcp hcp' hr0 hz (QRCC0.clsCollar0_F3 P q hγ r0 cp)
    (clsCollarPos_of hz he hs)

end Cls

/-! ## 5. The schedule margin of the `m = 1` case (paper check, `QR_CL_log.md` §2) -/

/-- **`a_{K+2} ≥ 2 a_K + a′_K + 3` on `F3`'s schedule** (`a′_K = ⌊39 a_K / 40⌋`): a one-shell local word
whose seed is within one of the floor has grade `≤ 2a_K + a′_K`, so adding the grade-2 crossing atom keeps it
below the next window top (`QR_CS_log.md` §2.3; at `K = 1`: `119 + 2 < 129`). -/
theorem aT_m1_margin (K : ℕ) :
    2 * QPConstEx.aT K + 39 * QPConstEx.aT K / 40 + 3 ≤ QPConstEx.aT (K + 2) := by
  rcases K with _ | n
  · simp [QPConstEx.aT_zero, QPConstEx.aT_succ_succ, QPConstEx.aT_one]
  · have h1 : QPConstEx.aT (n + 1 + 2) = 9 * QPConstEx.aT (n + 1 + 1) / 5 :=
      QPConstEx.aT_succ_succ (n + 1)
    have h2 : QPConstEx.aT (n + 1 + 1) = 9 * QPConstEx.aT (n + 1) / 5 := QPConstEx.aT_succ_succ n
    have h3 := QPConstEx.aT_ge n
    omega

end QRCL
