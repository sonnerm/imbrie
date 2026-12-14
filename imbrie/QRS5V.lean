import imbrie.QRS5SAsm
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QUO2aRun
import imbrie.QUGCfStep
import imbrie.QRS5Bridge
import imbrie.QRS5PRow
import imbrie.QUZfDefs
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QUGCbStmt
import imbrie.QUGCeRun
import imbrie.QUGCeZone

/-! # QRS5V · `ProvIn` of D8's pair with `rot` and `step` discharged

Round of 2026-12-09, item S5V, prefix `QRS5V`. Log: `imbrie/QR_S5V_log.md`. New file; nothing upstream edited.

`QRS5S` discharged `step` (`ZCStepP`) for D8's pair from `asg` and `rot`. Here `rot` is removed as an input:

* `ZCStepP`'s own hypothesis is `ZC (Kz (k+1))` of the PASS state, whose `ZInv` gives `RotSupp` of the
  run's own rotations there (`QRS5.rotSupp_own_zone`, with `GuardSepZ` from `asg`, `QRS5Z.gs_prov`). So
  the step needs no `rot` input (`zcStepP_own'`, `zcStepP_ringFrz'`).
* `ZC` along the run then follows from `reg`, `pass`, `hg` and the step (`zc_rowP`, the two halves of
  `QRS5Z.zc_runP`), and `ZC (Kz (k+1))` after every pass gives `rot` outright (`rot_own`, `rot_ringFrz`).
* For `ringFrz` the births outside `T` are ring births (`hTT`); their rotations are frames of the run at
  `x`, read only through the `out` clause of `RotSupp` (`near` is vacuous: ring guards miss `Kz`). That
  clause is the named input **`FrzOut`** (W4 of the work order: from the own run at `x` and
  `Kz` being the same at `x` and `y`, `QRS5VKz`).

Headlines: `zcStepP_own'`, `zcStepP_ringFrz'`, `zc_rowP`, `rot_own`, `rot_ringFrz`, **`provIn_own'`**,
**`provIn_ringFrz'`**: `ProvIn` of D8's pair from `PairIn`, `FrzOut` and `ProvRest'`
(`reg`, `pass`, `hg` only). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset
open MBL ImbrieModel PX PX.PW PX.RS

namespace QRS5V

open PX.FC I1OpRun I1WRun QUO2aRun QUGCfStep QRS5 QRS5P QUZ
open QPRun QPT1Def QPT1Price QPRLT1 QUGCbStmt QUGCeRun QUGCeZone QRS5S

variable {L : ℕ}

section Asm
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- **The per-provider fields that stay open** (tables mode `false`): `QRS5S.ProvRest` without `rot`. -/
structure ProvRest' (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) (R : Prov L) : Prop where
  reg : ∀ k < jOf F.par e, RegF (runR F par' γ L e r R (fun _ _ => false) y k)
  pass : ∀ k < jOf F.par e, Kz F par' γ L e r y (k + 1) ⊆
    zonePassR (WT F par' γ (ofBox e y)).P
      (cellInt (Kz F par' γ L e r y k) (runR F par' γ L e r R (fun _ _ => false) y k).Y.st)
      (runR F par' γ L e r R (fun _ _ => false) y k).Y
  hg : ∀ k < jOf F.par e, ∀ i, (runR F par' γ L e r R (fun _ _ => false) y k).Y.st.part.phys
      ((runR F par' γ L e r R (fun _ _ => false) y k).Y.st.ord.entry i).book ⊆
        Kz F par' γ L e r y (k + 1) →
    ∀ c ∈ I1WPrim.coreUnits (L := L) (runR F par' γ L e r R (fun _ _ => false) y k).F
        (runR F par' γ L e r R (fun _ _ => false) y k).gt,
      (c.1 ∩ QULocShell.recClos (runR F par' γ L e r R (fun _ _ => false) y k).Y i).Nonempty → c.2 = 1

/-- **FROZEN (W4). The frozen ring frames of `ringFrz` are supported off the zone at `y`**: at a clock
`k < jOf`, a birth outside `T` (a ring birth when `Tested ⊆ T`) with nonempty `B` gets the frame of the
own run at `x`, and that frame acts on its guard and the sites off `Kz y (k+1)`. -/
def FrzOut (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (T : Bix → Prop) (x y : coords e → ℝ) : Prop :=
  ∀ k < jOf F.par e, ∀ c ∈ (decH r.1).trips k, ¬ T (k, c) → (clip L c.2.1).Nonempty →
    MFI.SupportedOn (clip L c.2.2 ∪ (Kz F par' γ L e r y (k + 1))ᶜ)
      (framesR F par' γ L e r (ownAt F γ L e x) (fun _ _ => false) x (k, c) : Op L)

/-- `RotSupp` of the own rotations at the pass state of ANY provider run, from `ZInv` of that pass state at
`Kz (k+1)` and the formal `AsgMR` (via `gs_prov`). -/
theorem rotSupp_own_pass {r : RowKey} {y : coords e → ℝ} (RR : RowReg F par' γ L e r y) (R : Prov L)
    {k : ℕ} (hk : k < jOf F.par e)
    (hA : QULh.AsgMR (WT F par' γ (ofBox e y)).P
      (I1JPass.gpassF (WT F par' γ (ofBox e y)).P (QPLR.fZ (WT F par' γ (ofBox e y)) (F.D L)
        (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) k)) (birthsAt (decH r.1) k)
      (Kz F par' γ L e r y (k + 1)))
    (hz : QUSv.ZInv (Kz F par' γ L e r y (k + 1))
      (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R (fun _ _ => false) y k)).st) :
    RotSupp (fun c => ownAt F γ L e y k c
      (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R (fun _ _ => false) y k)))
      ((decH r.1).trips k) (Kz F par' γ L e r y (k + 1)) :=
  rotSupp_own_zone _ (F.D L) hz subset_rfl (QRS5Z.gs_prov RR R (fun _ _ => false) hk hA) k

/-- `RotSupp` of `ringFrz` at its own pass state: own rotations on `T` (`rotSupp_own_pass`), frozen frames
off `T` (`FrzOut` for `out`; `near` is vacuous, a ring guard missing `Kz`). -/
theorem rotSupp_ringFrz_pass {r : RowKey} {x y : coords e → ℝ} (RR : RowReg F par' γ L e r y)
    (T : Bix → Prop) (hTT : ∀ j q, Tested F γ L e r y j q → T (j, q)) (hfo : FrzOut F par' γ L e r T x y)
    {k : ℕ} (hk : k < jOf F.par e)
    (hA : QULh.AsgMR (WT F par' γ (ofBox e y)).P
      (I1JPass.gpassF (WT F par' γ (ofBox e y)).P (QPLR.fZ (WT F par' γ (ofBox e y)) (F.D L)
        (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) k)) (birthsAt (decH r.1) k)
      (Kz F par' γ L e r y (k + 1)))
    (hz : QUSv.ZInv (Kz F par' γ L e r y (k + 1))
      (wPassC par' (WT F par' γ (ofBox e y))
        (runR F par' γ L e r (QPD8b.ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x y)
          (fun _ _ => false) y k)).st) :
    RotSupp (fun c => QPD8b.ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x y k c
      (wPassC par' (WT F par' γ (ofBox e y))
        (runR F par' γ L e r (QPD8b.ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x y)
          (fun _ _ => false) y k)))
      ((decH r.1).trips k) (Kz F par' γ L e r y (k + 1)) := by
  have ho := rotSupp_own_pass RR
    (QPD8b.ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x y) hk hA hz
  have gs := QRS5Z.gs_prov RR
    (QPD8b.ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x y) (fun _ _ => false) hk hA
  refine ⟨fun c hc hB => ?_, fun c hc hB hS => ?_⟩
  · by_cases hT : T (k, c)
    · have := ho.out c hc hB
      simp only [QPD8b.ringFrz, mixProv, hT, ↓reduceIte]
      exact this
    · simp only [QPD8b.ringFrz, mixProv, hT, ↓reduceIte, frzProv]
      exact hfo k hk c hc hT hB
  · by_cases hT : T (k, c)
    · have := ho.near c hc hB hS
      simp only [QPD8b.ringFrz, mixProv, hT, ↓reduceIte]
      exact this
    · exfalso
      have hR : Ring F γ L e r y k c := by
        rcases tested_or_ring F γ L e r y hc hk with ht | hR
        · exact absurd (hTT k c ht) hT
        · exact hR
      have hd := ringFar_zone (F := F) (par' := par') (γ := γ) (L := L) (e := e) r y k c hR
      obtain ⟨z, hz⟩ := hB
      have hzS : z ∈ clip L c.2.2 := clip_mono (gs.BS c hc) hz
      exact Finset.disjoint_left.1 hd hzS (hS hzS)

/-- **`ZCStepP` for the own provider with no `rot` input**: `rot` is read off the step's own hypothesis
(`ZC` of the pass state). -/
theorem zcStepP_own' {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {y : coords e → ℝ} (RR : RowReg F par' γ L e r y) {k : ℕ} (hk : k < jOf F.par e)
    (hA : QULh.AsgMR (WT F par' γ (ofBox e y)).P
      (I1JPass.gpassF (WT F par' γ (ofBox e y)).P (QPLR.fZ (WT F par' γ (ofBox e y)) (F.D L)
        (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) k)) (birthsAt (decH r.1) k)
      (Kz F par' γ L e r y (k + 1))) :
    QRS5Z.ZCStepP par' (WT F par' γ (ofBox e y)) (ownAt F γ L e y) (fun _ _ => false) (ofBox e y) 0
      (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) (Kz F par' γ L e r y (k + 1)) k := fun hz =>
  zcStepP_own hL hW RR hk hA (rotSupp_own_pass RR (ownAt F γ L e y) hk hA hz.s) hz

/-- **`ZCStepP` for `ringFrz` with no `rot` input** (`FrzOut` for the ring births). -/
theorem zcStepP_ringFrz' {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {x y : coords e → ℝ} (RR : RowReg F par' γ L e r y) (T : Bix → Prop)
    (hTT : ∀ j q, Tested F γ L e r y j q → T (j, q)) (hfo : FrzOut F par' γ L e r T x y)
    {k : ℕ} (hk : k < jOf F.par e)
    (hA : QULh.AsgMR (WT F par' γ (ofBox e y)).P
      (I1JPass.gpassF (WT F par' γ (ofBox e y)).P (QPLR.fZ (WT F par' γ (ofBox e y)) (F.D L)
        (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) k)) (birthsAt (decH r.1) k)
      (Kz F par' γ L e r y (k + 1))) :
    QRS5Z.ZCStepP par' (WT F par' γ (ofBox e y))
      (QPD8b.ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x y) (fun _ _ => false)
      (ofBox e y) 0 (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) (Kz F par' γ L e r y (k + 1)) k :=
  fun hz => zcStepP_ringFrz hL hW RR T hTT hk hA
    (rotSupp_ringFrz_pass RR T hTT hfo hk hA hz.s) hz

/-- **`ZC` along a provider run, before and after every pass** (`QRS5Z.zc_row` with the fields of
`ProvIn` other than `rot`, `asg`, `span0` given separately, and both halves of `zc_runP`). -/
theorem zc_rowP {r : RowKey} {y : coords e → ℝ} (RR : RowReg F par' γ L e r y) (R : Prov L)
    (P : ProvRest' F par' γ L e r y R)
    (hst : ∀ k < jOf F.par e, QRS5Z.ZCStepP par' (WT F par' γ (ofBox e y)) R (fun _ _ => false)
      (ofBox e y) 0 (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) (Kz F par' γ L e r y (k + 1)) k) :
    (∀ k ≤ jOf F.par e, ZC (Kz F par' γ L e r y k) (runR F par' γ L e r R (fun _ _ => false) y k)) ∧
      ∀ k < jOf F.par e, ZC (Kz F par' γ L e r y (k + 1))
        ⟨wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R (fun _ _ => false) y k),
          (runR F par' γ L e r R (fun _ _ => false) y k).F,
          (runR F par' γ L e r R (fun _ _ => false) y k).gt⟩ := by
  have h0 := QUSup.startS_fstartY_any (WT F par' γ (ofBox e y)).P (F.n γ) (maskL e r) (ofBox e y) 0 L
    (F.plus L)
  have hb : BareF (startL F par' γ L e r y).st := fun j src hk' => ⟨h0.s.diag j, h0.s.bare j src hk'⟩
  have hz0 : ZC (Kz F par' γ L e r y 0) (runR F par' γ L e r R (fun _ _ => false) y 0) :=
    QUZ.F.zc_wRunC_zero par' (WT F par' γ (ofBox e y)) (F.D L) (ofBox e y) 0 _ I1Geom.reg0 (decH r.1) h0
      (fun c => ⟨_, Partition.single_cell c⟩) rfl _
  refine QRS5Z.zc_runP par' (WT F par' γ (ofBox e y)) R (fun _ _ => false) (ofBox e y) 0
    (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) (Kz F par' γ L e r y)
    (fun k => Kz F par' γ L e r y (k + 1)) (jOf F.par e) hz0 hb (fun k hk => ?_)
  have hbk := (QRS5Z.bareF_runR par' (WT F par' γ (ofBox e y)) R (fun _ _ => false) (ofBox e y) 0
    (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) hb k).1
  exact
    { pm := QUZi.passMeta_of (P.reg k hk) (provMR RR R (fun _ _ => false) k hk.le).roster.st hbk RR.hL _
      pass := P.pass k hk
      gate := fun i hi c hc hne => P.hg k hk i hi c hc
        (hne.mono (Finset.inter_subset_inter (Finset.Subset.refl _) (QULocShell.book_sub_recClos _ i)))
      step := hst k hk
      next := kz_sub_zoneStep _ ((local_clauses RR).1 k hk) }

/-- **`rot` of the own provider**, derived. -/
theorem rot_own {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {y : coords e → ℝ} (RR : RowReg F par' γ L e r y) (S : PairIn F par' γ L e r y)
    (P : ProvRest' F par' γ L e r y (ownAt F γ L e y)) :
    ∀ k < jOf F.par e, RotSupp
      (fun c => ownAt F γ L e y k c (wPassC par' (WT F par' γ (ofBox e y))
        (runR F par' γ L e r (ownAt F γ L e y) (fun _ _ => false) y k)))
      ((decH r.1).trips k) (Kz F par' γ L e r y (k + 1)) := fun k hk =>
  rotSupp_own_pass RR (ownAt F γ L e y) hk (S.asg k hk)
    ((zc_rowP RR (ownAt F γ L e y) P (fun k' hk' => zcStepP_own' hL hW RR hk' (S.asg k' hk'))).2 k hk).s

/-- **`ProvIn` of the own provider** from `PairIn` and `ProvRest'` (`step` and `rot` discharged). -/
theorem provIn_own' {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {y : coords e → ℝ} (RR : RowReg F par' γ L e r y) (S : PairIn F par' γ L e r y)
    (P : ProvRest' F par' γ L e r y (ownAt F γ L e y)) :
    QRS5Z.ProvIn F par' γ L e r y (ownAt F γ L e y) (fun _ _ => false) where
  step := fun k hk => zcStepP_own' hL hW RR hk (S.asg k hk)
  reg := P.reg
  pass := P.pass
  hg := P.hg
  asg := S.asg
  rot := rot_own hL hW RR S P
  span0 := S.span0

/-- **`rot` of `ringFrz`**, derived (`FrzOut` for the ring births). -/
theorem rot_ringFrz {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {x y : coords e → ℝ} (RR : RowReg F par' γ L e r y) (T : Bix → Prop)
    (hTT : ∀ j q, Tested F γ L e r y j q → T (j, q)) (hfo : FrzOut F par' γ L e r T x y)
    (S : PairIn F par' γ L e r y)
    (P : ProvRest' F par' γ L e r y (QPD8b.ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x y)) :
    ∀ k < jOf F.par e, RotSupp
      (fun c => QPD8b.ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x y k c
        (wPassC par' (WT F par' γ (ofBox e y))
          (runR F par' γ L e r (QPD8b.ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x y)
            (fun _ _ => false) y k)))
      ((decH r.1).trips k) (Kz F par' γ L e r y (k + 1)) := fun k hk =>
  rotSupp_ringFrz_pass RR T hTT hfo hk (S.asg k hk)
    ((zc_rowP RR _ P (fun k' hk' => zcStepP_ringFrz' hL hW RR T hTT hfo hk' (S.asg k' hk'))).2 k hk).s

/-- **`ProvIn` of `ringFrz T ownAt false x y`** from `PairIn`, `FrzOut` and `ProvRest'`. -/
theorem provIn_ringFrz' {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {x y : coords e → ℝ} (RR : RowReg F par' γ L e r y) (T : Bix → Prop)
    (hTT : ∀ j q, Tested F γ L e r y j q → T (j, q)) (hfo : FrzOut F par' γ L e r T x y)
    (S : PairIn F par' γ L e r y)
    (P : ProvRest' F par' γ L e r y (QPD8b.ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x y)) :
    QRS5Z.ProvIn F par' γ L e r y (QPD8b.ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x y)
      (fun _ _ => false) where
  step := fun k hk => zcStepP_ringFrz' hL hW RR T hTT hfo hk (S.asg k hk)
  reg := P.reg
  pass := P.pass
  hg := P.hg
  asg := S.asg
  rot := rot_ringFrz hL hW RR T hTT hfo S P
  span0 := S.span0

end Asm

end QRS5V
