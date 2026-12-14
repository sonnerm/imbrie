import imbrie.QRS5ZRun
import imbrie.QUZiRun
import imbrie.QUZiPass
import imbrie.QLRun
import imbrie.I1WRun
import imbrie.QUO2aRun
import imbrie.QUGCfRun
import imbrie.QRS5Bridge
import imbrie.QRS5PRow
import imbrie.QUZfDefs
import imbrie.QUZp2Pass
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QUGCeRun
import imbrie.QUGCeZone

/-! # QRS5ZZc · `zpass` and `lg` of a provider run from the zone bundle along it

Round of 2026-12-09, item S5Z, prefix `QRS5Z`. Log: `imbrie/QR_S5Z_log.md`.

`ZCRun` lists what the two fields read, at the provider's own states `x_k = runR … k`, `k < jOf`:
`ZC (Kz k) x_k` (what `QRS5Z.zc_runP` produces, modulo `ZCStepP`), `RegF x_k` (the register part is names
only; its operator part is Hermiticity and (F-b)), the reach of one pass `Kz (k+1) ⊆ zonePassR …`
(`box_sub_zonePassR`: diameters of atoms, cells and selected records) and gate one at the closures of the
records booked in `Kz (k+1)` (`QULfLG.lg_recClosS`'s `hg`).

* `zpass_of_zc`: `ZPassR` (the pass maps `ZInv (Kz k)` to `ZInv (Kz (k+1))`) is `QUZ.zc_pass`;
* `lg_of_zc`: local Lemma G (`LocEq (Kz (k+1)) (wPassC x_k) (gpassF x_k.Y)`) is `QULfLG.lg_recClosS` with
  `LocSplit` from `QUZi.locSplitZ`, disjoint cores from the register, `Book` and the records' supports. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP

namespace QRS5Z

open QLRun PX.FC I1WRun QUO2aRun QUGCfRun QRS5 QRS5P QUZ

variable {L : ℕ}

section Row
open QPRun QPT1Def QPT1Price QPRLT1 QUGCeRun QUGCeZone

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- **What `zpass` and `lg` read of a provider run** (see the header). -/
structure ZCRun (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) (R : Prov L) (cn : TabMode) : Prop where
  zc : ∀ k < jOf F.par e, ZC (Kz F par' γ L e r y k) (runR F par' γ L e r R cn y k)
  reg : ∀ k < jOf F.par e, RegF (runR F par' γ L e r R cn y k)
  pass : ∀ k < jOf F.par e, Kz F par' γ L e r y (k + 1) ⊆
    zonePassR (WT F par' γ (ofBox e y)).P
      (cellInt (Kz F par' γ L e r y k) (runR F par' γ L e r R cn y k).Y.st)
      (runR F par' γ L e r R cn y k).Y
  hg : ∀ k < jOf F.par e, ∀ i, (runR F par' γ L e r R cn y k).Y.st.part.phys
      ((runR F par' γ L e r R cn y k).Y.st.ord.entry i).book ⊆ Kz F par' γ L e r y (k + 1) →
    ∀ c ∈ I1WPrim.coreUnits (L := L) (runR F par' γ L e r R cn y k).F (runR F par' γ L e r R cn y k).gt,
      (c.1 ∩ QULocShell.recClos (runR F par' γ L e r R cn y k).Y i).Nonempty → c.2 = 1

variable {r : RowKey} {y : coords e → ℝ} {R : Prov L} {cn : TabMode}

/-- Gate one at the closures gives gate one at the bookings. -/
theorem gateOne_of_hg (Z : ZCRun F par' γ L e r y R cn) {k : ℕ} (hk : k < jOf F.par e) :
    GateOne (Kz F par' γ L e r y (k + 1)) (runR F par' γ L e r R cn y k) :=
  fun i hi c hc hne => Z.hg k hk i hi c hc
    (hne.mono (Finset.inter_subset_inter (Finset.Subset.refl _) (QULocShell.book_sub_recClos _ i)))

/-- **`zpass` of `ProvResid` from the zone bundle along the run** (`QUZ.zc_pass` at every clock). -/
theorem zpass_of_zc (RR : RowReg F par' γ L e r y) (Z : ZCRun F par' γ L e r y R cn) :
    ZPassR F par' γ L e r y R cn := by
  intro k hk _
  have hb : BareF (startL F par' γ L e r y).st := fun j src hk' =>
    ⟨(QUSup.startS_fstartY_any (WT F par' γ (ofBox e y)).P (F.n γ) (maskL e r) (ofBox e y) 0 L
      (F.plus L)).s.diag j, (QUSup.startS_fstartY_any (WT F par' γ (ofBox e y)).P (F.n γ) (maskL e r)
      (ofBox e y) 0 L (F.plus L)).s.bare j src hk'⟩
  have hbk := (bareF_runR par' (WT F par' γ (ofBox e y)) R cn (ofBox e y) 0 (startL F par' γ L e r y)
    I1Geom.reg0 (decH r.1) hb k).1
  have hpm := QUZi.passMeta_of (Z.reg k hk) (provMR RR R cn k hk.le).roster.st hbk RR.hL
    (Kz F par' γ L e r y k)
  exact (zc_pass par' (WT F par' γ (ofBox e y)) (Z.zc k hk).cellInt hpm hbk (Z.pass k hk)
    (gateOne_of_hg Z hk)).s

/-- **`lg` of `ProvResid` from the zone bundle along the run**: local Lemma G of the provider's own pass
(`LocSplit` from `QUZi.locSplitZ`; disjoint cores, `Book`, supports of the records inside the zone). -/
theorem lg_of_zc {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) (RR : RowReg F par' γ L e r y)
    (Z : ZCRun F par' γ L e r y R cn) {k : ℕ} (hk : k < jOf F.par e) :
    LocEq (Kz F par' γ L e r y (k + 1))
      (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R cn y k))
      (I1JPass.gpassF (WT F par' γ (ofBox e y)).P (runR F par' γ L e r R cn y k).Y) := by
  have hA := QUGSep.admG_wit hW
  have hd0 := QUGSep.coreUnits_disjoint (cpar := par') (W := WT F par' γ (ofBox e y)) (D := F.D L)
    (ω := ofBox e y) (o := 0) (Y0 := startL F par' γ L e r y) RR.start.k hA (decH_sorted r.1)
    (QUGSep.sep_loc hW) (fun β hβ => (hA.2.2 β ((QUGSep.mem_loc hW).1 hβ).1).BS)
    (fun β hβ => ((QUGSep.mem_loc hW).1 hβ).1) k
  have hF := (QUGCfRun.wRunR_FK par' (WT F par' γ (ofBox e y)) (ofBox e y) 0 (startL F par' γ L e r y)
    I1Geom.reg0 (decH r.1) R cn (F.D L) k).1
  have hd : (I1WPrim.coreUnits (L := L) (runR F par' γ L e r R cn y k).F
      (runR F par' γ L e r R cn y k).gt).Pairwise (fun c c' => Disjoint c.1 c'.1) := by
    unfold I1WPrim.coreUnits at hd0 ⊢
    rw [List.pairwise_map] at hd0 ⊢
    have hF' : (runR F par' γ L e r R cn y k).F.cores =
        (wRunC par' (WT F par' γ (ofBox e y)) (F.D L) (ofBox e y) 0 (startL F par' γ L e r y)
          I1Geom.reg0 (decH r.1) k).F.cores := congrArg PP.Reg.cores hF
    rw [hF']
    exact hd0
  have hZm : Kz F par' γ L e r y (k + 1) ⊆ Kz F par' γ L e r y k := Kz_succ_sub k
  exact QULfLG.lg_recClosS par' (WT F par' γ (ofBox e y)) _ (Kz F par' γ L e r y (k + 1))
    (QUZi.locSplitZ par' (Z.zc k hk) (Z.reg k hk) hZm (gateOne_of_hg Z hk)) hd
    (prov_book RR R cn k hk.le)
    (fun i hi => (Z.zc k hk).s.ordIn i (hi.trans hZm)) (Z.hg k hk)

end Row

end QRS5Z
