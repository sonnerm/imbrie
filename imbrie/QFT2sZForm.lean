import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QFT2sR3Frz
import imbrie.QPRLT2
import imbrie.QPRun
import imbrie.QPS6eIvT2
import imbrie.QPS6eLgRRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QRCC0
import imbrie.QRD3B
import imbrie.QRD3R
import imbrie.QULeSupp
import imbrie.QULhMeta
import imbrie.QULtBox
import imbrie.QULtIv
import imbrie.QUSurForm
import imbrie.QXFinal3

/-! # QFT2sZForm · roster isomorphism of the completed and the formal class state

Log: `QF_T2S_ZFORM_log.md`. Round 3, t2s, worker `t2s-r3-zform`. New file; nothing existing is edited.

* **Part A** (roster transfer). `freeDec_rIso`: `QRCov.freeDec Z' e = QRCov.freeDec Z e` (it reads only the
  partition and the cell flags `isPart`, both carried by `RIso`).
* **Part B** (the two class states have the same roster). `rIso_run` (generic) and `rIso_cls` (at `F3g`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QFT2sZForm

open ImbrieModel PX PX.RS QPRun I1OpRun I1WRun QXFinal3 QPT2Cat QPT2Cover QPRLT2 I1OpStep
open QRD3B (ZCg flId)

variable {L : ℕ}

/-! ## Part A. The roster transfer -/

/-- **`freeDec` is a roster function**: it reads the partition and the cell flags only. -/
theorem freeDec_rIso {Z Z' : PW.GState L} (h : Nonempty (I1QRel.RIso Z Z')) (e : CD.Key) :
    QRCov.freeDec Z' e = QRCov.freeDec Z e := by
  obtain ⟨r⟩ := h
  obtain ⟨W', rfl⟩ := I1QOver.GOver.exists_eq r.part_eq
  obtain ⟨x, -, -, -, -⟩ := I1QOver.RIso.exists_toO (W := I1QOver.GOver.of Z) (W' := W') r
  have hp : W'.gs.st.isPart = Z.st.isPart := x.isPart
  ext z
  simp only [QRCov.freeDec, Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun _ => by
    rw [show W'.sv.isPart = Z.st.isPart from hp]

/-! ## Part B. The roster isomorphism of the completed and the formal class state -/

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- Generic form: the completed pass state of the unfiltered run and the formal pass state have the same roster. -/
theorem rIso_run {par : I1FRun.Params} {W : WPar} {D : RS.Diag L} {ω : Disorder} {o : ℤ} {Y0 : PW.GState L}
    {F0 : PP.Reg} {H : I1Hist.Hist} (hk : Y0.st.k = 1) (hs : H.Pairwise (fun β β' => β.k ≤ β'.k))
    (hP : W.P.Valid) (hgf : I1QPass.PendGF Y0.st) (k : ℕ) :
    Nonempty (I1QRel.RIso (FC.wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H (fun _ => id) k))
      (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H k))) := by
  rw [QPS6eLgR.runF_id_eq]
  exact (QULe.sameRoster_run hk hs hP hgf k).2

/-- **The completed and the formal class state have the same roster** (any clock `k`, any `LocData` class, at
`F3g Crec`; needs only `AJGood.UnitBox ω`). Direct: `QULe.sameRoster_run` along the class run, with the identity
filter (`QPS6eLgR.runF_id_eq`); it does not use the point identification of the completed state. -/
theorem rIso_cls (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {L : ℕ} {ω : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} (i : (St (F3g Crec P q) γ ω L j).ord.idx) (c : T2Class)
    (hcd : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) (k : ℕ) :
    Nonempty (I1QRel.RIso (ZCg (T3g Crec P q) (F3g Crec P q) γ flId L ω j i c k)
      (QRCov.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j i c k)) := by
  have hL := QUDRFin.legal_F3g P q hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hu L j
  have hs : c.hist.Pairwise (fun β β' => β.k ≤ β'.k) := by
    rw [hcd.1]
    exact QULt.restrict_sorted hA _
  have hV := PX.SJ.withRq_valid (F3g Crec P q).bp ((F3g Crec P q).P γ)
    (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 hL.valid
  have hpg := (QULh.minv_start hL (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
    (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
    ((F3g Crec P q).plus L)).pendGF
  exact rIso_run (par := (T3g Crec P q).fp) rfl hs hV hpg k

end F3g

end QFT2sZForm
