import imbrie.QPD3bAsm
import imbrie.QUZkOp
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPRLT2
import imbrie.QXFinal3
import imbrie.I1JPass
import imbrie.QULtIv
import imbrie.QULtBox

/-! # QRD3Gen · D3 at `F3`: the class instance of the zone theorem, and exactly where it stops

Log `imbrie/QR_D3_log.md`.

* `opInS_of_zone`, `opInZ_of_zone'`: `QPD3.OpInS` / `QPD3.OpInZ` at a class state from `ZInv V`, `GuardSepZ V`
  and "every guard of the clock clips into `V`" (`QUZi.opInZ_of_zone`, restated at the class shapes);
* `opInZ_of_zone_collar`: the same with the guards that do NOT clip into `V` split off: the clause is then
  asked only at those births (the COLLAR births);
* geometry of the class guards (step 3): `clip_sub_Km_of_box` (a class birth whose box lies in `Qu e` has its
  guard in `KmT2 k`, `QUFinP.hSm_B`), `not_clip_sub_of_miss` (a birth whose box misses `Kg` does not clip into
  `Km`), `collar_of_miss_cls` (at `F3`/`gdB`, a birth of clock `k' < k` whose box leaves `Qu e` is such a birth);
* named residuals `ClsZone` (ZInv and GuardSepZ on the two class states) and `ClsCollar` (the clause at the
  collar births, both states) and **`clsStepF_F3`**: `ClsStepF` at `F3` from them. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QRD3

open MBL ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1OpStep I1OpRun I1WRun PX.FC
open QPRun QPT2Cat QPT2Cover QPRLT2 QXFinal3
open I1JPass PX.LR
open QULt (Z2 KmT2)

variable {L : ℕ}

/-! ## 1. The generic zone instance at the class shapes -/

section Gen
variable {P : Params} {Z : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)} {V : Finset (Fin L)}

/-- **`OpInZ` at a class state when every guard clips into the zone** (`QUZi.opInZ_of_zone`). -/
theorem opInZ_of_zone' (hz : QUSv.ZInv V Z.st) (gs : QUSv.GuardSepZ P Z bs V)
    (hS : ∀ τ : TIx L bs, clip L (I1VCompose.tS τ) ⊆ V) : QPD3.OpInZ Z bs :=
  QUZi.opInZ_of_zone hz gs hS

/-- **`OpInZ` from the zone bundle plus the clause at the collar births** (the births whose guard does not
clip into `V`). -/
theorem opInZ_of_zone_collar (hz : QUSv.ZInv V Z.st) (gs : QUSv.GuardSepZ P Z bs V)
    (hcol : ∀ τ : TIx L bs, ¬ clip L (I1VCompose.tS τ) ⊆ V → ∀ i : Z.st.aIdx, AsgAtom Z (tB τ) i →
      ¬ (Z.st.atom i).IsTable → MFI.SupportedOn (clip L (I1VCompose.tS τ)) (Z.st.atom i).op) :
    QPD3.OpInZ Z bs := by
  intro τ i hi hnt
  by_cases hS : clip L (I1VCompose.tS τ) ⊆ V
  · exact QUZi.opIn_zone_in hz gs τ hS i hi
  · exact hcol τ hS i hi hnt

/-- **`OpInS` from the zone bundle of the completed pass state plus the clause at the collar births.** -/
theorem opInS_of_zone_collar {par : I1FRun.Params} {W : WPar} {x : WSt L}
    (hz : QUSv.ZInv V (wPassC par W x).st) (gs : QUSv.GuardSepZ W.P (wPassC par W x) bs V)
    (hcol : ∀ τ : TIx L bs, ¬ clip L (I1VCompose.tS τ) ⊆ V → ∀ i : (wPassC par W x).st.aIdx,
      AsgAtom (wPassC par W x) (tB τ) i → ¬ ((wPassC par W x).st.atom i).IsTable →
      MFI.SupportedOn (clip L (I1VCompose.tS τ)) ((wPassC par W x).st.atom i).op) :
    QPD3.OpInS par W x bs :=
  opInZ_of_zone_collar hz gs hcol

end Gen

/-! ## 2. Geometry of the class guards -/

section Geo
variable (P : DisorderLaw) (q : Par)

/-- **A class birth whose box lies in `Qu e` has its guard in `KmT2 k`** (`QUFinP.hSm_B`: generic in the
sample). -/
theorem clip_sub_Km_of_box {γ : ℝ} {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) (L : ℕ) (e : CD.Key)
    (j : ℕ) (ω' : Disorder) (c : T2Class) (k : ℕ) (S : PP.Iv)
    (hbox : (boxS (F3 P q).bp ((F3 P q).Pr γ ω') 0 L (k + 1) S).sites ⊆ Qu e) :
    clip L S ⊆ KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω' j e c k :=
  QUFinP.hSm_B P q γ hcp' hr0 L e j ω' k S hbox

end Geo

/-- **A birth whose box misses `Kg` does not clip into `Km`**: if `∅ ≠ clip B`, `clip B ∩ Kg = ∅`,
`B ⊆ S` and `Km ⊆ Kg`, then `clip S ⊄ Km`. These are the births at which the zone bundle gives only
`opIn_zone_out` (the support in `clip S ∪ Vᶜ`). -/
theorem not_clip_sub_of_miss {B S : PP.Iv} {Km Kg : Finset (Fin L)} (hBS : B.Sub S)
    (hne : (RS.clip L B).Nonempty) (hmiss : Disjoint (RS.clip L B) Kg) (hm : Km ⊆ Kg) :
    ¬ RS.clip L S ⊆ Km := by
  intro h
  obtain ⟨x, hx⟩ := hne
  have h1 : x ∈ Km := h (RS.clip_mono hBS hx)
  exact Finset.disjoint_left.1 hmiss hx (hm h1)

/-! ## 3. The named residuals and the assembly -/

/-- **`ClsZone`: the zone bundle on the two class states** (steps 1 and 2 of the roadmap), at the zone
`KmT2 k`: `ZInv` and `GuardSepZ` of the filtered completed pass state and of the class formal pass state,
every capped shell, every class with the actual local data, every clock `k ≤ j`. NOT proved here. -/
def ClsZone (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1,
      (QUSv.ZInv (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)
          (wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
            (QPS6eIv.R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
              (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c) k)).st ∧
        QUSv.GuardSepZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
          (wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
            (QPS6eIv.R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
              (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c) k)) (birthsAt c.hist k)
          (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)) ∧
      (QUSv.ZInv (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)
          (gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
            (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k)).st ∧
        QUSv.GuardSepZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
          (gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
            (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k))
          (birthsAt c.hist k)
          (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k))

/-- **`ClsCollar`: the plain `opIn` clause at the collar births of the class runs** (births of `c.hist` whose
guard does not clip into `KmT2 k`), completed filtered state and formal state. This is exactly the part of
`OpInCls`/`OpInFCls` that the zone bundle cannot give (`QUZi.opIn_zone_out` is the sharp form there). -/
def ClsCollar (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1,
      (∀ τ : TIx L (birthsAt c.hist k),
        ¬ clip L (I1VCompose.tS τ) ⊆
          KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k →
        ∀ a : (wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
            (QPS6eIv.R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
              (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c) k)).st.aIdx,
        AsgAtom (wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
            (QPS6eIv.R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
              (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c) k)) (tB τ) a →
        ¬ ((wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
            (QPS6eIv.R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
              (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c) k)).st.atom a).IsTable →
        MFI.SupportedOn (clip L (I1VCompose.tS τ))
          ((wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
            (QPS6eIv.R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
              (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c) k)).st.atom a).op) ∧
      (∀ τ : TIx L (birthsAt c.hist k),
        ¬ clip L (I1VCompose.tS τ) ⊆
          KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k →
        ∀ a : (gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
            (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k)).st.aIdx,
        AsgAtom (gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
            (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k))
          (tB τ) a →
        ¬ ((gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
            (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k)).st.atom
            a).IsTable →
        MFI.SupportedOn (clip L (I1VCompose.tS τ))
          ((gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
            (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k)).st.atom
            a).op)

/-- `OpInCls` from the zone bundle and the collar clause. -/
theorem opInCls_of_zone {T : T2Par} {F : RuleFam} {γ : ℝ} {r0 cp : ℕ} (hz : ClsZone T F γ r0 cp)
    (hc : ClsCollar T F γ r0 cp) : QPD3.OpInCls T F γ := by
  intro L ω j i t hj hf c hcd k hk
  exact opInS_of_zone_collar (hz L ω j i t hj hf c hcd k hk).1.1 (hz L ω j i t hj hf c hcd k hk).1.2
    (hc L ω j i t hj hf c hcd k hk).1

/-- `OpInFCls` from the zone bundle and the collar clause. -/
theorem opInFCls_of_zone {T : T2Par} {F : RuleFam} {γ : ℝ} {r0 cp : ℕ} (hz : ClsZone T F γ r0 cp)
    (hc : ClsCollar T F γ r0 cp) : QPD3.OpInFCls T F γ := by
  intro L ω j i t hj hf c hcd k hk
  exact opInZ_of_zone_collar (hz L ω j i t hj hf c hcd k hk).2.1 (hz L ω j i t hj hf c hcd k hk).2.2
    (hc L ω j i t hj hf c hcd k hk).2

variable (P : DisorderLaw) (q : Par)

/-- **`ClsStepF` at `F3` from the class zone bundle and the collar clause** (`762 ≤ c_p ≤ 4000`,
`r0 ≤ 481`). Everything else (`hb'`, `ClsInAF`, the pass) is `QPD3.clsStepF_of_opIn`. -/
theorem clsStepF_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 762 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (hz : ClsZone (T3 P q) (F3 P q) γ r0 cp) (hc : ClsCollar (T3 P q) (F3 P q) γ r0 cp) :
    QPS6eIv.ClsStepF (T3 P q) (F3 P q) γ r0 cp :=
  QPD3.clsStepF_of_opIn P q hγ hcp hcp' hr0 (opInCls_of_zone hz hc) (opInFCls_of_zone hz hc)

end QRD3

/-! ## Generic siblings at F3g Crec -/

namespace QRD3

open MBL ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1OpStep I1OpRun I1WRun PX.FC
open QPRun QPT2Cat QPT2Cover QPRLT2 QXFinal3
open I1JPass PX.LR
open QULt (Z2 KmT2)

section QRD3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : Par)

/-- **A class birth whose box lies in `Qu e` has its guard in `KmT2 k`, at `F3g Crec`.** -/
theorem clip_sub_Km_of_boxg {γ : ℝ} {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) (L : ℕ) (e : CD.Key)
    (j : ℕ) (ω' : Disorder) (c : T2Class) (k : ℕ) (S : PP.Iv)
    (hbox : (boxS (F3g Crec P q).bp ((F3g Crec P q).Pr γ ω') 0 L (k + 1) S).sites ⊆ Qu e) :
    clip L S ⊆ KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω' j e c k :=
  QUFinP.hSm_Bg (Crec := Crec) P q γ hcp' hr0 L e j ω' k S hbox

/-- **`ClsStepF` at `F3g Crec` from the class zone bundle and the collar clause** (`762 ≤ c_p ≤ 4000`,
`r0 ≤ 481`). -/
theorem clsStepF_F3g {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 762 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (hz : ClsZone (T3g Crec P q) (F3g Crec P q) γ r0 cp)
    (hc : ClsCollar (T3g Crec P q) (F3g Crec P q) γ r0 cp) :
    QPS6eIv.ClsStepF (T3g Crec P q) (F3g Crec P q) γ r0 cp :=
  QPD3.clsStepF_of_opIng P q hγ hcp hcp' hr0 (opInCls_of_zone hz hc) (opInFCls_of_zone hz hc)

end QRD3g

end QRD3
