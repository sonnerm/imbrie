import imbrie.I1OpRun
import imbrie.QFT2sR3Frz
import imbrie.QPRLT1
import imbrie.QPRLT2
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover
import imbrie.QRCSDStmt
import imbrie.QRD3B
import imbrie.QXFinal3

/-! # QFT2sZId · Part A: the completed class state is the local pass state at the class point

Log: `QF_T2S_ZID_log.md`. Worker `t2s-r3-zid` (QA workflow round 3). New file; nothing existing is edited.

`QFT2sR3Frz.ClsStateIdStmt` with one added premise `AJGood.UnitBox ω` (`ClsStateIdStmtU`): the order of the rule's
history (`decH_of_rowWit`, hence `QPD4.rowWit_canon`) needs it; at the consumer it is `CapFail.1`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QFT2sZId

open ImbrieModel I1OpRun QPRun QPRLT1 QXFinal3 QPT2Cat QPT2Cover QPT2Code QPRLT2
open QRD3B (ZCg flId)

/-- The local run at the identity filter reads its history only through the births of the clocks `< k`. -/
theorem lrun_id_congr (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool)
    {H H' : I1Hist.Hist} {k : ℕ} (h : ∀ m < k, birthsAt H m = birthsAt H' m) :
    QRCSD.LRun F par' γ L ω' μ' H (fun _ => id) k = QRCSD.LRun F par' γ L ω' μ' H' (fun _ => id) k := by
  simp only [QRCSD.LRun, QPS6eLgR.runF_id_eq]
  rw [QRM12ZL.wRunC_births h]

/-- **The statement `QFT2sR3Frz.ClsStateIdStmt` with the premise `AJGood.UnitBox ω` added** (the only change). -/
def ClsStateIdStmtU (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) (q : Par) (γ : ℝ) : Prop :=
  (F3g Crec P q).InRange γ →
  ∀ (L : ℕ) (ω : Disorder), AJGood.UnitBox ω → ∀ (j : ℕ) (i : (St (F3g Crec P q) γ ω L j).ord.idx) (c : T2Class),
    LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c → ∀ k ≤ j,
      ZCg (T3g Crec P q) (F3g Crec P q) γ flId L ω j i c k =
        QUGCdStmt.passD (F3g Crec P q) (T3g Crec P q).fp γ L (key (F3g Crec P q) γ ω L j i)
          (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) ((F3g Crec P q).D L)
          (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω) k

/-- **Part A.** The completed class state at the filter `flId` is the local pass state of the canonical row key
at the class point, for every clock `k ≤ j`. -/
theorem clsStateId {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : Par) (γ : ℝ) :
    ClsStateIdStmtU Crec P q γ := by
  intro hγ L ω hu j i c hcd k hk
  have hleg := QUDRFin.legal_F3g P q hγ
  have hτ : 0 < (F3g Crec P q).bp.τ0 := QPConstEx.τT_pos P.densityBound
  have hQ := QRCC0.key_lo_le (F := F3g Crec P q) (γ := γ) (ω := ω) (L := L) (j := j) i
  have hW := QPD4.rowWit_canon (par' := (T3g Crec P q).fp) hleg hτ (T3g Crec P q).fp.ϑ_one (L := L) hu j
    (e := key (F3g Crec P q) γ ω L j i) (j := j) rfl ∅ ∅
  have hm := QRCC0.maskFn_eq_maskL hcd (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) rfl
  have hx := QRCC0.ofBox_sample_ext (key (F3g Crec P q) γ ω L j i) ω
  have h1 := QRCSD.zCg_eq_LRun (T := T3g Crec P q) (F := F3g Crec P q) (γ := γ) rfl flId L ω j i c k
  have h2 := QRCSD.passD_eq_LRun (F3g Crec P q) (T3g Crec P q).fp γ L (key (F3g Crec P q) γ ω L j i)
    (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i))
    (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω) k
  rw [h1, h2]
  have hb : ∀ m < k, birthsAt c.hist m =
      birthsAt (decH (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)).1) m := by
    intro m hmk
    have h3 := decH_of_rowWit hW
    rw [hcd.1, h3]
    unfold locHist
    exact QRM12ZL.birthsAt_restrict_le hQ _ (by omega)
  have hx' : ofBox (key (F3g Crec P q) γ ω L j i) (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω) =
      ext (QuC (key (F3g Crec P q) γ ω L j i)) ω := hx
  rw [hx', ← hm]
  exact lrun_id_congr _ _ _ _ _ _ hb

end QFT2sZId
