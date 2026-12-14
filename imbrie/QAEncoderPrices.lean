import imbrie.QAEncoderRecords
import imbrie.QPBXTCWeightCoreRun

/-! Attach the physical bound to expression values and the tree mass.
Both cut and uncut notes use this same evaluation map. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW QPBXTCWeightCore

namespace QAEncoder.Opaque

variable {L : ℕ}

/-- The full charge of one opaque expression. -/
def hull (e : QPBXTC.CEx L) := QPBXFlow.hullLen (QPBXEncF.ndS (QPBXTC.CEx.ceval e))

structure Prices {Y : GState L} (T : QUBxTree.Trees Y) (e : QPBXTC.CExP Y) : Prop where
  ord : ∀ i, hull (e.ord i) ≤ 219 * (T.ord i).mass
  pend : ∀ a, hull (e.pend a) ≤ 219 * (T.pend a).mass
  atom : ∀ a, hull (e.atom a) ≤ 219 * (T.atom a).mass

structure Extras {Y : GState L} (p : Params) (j : ℕ) (e : QPBXTC.CExP Y) : Prop where
  crowd : ∀ i, Weak.Crowded p Y.st i → hull (e.ord i) ≤ 219 * Weak.reset p Y.st i
  res : ∀ i ∈ Weak.sel p Y.st, hull (QPBXTC.cresEx p j e i) ≤ 219 * (Y.st.ord.entry i).grade

variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {q : QXFinal3.Par}
variable {γ : ℝ} {ω : Disorder}
local notation "F" => QXFinal3.F3g Crec P q
local notation "A" => QPRun.RuleFam.Pr F γ ω

theorem prices (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) (L j : ℕ) :
    Prices (QUBxTree.runTrees F γ ω L j) (QPBXTC.texCAt F γ ω L j) := by
  have h := QXFinal.legal_X P.densityBound hγ
  have ht := QUBxTreeRun.good_runTrees («F» := F) h hω L j
  constructor
  · intro i
    rw [hull, csound_ord, ht.mord]
    exact ordinary hγ hω j i
  · intro a
    rw [hull, csound_pend, ht.mpend]
    exact pending hγ hω j a
  · intro a
    have hd := (QPFacts.run_inv h hω L j).1.wf.j9.diag a
    rw [hull, csound_atom, diagonal hd, QPBXEncFChk.hullLen_empty]
    exact Nat.zero_le _

theorem extras (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) (L j : ℕ) :
    Extras A j (QPBXTC.texCAt F γ ω L j) where
  crowd i hc := by
    rw [hull, csound_ord]
    exact crowded hγ hω j i hc
  res i hi := by
    rw [hull, cres_eval]
    exact residual hγ hω j i hi

theorem prices_pass (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) (L j : ℕ) :
    Prices (QUBxTree.passTrees A (QUBxTree.runTrees F γ ω L j))
      ((QPBXTC.texCAt F γ ω L j).pass A j) := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hp : (A).Valid := SH.withRq_valid (F).bp h.valid
  have ht := QUBxTreeRun.good_pass A (QUBxTree.runTrees F γ ω L j) hp (g := (A).ashell) le_rfl
    (by
      change QUBxTreeRun.Good _ (QPT2Cover.St F γ ω L j).k _
      rw [QPKeys.clock]
      exact QUBxTreeRun.good_runTrees h hω L j)
  have he := (QPBXM.sound_exAt F γ ω L j).pass (P := A)
  have hh : (((QPBXTC.texCAt F γ ω L j).pass A j).toT).forget = (QPBXM.exAt F γ ω L j).pass A := by
    rw [QPBXTC.toT_pass (csound_atom F γ ω L j), QPBXTC.toT_texCAt,
      QPBXT.forget_pass, QPBXT.forget_texAt]
  constructor
  · intro i
    change QPBXFlow.hullLen (QPBXEncF.ndS
      (QPBXM.Ex.eval (((((QPBXTC.texCAt F γ ω L j).pass A j).toT).forget).ord i))) ≤ _
    rw [hh, he.ord, ht.mord]
    exact pass_ordinary hγ hω j i
  · intro a
    change QPBXFlow.hullLen (QPBXEncF.ndS
      (QPBXM.Ex.eval (((((QPBXTC.texCAt F γ ω L j).pass A j).toT).forget).pend a))) ≤ _
    rw [hh, he.pend, ht.mpend]
    exact pass_pending hγ hω j a
  · intro a
    change QPBXFlow.hullLen (QPBXEncF.ndS
      (QPBXM.Ex.eval (((((QPBXTC.texCAt F γ ω L j).pass A j).toT).forget).atom a))) ≤ _
    have hd : ((PX.RP.gpassZ A ((F).runAt γ ω L j).1).st.atom a).op.IsDiag :=
      (QPCI.passZ_interWF h hω L j).j9.diag a
    rw [hh, he.atom, diagonal hd, QPBXEncFChk.hullLen_empty]
    exact Nat.zero_le _

end QAEncoder.Opaque
