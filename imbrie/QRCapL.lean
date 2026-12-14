import imbrie.QRM12ZZ
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTCCert
import imbrie.QPBXTerms
import imbrie.QXFinal3

/-! # QRCapL · `CapFail F γ L ω j i t → 0 < L`, and `hL0`-free versions of the M12 field theorems

`CapFail` contains `F.HardIn L ω = ∃ x < L, …`, so `L > 0`; it also contains `UnitBox ω`. Hence
`QRM12ZZ.zoneCtxGOn_recC_F3g` can take a `CapFail` hypothesis instead of `hL0` and `hu`. New file; nothing edited. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRCapL

open ImbrieModel PX QPRun QPT2Cat QPT2Cover QPBXTCCert QPBXT QXFinal3

theorem capFail_pos {F : RuleFam} {γ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t) : 0 < L := by
  obtain ⟨x, hx, -⟩ := hf.2.1
  exact lt_of_le_of_lt (Nat.zero_le _) hx

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- `QRM12ZZ.zoneCtxGOn_recC_F3g` with `CapFail` in place of `0 < L` and `UnitBox`. -/
theorem zoneCtxGOn_recC_F3g_cf (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    (i : (St (F3g Crec P q) γ ω L j).ord.idx) {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool)
    (τ : QPBXTC.CLEx L) (h : KRow) (ht : h.t ≤ j)
    (hx : ∀ x ∈ QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ),
      QRM12ZL.ClsTestsIn (F3g Crec P q) (T3g Crec P q).fp γ L ω j (key (F3g Crec P q) γ ω L j i) x) :
    QRM12Z.ZoneCtxGOn (QPFRow.rowII (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ) h)
      (QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ)) :=
  QRM12ZZ.zoneCtxGOn_recC_F3g P q hγ (capFail_pos hf) hf.1 i pv keep τ h ht hx

end QRCapL
