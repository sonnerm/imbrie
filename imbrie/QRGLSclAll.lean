import imbrie.QRGLSclStart
import imbrie.QRGLSclPrim
import imbrie.QRGLSclPass
import imbrie.QRGLSclStep
import imbrie.QRGLSclGate
import imbrie.QRGLSclG
import imbrie.QRGLSclOri
import imbrie.QRGLSlice
import imbrie.QPBXTCCertP
import imbrie.QRM12N2

/-! # QRGLSclAll · M11 G1 closed: `RunScl` at every family with a scale-invariant rule, and at `F3g`

Log: `imbrie/QR_GLHS_log.md` §1. New file. The seven per-operation statements of `QRGLScl` are theorems
(`sclStart`, `sclPrim`, `sclPass`, `sclStep`, `sclGate`, `sclGOfRel`, `pendOri`); with `runScl_of_ops`:
* **`sclOps`**: `SclOps T F γ` for every `T F γ`;
* **`runScl`**: `∀ L e c, RunScl T F γ L e c` for every family whose rule is scale invariant;
* **`runScl_F3g'`**: at `T3g`/`F3g` with no hypothesis;
* **`geoOpenRg_F3g_loc`**: the top's `geo` field from `CollarStripPt`, `AllRec BirthLocOwnR`, `RestRec` only
  (`QRGL.geoOpenRg_F3g_run` with `RunScl` discharged).
-/

set_option autoImplicit false

noncomputable section

namespace QRGLScl

theorem sclOps (T : QPT2Cat.T2Par) (F : QPRun.RuleFam) (γ : ℝ) : SclOps T F γ :=
  ⟨sclStart F γ, sclPrim F T.fp γ, sclPass, sclStep, sclGate F T.fp γ, sclGOfRel, pendOri T F γ⟩

/-- **G1 (`RunScl`) at every family with a scale-invariant rule.** -/
theorem runScl (T : QPT2Cat.T2Par) (F : QPRun.RuleFam) (γ : ℝ) (hD : ∀ L, QRM11L.DScale (F.D L)) :
    ∀ L e c, QRM11L.RunScl T F γ L e c :=
  runScl_of_ops (sclOps T F γ) hD

/-- **G1 at `T3g`/`F3g`**, unconditional. -/
theorem runScl_F3g' {Crec : QRPC.ConstRec} (P : ImbrieModel.DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    ∀ L e c, QRM11L.RunScl (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ L e c :=
  runScl_F3g (sclOps _ _ γ)

end QRGLScl

namespace QRGLScl
open ImbrieModel QPBXTCCertP QRM12N
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **The top's `geo` field** from `CollarStripPt`, `AllRec BirthLocOwnR` and `RestRec` (G1 discharged). -/
theorem geoOpenRg_F3g_loc (P : DisorderLaw) (G : DRGeoP) {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) (Ld : QPGeoFz.Ledg) (sp : ℕ → ℝ)
    (hs : QRM12ZL.CollarStripPt Crec P QUConst.qStar (QXFinal3.T3g Crec P QUConst.qStar).fp γ)
    (hL : AllRec (QXFinal3.F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRM11L.BirthLocOwnR (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ G
        (QUFin.Csg Crec hγ) 2))
    (hR : RestRec P QUConst.qStar γ (QPBXTCLink.cutYO (QXFinal3.F3g Crec P QUConst.qStar) γ (2 / 3)) G
      (QUFin.Csg Crec hγ) 2 Ld sp) :
    QPSpine.GeoOpenRg Crec P G hγ Ld :=
  QRGL.geoOpenRg_F3g_run P G hγ Ld sp hs hL (runScl_F3g' P QUConst.qStar γ) hR

end QRGLScl
