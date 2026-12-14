import imbrie.I1OpRun
import imbrie.QPBXTCCert
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPFRow
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QRM12N
import imbrie.QXFinal3

/-! # QFInrRegDef · the register data of a Type II class run (FROZEN statement)

Inert lead (Opus), round 3. New file; nothing existing is edited. Log: `QF_INR_log_r3.md` §5.
Statements only; work orders `QFInrRegII` (prove `RegRecII` at `F3g`) and `QFInrSpanII` (consume `RowRegII`).

The Type I ring-inertness chain starts from `QRS5P.RowReg` (the register data of the local run of a witnessed row:
`0 < L`, GF's start, `Valid`, (A0), disjoint stored cells, `ClockH`, injective new cells), proved at `F3g` by
`QRS5P.rowReg` from the row witness (`RowWit`). Its consumers are generic in the run data: `QRS5PReg.runMR_of_reg`
(`RunMR` along ANY provider run), `QUGCeRoster.runM_of_reg`, `QUGCeGuard.guard_in_cell`, `QFTyISpanGen`'s
`h2Inv_wRunC`, `QFInrAtSp`'s chain. The Type II port (`QF_INR_port.md` row 19, item 4) needs the same data for the
class history `c.hist` (= `locHist`, the restriction to `QIv e` of the admissible full history `rHY … j`), with no
row witness: here it is stated at a generic `FormalRow` (`RowRegII`) and at every capped shell (`RegRecII`).

* `RowRegII ρ y N`: the fields of `QRS5P.RowReg` for the run copy of the row `ρ` at the input `y`, up to the clock
  `N` (not the row's clock: the register facts of a class do not depend on the row).
* `RegRecII P q γ`: `RowRegII` at the cone-demoted row of every kept-row datum `h`, every spread `sp`, every input
  `y`, every `N ≤ j + 1`, at every record class `recC … pv keep τ` of every capped shell (`CapFail`) at `F3g`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPFRow I1OpRun

namespace QFInrRegDef

/-- **The register data of the run copy of a row up to the clock `N` (FROZEN)**: `QRS5P.RowReg` at a generic
`FormalRow` (start `start ρ y`, parameters `(W ρ y).P`, schedule `ρ.F.par`, history `ρ.hist`). -/
structure RowRegII (ρ : FormalRow) (y : ρ.κ → ℝ) (N : ℕ) : Prop where
  hL : 0 < ρ.L
  start : GF.StartM (W ρ y).P (start ρ y) I1Geom.reg0
  valid : (W ρ y).P.Valid
  hs : ρ.hist.Pairwise (fun β β' => β.k ≤ β'.k)
  hA : ∀ β ∈ ρ.hist, β.C.Sub β.B ∧ β.B.Sub β.S
  hfd : ∀ j ≤ N, (I1Geom.fReg ρ.F.par ρ.hist j).cells.Pairwise (fun c c' => ¬ c.Meets c')
  hck : ∀ j < N, I1TStep.ClockH (I1Geom.fReg ρ.F.par ρ.hist j) (birthsAt ρ.hist j)
  inj : ∀ j < N, Function.Injective
    (PX.FH.oCell (L := ρ.L) (ρ.hist.trips j)
      (FH.fRegFrom (FH.FPar.ofReg ρ.F.par).a (FH.Reg.cc I1Geom.reg0) ρ.hist (j + 1)))

section Rec
open QPT2Cat QPT2Cover QPBXT QPBXTC QPBXTCCert QXFinal3
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **The register data at every record class of every capped shell (FROZEN)**: at `F3g`, for every capped shell
`(L, ω, j, i, t)`, every record class `recC … pv keep τ`, every spread `sp`, kept-row datum `h`, input `y` and
`N ≤ j + 1`, the register data of the cone-demoted row up to `N`. -/
def RegRecII (P : DisorderLaw) (q : Par) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3g Crec P q) γ ω L j).ord.idx)
    (t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx), CapFail (F3g Crec P q) γ L ω j i t →
    ∀ (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool) (τ : CLEx L) (sp : ℕ → ℝ) (h : KRow)
      (y : crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ) (N : ℕ), N ≤ j + 1 →
      RowRegII (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ) h) y N

end Rec

end QFInrRegDef
