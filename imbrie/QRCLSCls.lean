import imbrie.QRCLS
import imbrie.I1OpRun
import imbrie.QPRLT2
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QPT2Code

/-! # QRCLSCls · the actual run's witness sites at a class clock

Item 3 of `QRCL_workorder.md` (`ClsStrip` / `QRD3B.ClsStripG`). Log: `QR_CL_log.md`, section "Strip".

The births of a class history `c.hist` (`LocData`: `c.hist = locHist …`, a restriction of the actual run's
history) are births of the actual run, which is a row witness (`QPD4.rowWit_canon`). So the G5 guard identity of
the actual run (`GF.guard_of_admC`) puts its assigned bookings and its stored cells meeting `B_τ` inside `clip S_τ`
(`QRCLS.wSites_sub_tS_of_mem`). Nothing here reads the class state.

* `witSites`: the actual run's witness sites at class clock `k` for the birth `B`;
* `cls_mem_hR`: a class birth is a birth of the actual run.

The class cell cover leaf `ClsCellCoverG` and its consumers `clsStripG_of_cellCover`, `clsStrip_of_cellCover` were
removed as unused (now in the attic). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRCLS

open ImbrieModel PX I1OpRun QPRun QPT1Def QPT2Cat QPT2Code QPRLT2

/-- The actual run's witness sites (`QRCLS.wSites`) at class clock `k` for the birth `B`. -/
abbrev witSites (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j k : ℕ) (B : PP.Iv) : Finset (Fin L) :=
  wSites (FC.wPassC T.fp (WT F T.fp γ ω) (runT F T.fp γ L ω (SB.mask (F.n γ) ω) (QPD4.hR F γ ω L j) k))
    (runT F T.fp γ L ω (SB.mask (F.n γ) ω) (QPD4.hR F γ ω L j) k).F B

/-- A class birth is a birth of the actual run (the class history is a restriction of it). -/
theorem cls_mem_hR {F : RuleFam} {γ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : LocData F γ L ω j e c) {k : ℕ} {q : PP.Iv × PP.Iv × PP.Iv} (hq : q ∈ birthsAt c.hist k) :
    q ∈ birthsAt (QPD4.hR F γ ω L j) k := by
  obtain ⟨β, hβ, hk, rfl⟩ := I1TAdm.mem_birthsAt.1 hq
  rw [hc.1] at hβ
  unfold locHist PX.FH.Hist.restrict at hβ
  exact I1TAdm.mem_birthsAt.2 ⟨β, (List.mem_filter.1 hβ).1, hk, rfl⟩

end QRCLS
