import imbrie.QPD3Res
import imbrie.QPS6eLgRRun
import imbrie.QPS6eIvT2
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.I1RLDefs
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPRLT2
import imbrie.QXFinal3

/-! # QPD3Ros · the roster transfer to the FILTERED class run, and `hcl` reduced to `opIn` (roadmap D3)

Log: `QP_D3_log.md`. Ladder step 1.

A skeleton zero-filter only replaces pending operators by `0`, so the filtered class run `R2F` and the
unfiltered one have the same register (`QPS6eIv.runF_F`) and, before and after every pass, rosters related by
a renaming (`QPS6eRun.sameRoster_runF`, `QULt.sameRoster2`, both against the formal run). Every clause of
`QPS6eLgR.ClockLocNDS` except `opIn` reads only register and roster data, so it passes from the unfiltered
class run (`QPD3Res`) to the filtered one:

* `PCohR`, `pcoh_iff`, **`pcoh_rIso`** (`PCoh` through a renaming: the dependent pair `part`/`isPart` is a
  field pair of the roster, and `reindex` keeps both literally), `pendFin_of_pendGF`;
* `eY_runF`, `eP_runF` (the renamings filtered ↔ unfiltered, before and after the pass);
* **`clockLocNDS_res`**: `ClockLocNDS` of the filtered run along a restriction of an admissible history at any
  sample, mask and skeleton zero-filter, at every clock, from `OpInS` (the clause `opIn`, verbatim) ALONE;
* `clockLocNDS_res_id`: the identity filter (route C's `frun`);
* **`clockLocNDS_R2F`**: at `F3`, every capped shell, every class with the actual local data. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QPD3

open ImbrieModel PX PX.PW PX.RS PX.FH I1OpStep I1OpRun I1WRun PX.FC I1RLDefs
open QPRun QPT2Cat QPT2Cover QPT2Code QPRLT2 QXFinal3

variable {L : ℕ}

/-! ## 1. Roster-level clauses -/

/-- `PCoh` read off a roster. -/
def PCohR (R : I1ZDefs.Roster L) (F : PP.Reg) : Prop :=
  (∀ c, R.isPart c = true → ∃ d ∈ F.cells, R.part.cell c = clip L d) ∧
    ∀ c, R.isPart c = false → ∃ i, R.part.cell c = {i} ∧ ∀ d ∈ F.cells, i ∉ clip L d

theorem pcoh_iff (Y : GState L) (F : PP.Reg) : PCoh Y.st F ↔ PCohR (I1ZDefs.rosterView Y) F :=
  ⟨fun h => ⟨h.stored, h.free⟩, fun h => ⟨h.1, h.2⟩⟩

/-- **`PCoh` is carried by a renaming of rosters.** -/
theorem pcoh_rIso {Y Y' : GState L} (e : I1QRel.RIso Y Y') {F : PP.Reg} (h : PCoh Y.st F) : PCoh Y'.st F := by
  rw [pcoh_iff] at h ⊢
  rw [← e.view]
  exact h

/-- `pendFin` from per-grade finiteness. -/
theorem pendFin_of_pendGF {P : Params} {Z : GState L} (hGF : I1QPass.PendGF Z.st) (C : PP.Iv) :
    {q | AsgPend P Z C q ∧ (Z.st.pend.entry q).op ≠ 0}.Finite := by
  have hfin : {q | (Z.st.pend.entry q).grade < P.b Z.st.k}.Finite := by
    have e1 : {q | (Z.st.pend.entry q).grade < P.b Z.st.k} =
        ⋃ p ∈ Finset.range (P.b Z.st.k), {q | (Z.st.pend.entry q).grade = p} := by
      ext q
      simp
    rw [e1]
    exact Set.Finite.biUnion (Finset.finite_toSet _) fun p _ => hGF p
  exact hfin.subset fun q hq => hq.1.1

/-- **The clause `opIn` of `ClockLocNDS` at a state** (verbatim): every bare or positive atom of the state after
the pass assigned to a birth acts inside the clip of the birth's declared guard. -/
def OpInS (par : I1FRun.Params) (W : WPar) (x : WSt L) (bs : List (PP.Iv × PP.Iv × PP.Iv)) : Prop :=
  ∀ (τ : TIx L bs) (i : (wPassC par W x).st.aIdx), AsgAtom (wPassC par W x) (tB τ) i →
    ¬ ((wPassC par W x).st.atom i).IsTable →
    MFI.SupportedOn (clip L (I1VCompose.tS τ)) ((wPassC par W x).st.atom i).op

/-! ## 2. Along the filtered class run -/

section Run
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}
variable (T F γ) (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (Q : PP.Iv)

/-- The renaming of rosters, filtered class run → unfiltered class run, before the pass. -/
theorem eY_runF (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) {fl : ℕ → GState L → GState L}
    (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ) :
    I1QRel.SameRoster (QPS6eIv.R2F T F γ L ω' μ' (FH.Hist.restrict Q H) fl k).Y
      (RC T F γ L ω' μ' (FH.Hist.restrict Q H) k).Y := by
  obtain ⟨e1⟩ := (QPS6eRun.sameRoster_runF (par := T.fp) (W := wpar T F γ ω') (D := F.D L) (ω := ω') (o := 0)
    (Y0 := FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) (F0 := I1Geom.reg0)
    (H := FH.Hist.restrict Q H) hfl rfl (QULt.restrict_sorted hA Q)
    (PX.SJ.withRq_valid F.bp (F.P γ) ω' 0 hL.valid) (QULh.minv_start hL ω' μ' ω' 0 (F.plus L)).pendGF k).1
  obtain ⟨e2⟩ := (QULt.sameRoster2 (T := T) hL hA Q (L := L) ω' μ' k).1
  exact ⟨e1.trans e2.symm⟩

/-- The renaming of rosters, filtered class run → unfiltered class run, after the pass. -/
theorem eP_runF (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) {fl : ℕ → GState L → GState L}
    (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ) :
    I1QRel.SameRoster (FC.wPassC T.fp (wpar T F γ ω') (QPS6eIv.R2F T F γ L ω' μ' (FH.Hist.restrict Q H) fl k))
      (PC T F γ L ω' μ' (FH.Hist.restrict Q H) k) := by
  obtain ⟨e1⟩ := (QPS6eRun.sameRoster_runF (par := T.fp) (W := wpar T F γ ω') (D := F.D L) (ω := ω') (o := 0)
    (Y0 := FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) (F0 := I1Geom.reg0)
    (H := FH.Hist.restrict Q H) hfl rfl (QULt.restrict_sorted hA Q)
    (PX.SJ.withRq_valid F.bp (F.P γ) ω' 0 hL.valid) (QULh.minv_start hL ω' μ' ω' 0 (F.plus L)).pendGF k).2
  obtain ⟨e2⟩ := (QULt.sameRoster2 (T := T) hL hA Q (L := L) ω' μ' k).2
  exact ⟨e1.trans e2.symm⟩

theorem F_runF {fl : ℕ → GState L → GState L} (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ) :
    (QPS6eIv.R2F T F γ L ω' μ' (FH.Hist.restrict Q H) fl k).F = (RC T F γ L ω' μ' (FH.Hist.restrict Q H) k).F :=
  QPS6eIv.runF_F _ _ _ _ _ _ _ _ hfl.clock k

/-- **`ClockLocNDS` of the filtered class run from `opIn` alone** (any skeleton zero-filter, sample, mask,
every clock): the register clauses from `QPD3Res` through the common register, `pcoh` through the roster
renaming before the pass, `orig`, `one`, `G4`, `pendFin` through the renaming after the pass. -/
theorem clockLocNDS_res (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hCA : (F.P γ).Cph * F.par.qp + 2 * F.par.G ≤ F.par.A)
    (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) {fl : ℕ → GState L → GState L}
    (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ)
    (hop : OpInS T.fp (wpar T F γ ω') (QPS6eIv.R2F T F γ L ω' μ' (FH.Hist.restrict Q H) fl k)
      (birthsAt (FH.Hist.restrict Q H) k)) :
    QPS6eLgR.ClockLocNDS T.fp (wpar T F γ ω') (QPS6eIv.R2F T F γ L ω' μ' (FH.Hist.restrict Q H) fl k)
      (birthsAt (FH.Hist.restrict Q H) k) := by
  obtain ⟨eY⟩ := eY_runF T F γ L ω' μ' Q hL hA hfl k
  obtain ⟨eU⟩ := eP_runF T F γ L ω' μ' Q hL hA hfl k
  have hF := F_runF T F γ L ω' μ' Q (H := H) hfl k
  have hk : (QPS6eIv.R2F T F γ L ω' μ' (FH.Hist.restrict Q H) fl k).Y.st.k =
      (RC T F γ L ω' μ' (FH.Hist.restrict Q H) k).Y.st.k := (I1QRel.RIso.k_eq eY).symm
  refine ⟨?_, ?_, ?_, ?_, cb_res hA Q k, ?_, hop, ?_, ?_, ?_⟩
  · rw [hF]
    exact reg_res T F γ L ω' μ' Q hA k
  · rw [hF, hk]
    exact cellsC_res T F γ L ω' μ' Q hA k
  · rw [hF]
    exact pcoh_rIso eY.symm (pcoh_res T F γ L ω' μ' Q hA k)
  · exact QPS6eLgR.gcell_runF hfl rfl (QULt.restrict_sorted hA Q) (PX.SJ.withRq_valid F.bp (F.P γ) ω' 0 hL.valid)
      (QULh.minv_start hL ω' μ' ω' 0 (F.plus L)).pendGF k (gcell_res T F γ L ω' μ' Q hA k)
  · intro q
    have h := orig_res T F γ L ω' μ' Q hL hA k (eU.ep q)
    rw [rOri eU q] at h
    exact h
  · intro τ τ' i ha ha' hnt
    exact one_res T F γ L ω' μ' Q hL hCA hA k τ τ' (eU.ea i) ((QULe.asgAtom_rIso eU _ i).2 ha)
      ((QULe.asgAtom_rIso eU _ i).2 ha') (fun ht => hnt ((QULe.isTable_rIso eU i).1 ht))
  · intro τ q hq
    have h := g4_res T F γ L ω' μ' Q hL hA k τ (eU.ep q) ((QULe.asgPend_rIso eU rfl _ q).2 hq)
    rw [(rPendBook eU q).2] at h
    exact h
  · intro τ
    exact pendFin_of_pendGF (QULe.pendGF_of_rIso eU (pendGF_res T F γ L ω' μ' Q hL hA k)) _

/-- **The identity filter** (route C's unfiltered class run `frun = wRunC`): QULp's `ClockLocND` from `opIn`
alone. -/
theorem clockLocNDS_res_id (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hCA : (F.P γ).Cph * F.par.qp + 2 * F.par.G ≤ F.par.A)
    (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (k : ℕ)
    (hop : OpInS T.fp (wpar T F γ ω') (RC T F γ L ω' μ' (FH.Hist.restrict Q H) k)
      (birthsAt (FH.Hist.restrict Q H) k)) :
    QPS6eLgR.ClockLocNDS T.fp (wpar T F γ ω') (RC T F γ L ω' μ' (FH.Hist.restrict Q H) k)
      (birthsAt (FH.Hist.restrict Q H) k) := by
  have e := QPS6eLgR.runF_id_eq (par := T.fp) (W := wpar T F γ ω') (D := F.D L) (ω := ω') (o := 0)
    (Y0 := FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) (F0 := I1Geom.reg0)
    (H := FH.Hist.restrict Q H) k
  rw [show RC T F γ L ω' μ' (FH.Hist.restrict Q H) k =
    QPS6eIv.R2F T F γ L ω' μ' (FH.Hist.restrict Q H) (fun _ => id) k from e.symm] at hop ⊢
  exact clockLocNDS_res T F γ L ω' μ' Q hL hCA hA QPS6eRun.zeroFilter_id k hop

end Run

/-! ## 3. At `F3`, the class -/

section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- **`ClockLocNDS` of the filtered class run at `F3` from `opIn` alone**: every capped shell, every class with
the actual local data, every skeleton zero-filter (in particular `flC`), every clock. -/
theorem clockLocNDS_R2F (hγ : (F3 P q).InRange γ) {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx}
    (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) {fl : ℕ → GState L → GState L}
    (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ)
    (hop : OpInS (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist fl k) (birthsAt c.hist k)) :
    QPS6eLgR.ClockLocNDS (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist fl k) (birthsAt c.hist k) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3 P q) γ ω L j i))
      (FC.rHY (F3 P q).bp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) ω 0 ((F3 P q).plus L)
        ((F3 P q).D L) j) := hc.1
  rw [he] at hop ⊢
  exact clockLocNDS_res (T3 P q) (F3 P q) γ L _ _ _ hL (QUSur.hCA_F3 P q γ) hA hfl k hop

end F3

end QPD3

/-! ## Generic siblings at F3g Crec -/

open scoped Classical
namespace QPD3
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open ImbrieModel PX PX.PW PX.RS PX.FH I1OpStep I1OpRun I1WRun PX.FC I1RLDefs
open QPRun QPT2Cat QPT2Cover QPT2Code QPRLT2 QXFinal3
variable {L : ℕ}
section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ}
/-- Generic sibling at `F3g Crec` of `clockLocNDS_R2F`. -/
theorem clockLocNDS_R2Fg (hγ : (F3g Crec P q).InRange γ) {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) {fl : ℕ → GState L → GState L}
    (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ)
    (hop : OpInS (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist fl k) (birthsAt c.hist k)) :
    QPS6eLgR.ClockLocNDS (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist fl k) (birthsAt c.hist k) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i))
      (FC.rHY (F3g Crec P q).bp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) ω 0 ((F3g Crec P q).plus L)
        ((F3g Crec P q).D L) j) := hc.1
  rw [he] at hop ⊢
  exact clockLocNDS_res (T3g Crec P q) (F3g Crec P q) γ L _ _ _ hL (QUSur.hCA_F3g P q γ) hA hfl k hop

end F3

end QPD3

