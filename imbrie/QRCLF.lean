import imbrie.I1OpRun
import imbrie.QRColEdge
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QPRLT2
import imbrie.QPRun
import imbrie.QPS6eIv
import imbrie.QPS6eIvF3
import imbrie.QPS6eIvT2
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QRCLEdge
import imbrie.QRCLPClsG
import imbrie.QRCLPCompA
import imbrie.QRCLPCompGd
import imbrie.QRCLStart
import imbrie.QRCLStep
import imbrie.QRCovFar
import imbrie.QRD3B
import imbrie.QULtIv
import imbrie.QXFinal3

/-! # QRCLF · the class flip leaves `ClsFlipZC` (W2) and `ClsFlipZF` (W3), proved

Round of 2026-12-09, items W2/W3 of `QRCLP_workorder.md`. Log: `QR_CLF_log.md`.

Both leaves are run invariants of `QRCL.FlipSt` along a class run, exactly as the local `QRCLP.flipSt_runLD'`,
but CHEAPER: by W1's proofs (`QRCLP.flipInv_gd`, `QRCLPCompA.shellS_flip`) the completed primitives are
flip-invariant from `FlipSt` of the state ALONE (no `SInv`, `HermSt`, `FreeAt`, core condition), and the rule
primitives (`Weak.gd = pinch`, `Weak.A`) likewise. So neither leaf needs `opIn`, `SInv`, diagonality or the
core facts: the only run facts are the register facts `PCoh` (clocks `≤ k`) and `ClockH` (clocks `< k`), which
give "free goes backwards, and a site free after a step is in no birth's `B`, `S`" (the class `FreeBack`).

* §1 algebra: `flipSt_zeroFilter` (FlipSt survives any skeleton zero-filter, in particular `zeroBad`),
  `primFlip_compPrimT`, `primFlip_rulePrim`, `flipSt_wPassC`, `flipSt_gpassF`, `free_gpassF_iff`;
* §2 `freeBack_gen` (generic in the states and registers), `dec_ext_of_freeDec` (the class sample is decoupled
  at every site of `freeDec`, `QRCol.ext_out`);
* §3 the run inductions, generic: **`flipSt_pass_runF`** (filtered completed run; recursion `QPS6eIv.runF_succ`)
  and **`flipSt_pass_fZ`** (formal run; recursion `QULe.fZ_succ_st`);
* §4 class instantiation (any `T F γ` with a `LegalRunHyp`): **`clsFlipZC_of`**, **`clsFlipZF_of`**;
* §5 at `F3g Crec`: **`clsFlipZCg`**, **`clsFlipZFg`**, **`clsEdgeReadsLow_F3g`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical

namespace QRCLF

open ImbrieModel PX PX.PW PX.RS I1OpStep I1OpRun I1WRun PX.FC
open QPRun QPT2Cat QPT2Cover QPRLT2 QXFinal3
open QULt (Z2)
open QPS6eIv (R2F flC)
open QRCov (ZC ZF)
open QRCL (FlipSt FreeAt PrimFlip)

variable {L : ℕ}

/-! ## 1. Algebra -/

/-- **`FlipSt` survives a skeleton zero-filter** (each pending operator is kept or replaced by `0`; `0` is
flip-invariant). In particular it survives `zeroBad`. -/
theorem flipSt_zeroFilter {fl : ℕ → GState L → GState L} (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ)
    {Z : GState L} {z : Fin L} (h : FlipSt z Z.st) : FlipSt z (fl k Z).st := by
  obtain ⟨A, hA, he⟩ := hfl k Z
  rw [he]
  refine ⟨h.atom, h.ord, fun q => ?_, h.gate, h.U⟩
  show QRCS.FlipInv z (A q)
  rcases hA q with h0 | h1
  · rw [h0]; exact QRCS.flipInv_zero z
  · rw [h1]; exact h.pend q

/-- **The completed primitives are flip-invariant from `FlipSt` alone** (W1's two halves). -/
theorem primFlip_compPrimT (par : I1FRun.Params) (P : PX.Params) (Fr : PP.Reg) (gt : PP.Iv → ℝ × ℝ)
    {X : PX.State L} {z : Fin L} (h : FlipSt z X) : PrimFlip z (I1WTRun.compPrimT par P Fr gt X) :=
  ⟨QRCLP.flipInv_gd par P L Fr gt X z h, fun i t => QRCLPCompA.shellS_flip h P (I1WPrim.coreUnits Fr gt) i t⟩

/-- **The rule primitives are flip-invariant** (`gd = pinch`, `A = Weak.A`). -/
theorem primFlip_rulePrim (P : PX.Params) {X : PX.State L} {z : Fin L} (h : FlipSt z X) :
    PrimFlip z (I1WPass.rulePrim P X) :=
  ⟨fun i => QRCS.flipInv_pinch (h.ord i), fun i t => QRCLPCompA.weakA_flip h P i t⟩

/-- The completed pass keeps `FlipSt`. -/
theorem flipSt_wPassC (par : I1FRun.Params) (W : WPar) (x : WSt L) {z : Fin L} (h : FlipSt z x.Y.st) :
    FlipSt z (wPassC par W x).st :=
  QRCL.cpassFlip W.P L x.Y _ _ z h (primFlip_compPrimT par W.P x.F x.gt h)

/-- The formal pass keeps `FlipSt` (`gpassF = cpass = cpassC` at the rule primitives). -/
theorem flipSt_gpassF (P : PX.Params) (Y : GState L) {z : Fin L} (h : FlipSt z Y.st) :
    FlipSt z (I1JPass.gpassF P Y).st := by
  unfold I1JPass.gpassF
  rw [← PX.FC.cpassC_rulePrim]
  exact QRCL.cpassFlip P L Y _ _ z h (primFlip_rulePrim P h)

/-- The formal pass keeps the partition and its flags. -/
theorem free_gpassF_iff (P : PX.Params) (Y : GState L) (z : Fin L) :
    FreeAt z (I1JPass.gpassF P Y).st ↔ FreeAt z Y.st := by
  unfold I1JPass.gpassF
  rw [← PX.FC.cpassC_rulePrim]
  exact Iff.rfl

/-! ## 2. Free goes backwards; decoupling of the class sample -/

/-- **(Class `FreeBack`, generic.)** If `z` is free after a step whose register commits `bs` on `F`, then `z`
was free before and lies in no birth's `B` or `S`. Reads only `PCoh` before and after and `ClockH`. -/
theorem freeBack_gen {X X' : PX.State L} {F F' : PP.Reg} (c : PP.StepCfg)
    {bs : List (PP.Iv × PP.Iv × PP.Iv)} (hP0 : PCoh X F) (hP1 : PCoh X' F')
    (hF : F'.cells = (commitBs c F bs).cells) (hC : I1TStep.ClockH F bs) {z : Fin L} (hz : FreeAt z X') :
    FreeAt z X ∧ ∀ β ∈ bs, z ∉ clip L β.2.1 ∧ z ∉ clip L β.2.2 := by
  obtain ⟨i, hi, hi2⟩ := hP1.free _ hz
  have hzi : z = i := by
    have := X'.part.mem_cellOf z
    rw [hi] at this; simpa using this
  subst hzi
  refine ⟨?_, ?_⟩
  · by_contra hn
    have hn' : X.isPart (X.part.cellOf z) = true := by
      unfold FreeAt at hn; simpa using hn
    obtain ⟨d, hd, hcell⟩ := hP0.stored _ hn'
    have hzc : z ∈ clip L d := hcell ▸ X.part.mem_cellOf z
    obtain ⟨d', hd', hsub⟩ := I1TAdm.commitBs_cells_sub c bs F d hd
    exact hi2 d' (by rw [hF]; exact hd') (clip_mono hsub hzc)
  · intro β hβ
    have hg := I1TAdm.guard_mem_commitBs c bs F (I1TAdm.guards_notSub hC) β hβ
    have hBS := hC.BS β hβ
    have hcl : ∀ d ∈ (commitBs c F bs).cells, z ∉ clip L d := fun d hd => hi2 d (by rw [hF]; exact hd)
    exact ⟨fun h => hcl _ hg (clip_mono hBS h), hcl _ hg⟩

/-- **A site of `freeDec` is decoupled in the class sample** `ext (QuC e) ω` (`QuC e ⊆ [lo e, hi e]`;
`QRCol.ext_out`). -/
theorem dec_ext_of_freeDec {e : CD.Key} {ω : Disorder} {Z : GState L} {z : Fin L}
    (hz : z ∈ QRCov.freeDec Z e) : QUSup.Dec (ext (QuC e) ω) 0 z := by
  have h := (Finset.mem_filter.1 hz).2.1
  have hsub : ∀ x : ℤ, x ∈ QuC e → CD.lo e ≤ x ∧ x ≤ CD.hi e := by
    intro x hx
    unfold QuC at hx
    split_ifs at hx with h1
    · simpa [CD.box] using hx
    · simp only [Qu, Finset.mem_Icc] at hx
      omega
  have n0 : (z.val : ℤ) ∉ QuC e := fun hm => by have := hsub _ hm; omega
  have n1 : (z.val : ℤ) - 1 ∉ QuC e := fun hm => by have := hsub _ hm; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [zero_add]; exact (QRCol.ext_out _ ω n0).1
  · rw [zero_add]; exact (QRCol.ext_out _ ω n1).2.2
  · rw [zero_add]; exact (QRCol.ext_out _ ω n0).2.2

/-! ## 3. The run inductions (generic) -/

section RunF
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist} {fl : ℕ → GState L → GState L}

/-- The register after a clock of the filtered run commits the births on the register before. -/
theorem runF_cells_succ (m : ℕ) :
    (QPS6eIv.runF par W D ω o Y0 F0 H fl (m + 1)).F.cells =
      (commitBs (cfg W.par (QPS6eIv.runF par W D ω o Y0 F0 H fl m).Y.st.k)
        (QPS6eIv.runF par W D ω o Y0 F0 H fl m).F (birthsAt H m)).cells := by
  rw [QPS6eIv.runF_succ]
  rfl

/-- **(W2, generic) Flip invariance along a filtered completed run**, at a site `z` free at clock `k`, from
`FlipSt` of the start, `PCoh` at the clocks `≤ k` and `ClockH` at the clocks `< k`. Start, then per clock:
completed pass (`flipSt_wPassC`), filter (`flipSt_zeroFilter`), births (`QRCL.stepFlip`, recursion
`QPS6eIv.runF_succ`). -/
theorem flipSt_pass_runF (hfl : QPS6eRun.ZeroFilter fl) {z : Fin L} (h0 : FlipSt z Y0.st) (k : ℕ)
    (hP : ∀ m ≤ k, PCoh (QPS6eIv.runF par W D ω o Y0 F0 H fl m).Y.st (QPS6eIv.runF par W D ω o Y0 F0 H fl m).F)
    (hC : ∀ m < k, I1TStep.ClockH (QPS6eIv.runF par W D ω o Y0 F0 H fl m).F (birthsAt H m))
    (hz : FreeAt z (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y.st) :
    FlipSt z (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl k)).st := by
  have hfree : ∀ m ≤ k, FreeAt z (QPS6eIv.runF par W D ω o Y0 F0 H fl m).Y.st := by
    intro m hm
    induction hm using Nat.decreasingInduction with
    | self => exact hz
    | of_succ m hm' ih =>
      exact (freeBack_gen _ (hP m (by omega)) (hP (m + 1) hm') (runF_cells_succ m) (hC m hm') ih).1
  have hbs : ∀ m < k, ∀ β ∈ birthsAt H m, z ∉ clip L β.2.1 ∧ z ∉ clip L β.2.2 := fun m hm =>
    (freeBack_gen _ (hP m (by omega)) (hP (m + 1) hm) (runF_cells_succ m) (hC m hm) (hfree (m + 1) hm)).2
  have hY : ∀ m ≤ k, FlipSt z (QPS6eIv.runF par W D ω o Y0 F0 H fl m).Y.st := by
    intro m
    induction m with
    | zero => intro _; exact h0
    | succ m ih =>
      intro hm
      have hZ : FlipSt z (QPS6eIv.zS par W D ω o Y0 F0 H fl m).st :=
        flipSt_zeroFilter hfl m (flipSt_wPassC par W _ (ih (by omega)))
      have hf := hfree (m + 1) hm
      rw [QPS6eIv.runF_succ] at hf ⊢
      exact QRCL.stepFlip _ _ _ _ _ _ z hZ (hbs m (by omega)) hf
  exact flipSt_wPassC par W _ (hY k le_rfl)

end RunF

section FZ
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- **(W3, generic) Flip invariance along the formal run** `fZ`, at a site `z` free at clock `k`, from `FlipSt`
of the start, `PCoh` of `fZ m` against the completed run's register at the clocks `≤ k`, and `ClockH` at the
clocks `< k`. Per clock: formal pass (`flipSt_gpassF`), births (`QRCL.stepFlip`, recursion `QULe.fZ_succ_st`). -/
theorem flipSt_pass_fZ (hk : Y0.st.k = 1) (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) {z : Fin L}
    (h0 : FlipSt z Y0.st) (k : ℕ)
    (hP : ∀ m ≤ k, PCoh (QPLR.fZ W D Y0 F0 H m).st (wRunC par W D ω o Y0 F0 H m).F)
    (hC : ∀ m < k, I1TStep.ClockH (wRunC par W D ω o Y0 F0 H m).F (birthsAt H m))
    (hz : FreeAt z (QPLR.fZ W D Y0 F0 H k).st) :
    FlipSt z (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H k)).st := by
  have hcells : ∀ m, (wRunC par W D ω o Y0 F0 H (m + 1)).F.cells =
      (commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H m).Y.st.k)
        (wRunC par W D ω o Y0 F0 H m).F (birthsAt H m)).cells := fun m => rfl
  have hfree : ∀ m ≤ k, FreeAt z (QPLR.fZ W D Y0 F0 H m).st := by
    intro m hm
    induction hm using Nat.decreasingInduction with
    | self => exact hz
    | of_succ m hm' ih =>
      exact (freeBack_gen _ (hP m (by omega)) (hP (m + 1) hm') (hcells m) (hC m hm') ih).1
  have hbs : ∀ m < k, ∀ β ∈ birthsAt H m, z ∉ clip L β.2.1 ∧ z ∉ clip L β.2.2 := fun m hm =>
    (freeBack_gen _ (hP m (by omega)) (hP (m + 1) hm) (hcells m) (hC m hm) (hfree (m + 1) hm)).2
  have hY : ∀ m ≤ k, FlipSt z (QPLR.fZ W D Y0 F0 H m).st := by
    intro m
    induction m with
    | zero => intro _; exact h0
    | succ m ih =>
      intro hm
      have hZ := flipSt_gpassF W.P _ (ih (by omega))
      have hf := hfree (m + 1) hm
      rw [QULe.fZ_succ_st (par := par) (ω := ω) (o := o) hk hs m] at hf ⊢
      exact QRCL.stepFlip _ _ _ _ _ _ z hZ (hbs m (by omega)) hf
  exact flipSt_gpassF W.P _ (hY k le_rfl)

end FZ

/-! ## 4. The class runs (any family with a `LegalRunHyp`) -/

section Cls
variable (T : T2Par) (F : RuleFam) (γ : ℝ) {C θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}

/-- **`FlipSt` of the completed filtered class pass state** along a restriction of an admissible history, at a
site decoupled in the sample and free at clock `k`. Any skeleton zero-filter, sample, mask, clock. -/
theorem flipSt_ZC_res (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : FH.Adm (FH.FPar.ofReg F.par) g hard FH.CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    {H' : FH.Hist} (hH' : H' = FH.Hist.restrict Q H) {fl : ℕ → GState L → GState L}
    (hfl : QPS6eRun.ZeroFilter fl) {z : Fin L} (hdec : QUSup.Dec ω' 0 z) (k : ℕ)
    (hz : FreeAt z (R2F T F γ L ω' μ' H' fl k).Y.st) :
    FlipSt z (wPassC T.fp (wpar T F γ ω') (R2F T F γ L ω' μ' H' fl k)).st := by
  subst hH'
  refine flipSt_pass_runF hfl
    (QRCL.startFlip (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L) z hdec) k (fun m _ => ?_) (fun m _ => ?_) hz
  · obtain ⟨eY⟩ := QPD3.eY_runF T F γ L ω' μ' Q hL hA hfl m
    rw [QPD3.F_runF T F γ L ω' μ' Q (H := H) hfl m]
    exact QPD3.pcoh_rIso eY.symm (QPD3.pcoh_res T F γ L ω' μ' Q hA m)
  · rw [QPD3.F_runF T F γ L ω' μ' Q (H := H) hfl m]
    exact QPD3.reg_res T F γ L ω' μ' Q hA m

/-- **`FlipSt` of the formal class pass state** along a restriction of an admissible history, at a site
decoupled in the sample and free at clock `k`. -/
theorem flipSt_ZF_res (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : FH.Adm (FH.FPar.ofReg F.par) g hard FH.CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    {H' : FH.Hist} (hH' : H' = FH.Hist.restrict Q H) {z : Fin L} (hdec : QUSup.Dec ω' 0 z) (k : ℕ)
    (hz : FreeAt z (Z2 T F γ L ω' μ' H' k).st) :
    FlipSt z (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k)).st := by
  subst hH'
  refine flipSt_pass_fZ (par := T.fp) (ω := ω') (o := 0) rfl (QULt.restrict_sorted hA Q)
    (QRCL.startFlip (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L) z hdec) k (fun m _ => ?_)
    (fun m _ => QPD3.reg_res T F γ L ω' μ' Q hA m) hz
  obtain ⟨e2⟩ := (QULt.sameRoster2 (T := T) hL hA Q (L := L) ω' μ' m).1
  exact QPD3.pcoh_rIso e2 (QPD3.pcoh_res T F γ L ω' μ' Q hA m)

/-- **W2 for ANY filter family of skeleton zero-filters** (`QRD3B.ZCg … fl`; in particular the ghost family
`flCf` of `ClsFlipZC` and the identity family `flId` of `ClsStepB`/`t2s`), every clock, no `opIn`. -/
theorem clsFlipZCG_of (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc) {fl : QRD3B.FlFam}
    (hfl : ∀ L ω e c, QPS6eRun.ZeroFilter (fl L ω e c)) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (hf : CapFail F γ L ω j i t) (c : T2Class)
    (hc : LocData F γ L ω j (key F γ ω L j i) c) (k : ℕ) :
    ∀ z ∈ QRCov.freeDec (QRD3B.ZCg T F γ fl L ω j i c k) (key F γ ω L j i),
      FlipSt z (QRD3B.ZCg T F γ fl L ω j i c k).st := by
  intro z hz
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  exact flipSt_ZC_res T F γ hL hA _ _ _ hc.1 (hfl L ω _ c) (dec_ext_of_freeDec hz) k (QRCL.free_of_freeDec hz)

/-- **W3, every clock, no `opIn`** (the formal state does not depend on a filter). -/
theorem clsFlipZFG_of (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (hf : CapFail F γ L ω j i t) (c : T2Class)
    (hc : LocData F γ L ω j (key F γ ω L j i) c) (k : ℕ) :
    ∀ z ∈ QRCov.freeDec (ZF T F γ L ω j i c k) (key F γ ω L j i), FlipSt z (ZF T F γ L ω j i c k).st := by
  intro z hz
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  exact flipSt_ZF_res T F γ hL hA _ _ _ hc.1 (dec_ext_of_freeDec hz) k
    ((free_gpassF_iff _ _ z).1 (QRCL.free_of_freeDec hz))

/-- **W2 for any family with a `LegalRunHyp`.** The hypotheses `1 ≤ j`, `k ≤ j`, `1 ≤ k` and `OpInAt` below `k`
are not used. -/
theorem clsFlipZC_of (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc) : QRCLP.ClsFlipZC T F γ :=
  fun L ω j i t _ hf c hc k _ _ _ => clsFlipZCG_of T F γ hL (fl := QRD3B.flCf T F γ)
    (fun _ _ _ c => QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k)) L ω j i t hf c hc k

/-- **W3 for any family with a `LegalRunHyp`.** Same unused hypotheses. -/
theorem clsFlipZF_of (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc) : QRCLP.ClsFlipZF T F γ :=
  fun L ω j i t _ hf c hc k _ _ _ => clsFlipZFG_of T F γ hL L ω j i t hf c hc k

end Cls

/-! ## 5. At `F3g Crec`: the class flip leaves -/

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- **W2 at `F3g Crec`.** -/
theorem clsFlipZCg (hγ : (F3g Crec P q).InRange γ) : QRCLP.ClsFlipZC (T3g Crec P q) (F3g Crec P q) γ :=
  clsFlipZC_of _ _ _ (QUDRFin.legal_F3g P q hγ)

/-- **W3 at `F3g Crec`.** -/
theorem clsFlipZFg (hγ : (F3g Crec P q).InRange γ) : QRCLP.ClsFlipZF (T3g Crec P q) (F3g Crec P q) γ :=
  clsFlipZF_of _ _ _ (QUDRFin.legal_F3g P q hγ)

/-- **`ClsEdgeReadsLow` at `F3g Crec`**, unconditionally. -/
theorem clsEdgeReadsLow_F3g (hγ : (F3g Crec P q).InRange γ) :
    QRCLP.ClsEdgeReadsLow (T3g Crec P q) (F3g Crec P q) γ :=
  QRCLP.clsEdgeReadsLow_of_flipg P q hγ (clsFlipZCg P q hγ) (clsFlipZFg P q hγ)

end F3g

end QRCLF
