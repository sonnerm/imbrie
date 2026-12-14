import imbrie.QPFRow
import imbrie.QUFinPB
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPDRSplit
import imbrie.QPDRARow
import imbrie.QPRLKey
import imbrie.QXFinal3

/-! # QPFRowI · the Type I instance of the generic formal row

Round of 2026-12-08 (log `QP_FROW_log.md`). The Type I row `rowI F par' γ L e n r` of a key `r : RowKey''`
and the route `routeI Rt L e n r` of a `QUO2a.Route`. Dan's statements are the generic ones at every
witnessed later-clock row:

* `gaugeStmt_iff`, `sensStmt_iff`, `endStmt_iff`, `prodStmt_iff`, `frozenFree_iff`: `↔` (all but the gauge are
  `Iff.rfl`; the gauge needs `val = Fe`, `QUO2aRun.FeR_own`);
* `freeClosure_iff`: `↔` with `ClosureG` on all coordinates at rate `2/5`;
* `frozenCore_iff`: `↔` with `FrozenG` at the rate `2 b̃^{τm}` and `ClosureG` at `3 b̃^{τm}` (Dan's core closure
  `Σ_b N_b ≤ b̃^{τm}` is the generic closure at the total rate, by `linarith`).

So Dan's team may prove the generic per-row statements at `rowI` and get his statements by `.mpr`:
`frozenRoute_of_G` builds the field input `QUFinP.FrozenRoute` from them. `lateFreeEx_of_G` re-derives
`QUAudDR.LateFreeExStmt` through the generic assembly `QPFRow.pairLipG_rate` (validation that the generic
algebra is his).

Route B: `routeI_routeB` (`rfl`: Dan's route B is the generic route B at `rowI`); `testGap_rowI`: the tested
births of `rowI` pass the generic gap test at factor `2` (`QUO2a.routeB_gapOK`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def QUO2aRun QUO2a
open QPT1Price QPRLT1 QPDR QPDRA QPRLK ImbrieModel.SLPolar

namespace QPFRow

/-! ## 1. The row and the route -/

/-- **The Type I formal row** of the key `r` at `(L, e, n)` (reducible, so that its fields unfold to
Dan's data under `simp` and instance search). -/
abbrev rowI (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'') :
    FormalRow where
  F := F
  par' := par'
  γ := γ
  L := L
  κ := coords e
  emb := ofBox e
  mask := maskL e r.1
  hist := decH r.1.1
  clock := jOf F.par e
  u := fun _ => labL r.1.2.2.1
  u' := fun _ => labL r.1.2.2.2
  box := Ar (F.n γ).τ0 e r.1
  dom := Dr'' F par' γ L e n r
  tst := Tst F γ L e r.1

section Inst
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)

/-- **The route of a `QUO2a.Route` at a Type I row.** -/
def routeI (Rt : Route F) (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'') :
    RouteG (rowI F par' γ L e n r) :=
  ⟨Rt.T L e r, Rt.cn L e r, Rt.pv L e n r⟩

variable {F par' γ}

theorem runG_rowI {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (R : Prov L) (cn : TabMode)
    (x : coords e → ℝ) : runG (rowI F par' γ L e n r) R cn x = runR F par' γ L e r.1 R cn x := rfl

theorem FeG_rowI {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (R : Prov L) (cn : TabMode)
    (x : coords e → ℝ) : FeG (rowI F par' γ L e n r) R cn x = FeR F par' γ L e r.1 R cn x := rfl

/-- The generic row value at `rowI` is Dan's `Fe`. -/
theorem val_rowI {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (x : coords e → ℝ) :
    val (rowI F par' γ L e n r) x = QUT1Ref.Fe F par' γ L e r.1 x :=
  FeR_own F par' γ L e r.1 x

theorem phiR_routeI {Rt : Route F} {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (y : coords e → ℝ)
    (p : Bix → Frm L) : PhiR (routeI F par' γ Rt L e n r) y p = PhiRt F par' γ Rt L e r y p := rfl

theorem piR_routeI {Rt : Route F} {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (x y : coords e → ℝ) :
    piR (routeI F par' γ Rt L e n r) x y = piRt F par' γ Rt L e n r x y := rfl

theorem IxG_routeI {Rt : Route F} {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} :
    IxG (routeI F par' γ Rt L e n r) = Ix F Rt L e r := rfl

/-- **Dan's route B is the generic route B at `rowI`.** -/
theorem routeI_routeB (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L)
    (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'') :
    routeI F par' γ (routeB F γ pv) L e n r = routeBG (rowI F par' γ L e n r) (pv L e n r) := rfl

end Inst

/-! ## 2. Dan's statements are the generic ones at every witnessed later-clock row -/

/-- At every witnessed later-clock row (the guard of every statement of `QUO2a`). -/
def AtRows (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (Q : (L : ℕ) → CD.Key → ℕ → RowKey'' → Prop) :
    Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 → Q L e n r

section Iff
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} (Rt : Route F)

theorem gaugeStmt_iff :
    GaugeStmt F par' γ Rt ↔ AtRows F par' γ fun L e n r => GaugeG (routeI F par' γ Rt L e n r) := by
  unfold GaugeStmt AtRows GaugeG
  constructor
  · intro h L e n r h1 h2 x hx y hy
    exact (val_rowI y).trans (h L e n r h1 h2 x hx y hy)
  · intro h L e n r h1 h2 x hx y hy
    exact (val_rowI y).symm.trans (h L e n r h1 h2 x hx y hy)

theorem sensStmt_iff (Jf : WtFam) :
    SensStmt F par' γ Rt Jf ↔
      AtRows F par' γ fun L e n r => SensG (routeI F par' γ Rt L e n r) (Jf L e n r) := Iff.rfl

theorem endStmt_iff (Mf : EndFam) :
    EndStmt F par' γ Rt Mf ↔
      AtRows F par' γ fun L e n r => EndG (routeI F par' γ Rt L e n r) (Mf L e n r) := Iff.rfl

theorem prodStmt_iff (Jf : WtFam) (Mf : EndFam) (Nf : SumFam) :
    ProdStmt F par' γ Rt Jf Mf Nf ↔
      AtRows F par' γ fun L e n r =>
        ProdG (routeI F par' γ Rt L e n r) (Jf L e n r) (Mf L e n r) (Nf L e n r) := Iff.rfl

/-- The generic form of P4 at a free row (the changed free site `d` chosen by the prover). -/
def FreeRowG (βf : ℝ) : (L : ℕ) → CD.Key → ℕ → RowKey'' → Prop := fun L e n r =>
  (∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d) →
    ∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d ∧
      ∃ hd : ((d : ℕ) : ℤ) ∈ CD.box e,
        FrozenG (routeI F par' γ Rt L e n r) (fun y => QUPreAe.aOf r.1 d * y (QUT1Zero.kOf e d hd))
          {QUT1Zero.kOf e d hd} (fun _ => βf)

theorem frozenFree_iff (βf : ℝ) :
    FrozenFreeStmt F par' γ Rt βf ↔ AtRows F par' γ (FreeRowG (par' := par') (γ := γ) Rt βf) := Iff.rfl

/-- The generic form of the free closure at a free row: all coordinates, rate `2/5`. -/
def FreeCloG (βf : ℝ) (Nf : SumFam) : (L : ℕ) → CD.Key → ℕ → RowKey'' → Prop := fun L e n r =>
  (∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d) →
    ClosureG (routeI F par' γ Rt L e n r) Finset.univ (fun _ => βf) (Nf L e n r) (fun _ => 2 / 5)

theorem freeClosure_iff (βf : ℝ) (Nf : SumFam) :
    FreeClosure F par' γ Rt βf Nf ↔ AtRows F par' γ (FreeCloG (par' := par') (γ := γ) Rt βf Nf) :=
  ⟨fun h L e n r h1 h2 h3 c _ => h L e n r h1 h2 h3 c,
    fun h L e n r h1 h2 h3 c => h L e n r h1 h2 h3 c (Finset.mem_univ c)⟩

/-- The generic form of P4 with the core closure at a core row: `FrozenG` at the frozen rate `2 b̃^{τm}`,
`ClosureG` at the total rate `3 b̃^{τm}`. -/
def CoreRowG (C : I1BRun.Consts) (dstar CQ : ℝ) (Nf : SumFam) :
    (L : ℕ) → CD.Key → ℕ → RowKey'' → Prop := fun L e n r =>
  (∀ d : Fin L, ¬ QPDRL.ChangedFree F par' γ L e n r d) →
    ∃ M : QUDRBirth.CoreM4 F γ e n (Dr'' F par' γ L e n r),
      ((1 ≤ M.m ∧ (M.S.card : ℝ) ≤ CQ * M.m) ∨
        ∃ (ω : Disorder) (k : ℕ) (SB : PP.Iv), M.m = F.par.a (k + 1) ∧
          (SB.len : ℝ) ≤ F.par.G * F.par.a (k + 1) ∧
          M.S ⊆ QPDRP9.boxCoords e (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (k + 1) SB)) ∧
      FrozenG (routeI F par' γ Rt L e n r) (eigΛ M.K M.ia M.ib) M.S
        (fun _ => 2 * C.bt ^ (min 1 (dstar / C.Cbox) * M.m)) ∧
      ClosureG (routeI F par' γ Rt L e n r) M.S (fun _ => 2 * C.bt ^ (min 1 (dstar / C.Cbox) * M.m))
        (Nf L e n r) (fun _ => 3 * C.bt ^ (min 1 (dstar / C.Cbox) * M.m))

theorem frozenCore_iff (C : I1BRun.Consts) (dstar CQ : ℝ) (Nf : SumFam) :
    FrozenCoreStmt F par' γ Rt C dstar CQ Nf ↔ AtRows F par' γ (CoreRowG (par' := par') (γ := γ) Rt C dstar CQ Nf) := by
  constructor
  · intro h L e n r h1 h2 h3
    obtain ⟨M, hcb, hf, hc⟩ := h L e n r h1 h2 h3
    refine ⟨M, hcb, hf, fun c hc' => ?_⟩
    have h' : ∑ b ∈ IxG (routeI F par' γ Rt L e n r), Nf L e n r b c ≤
        C.bt ^ (min 1 (dstar / C.Cbox) * M.m) := hc c hc'
    show 2 * C.bt ^ (min 1 (dstar / C.Cbox) * M.m) + _ ≤ 3 * C.bt ^ (min 1 (dstar / C.Cbox) * M.m)
    linarith
  · intro h L e n r h1 h2 h3
    obtain ⟨M, hcb, hf, hc⟩ := h L e n r h1 h2 h3
    refine ⟨M, hcb, hf, fun c hc' => ?_⟩
    have h' : 2 * C.bt ^ (min 1 (dstar / C.Cbox) * M.m) + ∑ b ∈ Ix F Rt L e r, Nf L e n r b c ≤
        3 * C.bt ^ (min 1 (dstar / C.Cbox) * M.m) := hc c hc'
    linarith

end Iff

/-! ## 3. Dan's field input from the generic statements -/

section Field
open QXFinal3

/-- **`QUFinP.FrozenRoute` (the field `dr_route`'s input) from the generic per-row statements at `rowI`.** -/
theorem frozenRoute_of_G {P : DisorderLaw} {γ : ℝ} {hγ : (F3 P QUConst.qStar).InRange γ}
    {Rt : Route (F3 P QUConst.qStar)} {βf : ℝ} {Jf : WtFam} {Mf : EndFam} {Nf : SumFam}
    (hg : AtRows (F3 P QUConst.qStar) QUConst.qStar.par1 γ fun L e n r =>
      GaugeG (routeI _ QUConst.qStar.par1 γ Rt L e n r))
    (hf : AtRows (F3 P QUConst.qStar) QUConst.qStar.par1 γ (FreeRowG (par' := QUConst.qStar.par1) (γ := γ) Rt βf))
    (hcore : AtRows (F3 P QUConst.qStar) QUConst.qStar.par1 γ
      (CoreRowG (par' := QUConst.qStar.par1) (γ := γ) Rt (QUFin.Cs hγ) 2 QUConst.qStar.CQ Nf))
    (hs : AtRows (F3 P QUConst.qStar) QUConst.qStar.par1 γ fun L e n r =>
      SensG (routeI _ QUConst.qStar.par1 γ Rt L e n r) (Jf L e n r))
    (he : AtRows (F3 P QUConst.qStar) QUConst.qStar.par1 γ fun L e n r =>
      EndG (routeI _ QUConst.qStar.par1 γ Rt L e n r) (Mf L e n r))
    (hp : AtRows (F3 P QUConst.qStar) QUConst.qStar.par1 γ fun L e n r =>
      ProdG (routeI _ QUConst.qStar.par1 γ Rt L e n r) (Jf L e n r) (Mf L e n r) (Nf L e n r))
    (hc : AtRows (F3 P QUConst.qStar) QUConst.qStar.par1 γ
      (FreeCloG (par' := QUConst.qStar.par1) (γ := γ) Rt βf Nf)) :
    QUFinP.FrozenRoute P γ hγ Rt βf Jf Mf Nf :=
  ⟨(gaugeStmt_iff Rt).2 hg, (frozenFree_iff Rt βf).2 hf, (frozenCore_iff Rt _ _ _ Nf).2 hcore,
    (sensStmt_iff Rt Jf).2 hs, (endStmt_iff Rt Mf).2 he, (prodStmt_iff Rt Jf Mf Nf).2 hp,
    (freeClosure_iff Rt βf Nf).2 hc⟩

end Field

/-! ## 4. Validation: the generic assembly gives Dan's late free statement -/

section Valid
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **`QUAudDR.LateFreeExStmt` through `QPFRow.pairLipG_rate` at `rowI`** (not through Dan's
`lateFreeEx_of_frozen`). -/
theorem lateFreeEx_of_G {Rt : Route F} {βf : ℝ} {Jf : WtFam} {Mf : EndFam} {Nf : SumFam}
    (hg : AtRows F par' γ fun L e n r => GaugeG (routeI F par' γ Rt L e n r))
    (hf : AtRows F par' γ (FreeRowG (par' := par') (γ := γ) Rt βf))
    (hs : AtRows F par' γ fun L e n r => SensG (routeI F par' γ Rt L e n r) (Jf L e n r))
    (he : AtRows F par' γ fun L e n r => EndG (routeI F par' γ Rt L e n r) (Mf L e n r))
    (hp : AtRows F par' γ fun L e n r =>
      ProdG (routeI F par' γ Rt L e n r) (Jf L e n r) (Mf L e n r) (Nf L e n r))
    (hc : AtRows F par' γ (FreeCloG (par' := par') (γ := γ) Rt βf Nf)) :
    QUAudDR.LateFreeExStmt F par' γ := by
  intro L e n r h1 h2 hex
  obtain ⟨d, hd, hdb, hfro⟩ := hf L e n r h1 h2 hex
  refine ⟨d, hd, hdb, ?_⟩
  have key := pairLipG_rate (hg L e n r h1 h2) (hs L e n r h1 h2) (he L e n r h1 h2)
    (hp L e n r h1 h2) hfro (fun c _ => hc L e n r h1 h2 hex c (Finset.mem_univ c))
  intro x hx y hy hr
  have k := key x hx y hy hr
  simp only at k ⊢
  rw [val_rowI, val_rowI] at k
  exact k

end Valid

/-! ## 5. Tested gaps at `rowI` -/

/-- **The tested births of `rowI` pass the generic gap test at factor `2`** (`QUO2a.routeB_gapOK`). -/
theorem testGap_rowI (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : RowKey'') : TestGapG (rowI F par' γ L e n r) 2 := by
  intro x hx b hb ht
  have hmem : b ∈ Ix F (routeB F γ fun L e _ _ x => ownAt F γ L e x) L e r :=
    Finset.mem_filter.2 ⟨hb, ht⟩
  have h := routeB_gapOK F par' γ (fun L e _ _ x => ownAt F γ L e x) hx hmem
  have hz : zG (rowI F par' γ L e n r) x b.1 =
      FC.wPassC par' (WT F par' γ (ofBox e x)) (runL F par' γ L e r.1 x b.1) := by
    unfold zG
    exact congrArg _ (runR_own F par' γ L e r.1 x b.1)
  rw [hz]
  exact h

end QPFRow
