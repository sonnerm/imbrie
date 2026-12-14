import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPDRSplit
import imbrie.QPDRARow
import imbrie.QPRLKey
import imbrie.QPRLKRow
import imbrie.QPDRA2Ext
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QXFinal3
import imbrie.QCBud

/-! # QCRem · the remainder form `Ψ = Φ − Λ` of the frozen core statements (task QCRem)

`QCBud.frameVar_of_frozen`: `QUO2a.FrozenCoreStmt`, `SensStmt`, `EndStmt`, `ProdStmt` together bound the
dependence of the row value `Φ` on ALL frozen frames by the ROW's budget `b̃^{τ M.m}`. A frozen birth nested in
the row's core contributes at its own, smaller, tag (it changes the birth matrix `K_B` of the core, hence the
row's two eigenvalues, at first order). In truth that term is part of the leading part `Λ`; the route loses the
cancellation because `Λ` is frame-free in `FrozenCoreStmt` while `Φ` is not.

**The remainder form.** Give `Λ` the frames too:

* `CoreDat L`: the core datum of a row: the history clock `k` and the triple `q = (C, B, S)` of the core's
  birth, the context `yc` of `S ∖ B` and the two labels `za`, `zb` on `B` (the data of
  `QUDRBirth.BirthRun.toBlock`). In `FrozenCorePsiStmt` it is asked to be a birth of the row's index
  `QUGCaRoot.bix` (a birth of the local history `decH r.1.1` at a clock before the row's).
* `zR`: the state of the provider run after the completed pass of a clock (`QUDRBirth.zL` for `runR`);
  `lamR`: the eigenvalue at a label of the slice at `yc` of the birth matrix `RS.birthOp` of the datum at
  `zR … cd.k` (`I1WRun.lam`: `QUDRBirth.birthSlice` for `runR`);
* `Lam cd T cn y p = lamR(za) − lamR(zb)` at the provider of `Φ` (births of `T` frozen at `p`, the others
  in-run at `y`): **the eigenvalue difference of the frozen run's own birth matrix of the core**. It reads the
  frames of the births of clocks `< cd.k` only (`lam_congr`): not the frame of the core itself.
* `PsiRt = PhiRt − LamRt`.

**Statements** (`Cd : CoreFam` chooses the datum of every row):
* `FrozenCorePsiStmt Rt Cd C d* C_Q N`: the datum is in `bix`; `∃ M : CoreM4`, the card-or-box conjunct of
  `LateCoreBoxStmt` verbatim, the **gauge clause** `Λ(y, π x y) = eigΛ M.K M.ia M.ib y` on `Dr''`, the
  frozen-frame bound of `Ψ` at the rate `2 b̃^{τ m}` (base frames `π x x`), and the core closure.
* `SensPsiStmt Rt Cd J`: P5 for `Ψ` at the core rows.
`EndStmt` (P6) and `ProdStmt` (P7) are QUO2a's, unchanged.

**Proved.**
* `lateCoreBox_of_psi`: `QUFin.LateCoreBoxStmt` from `GaugeStmt`, `FrozenCorePsiStmt`, `SensPsiStmt`,
  `EndStmt`, `ProdStmt`, through `QUGCaRoot.pairLip_of_productFrames` (any route, any `F`, any constants).
* `late_core_psi_F3`, `dr_of_psi`: at `F3 P qStar`, the field `dr` from `ext`, `late_free` and the
  `Ψ`-statements at any constants with `δ' = β_B τ/2 − κ_B ≥ 1/40000` (`QCBud.dr_now_delta`).
* Vacuity: `lamR_own` (at the run's own provider and tables `lamR` is the eigenvalue of
  `QUDRBirth.birthSlice`), `lam_congr`, `lam_of_none`, `psi_none`: with no frozen birth,
  `Ψ y p = Fe y − (λ_za − λ_zb)(K_B(y))` for every `p`; `lateCoreBox_of_psi_none`: then
  `FrozenCorePsiStmt` alone gives `LateCoreBoxStmt` (it IS the conclusion at the rate `2 b̃^{τ m}`, with `Λ`
  pinned to the actual birth block by the gauge clause: `CoreM4.trivial` no longer qualifies).
* What a strong step does with assigned items (`out_aIdx`, `out_pend_idx`, `out_ord_idx`, `outStR_pend`,
  `outStR_ord`): after the step only the unassigned atoms and pending records exist, every ordinary record is
  carried, and the assigned ones enter the table only (`PX.StrongData.Atab`).
* Nested boxes: `sites_clip_mono`, `padS_mono`, `boxOf_sites_mono`, `boxS_sites_mono`, `tst_of_nested`,
  `tst_of_nested_F3`: a birth of an earlier clock whose guard lies in the guard of a tested birth (and does not
  lie to the right of `Λ`) is tested.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def

namespace QCRem
open QPT1Price QPRLT1 QPDR QPDRA QPRLK QPDRA2 ImbrieModel.SLPolar QUO2aRun QUO2a QXFinal3

/-! ## 1. The core datum and `Λ` in the provider run -/

/-- **The core datum of a row**: the history clock `k` and the triple `q = (C, B, S)` of the birth whose
matrix carries the leading part, the context `yc` on `S ∖ B` and the two labels `za`, `zb` on `B`. -/
structure CoreDat (L : ℕ) where
  k : ℕ
  q : Trip
  yc : I1FEmb.Cfg (RS.clip L q.2.2 \ RS.clip L q.2.1)
  za : BHFibers.Inside (RS.clip L q.2.1)
  zb : BHFibers.Inside (RS.clip L q.2.1)

/-- A core datum for every row. -/
abbrev CoreFam := (L : ℕ) → CD.Key → ℕ → RowKey'' → CoreDat L

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- The state of the provider run after the completed pass of clock `k` (`QUDRBirth.zL` for `runR`). -/
def zR (R : Prov L) (cn : TabMode) (x : coords e → ℝ) (k : ℕ) : GState L :=
  FC.wPassC par' (WT F par' γ (ofBox e x)) (runR F par' γ L e r R cn x k)

/-- **The eigenvalue at a label of the birth block of the datum, in the provider run**: `I1WRun.lam` of the
birth matrix `RS.birthOp` of `cd.q` at the post-pass state of clock `cd.k`, slice at the context `cd.yc`. -/
def lamR (cd : CoreDat L) (R : Prov L) (cn : TabMode) (x : coords e → ℝ)
    (a : BHFibers.Inside (RS.clip L cd.q.2.1)) : ℝ :=
  I1WRun.lam (birthOp (F.Pr γ (ofBox e x)) (zR F par' γ L e r R cn x cd.k) cd.q.1 cd.q.2.1)
    (RS.clip L cd.q.2.1) (RS.clip L cd.q.2.2) cd.yc a

/-- **`Λ(y, p)`**: the eigenvalue difference at the two labels of the frozen run's own birth matrix of the
core (births of `T` frozen at `p`, the others in-run at `y`, tables by `cn`: the provider of `QUO2a.Phi`). -/
def Lam (cd : CoreDat L) (T : Bix → Prop) (cn : TabMode) (y : coords e → ℝ) (p : Bix → Frm L) : ℝ :=
  lamR F par' γ L e r cd (mixProv T (frzProv p) (ownAt F γ L e y)) cn y cd.za -
    lamR F par' γ L e r cd (mixProv T (frzProv p) (ownAt F γ L e y)) cn y cd.zb

/-- At the run's own provider and tables, `lamR` is the eigenvalue of the actual birth slice
(`QUDRBirth.birthSlice`, state `QUDRBirth.zL`). -/
theorem lamR_own (cd : CoreDat L) (x : coords e → ℝ) (a : BHFibers.Inside (RS.clip L cd.q.2.1)) :
    lamR F par' γ L e r cd (ownAt F γ L e x) (fun _ _ => false) x a =
      I1WRun.lam (birthOp (F.Pr γ (ofBox e x)) (QUDRBirth.zL F par' γ L e r cd.k x) cd.q.1 cd.q.2.1)
        (RS.clip L cd.q.2.1) (RS.clip L cd.q.2.2) cd.yc a := by
  unfold lamR zR
  rw [runR_own]

/-- **`Λ` reads the frames of the births of `T` at the clocks before the core's only** (the frame of the
core itself and of later births does not enter its birth matrix). -/
theorem lam_congr (cd : CoreDat L) (T : Bix → Prop) (cn : TabMode) (y : coords e → ℝ)
    {p p' : Bix → Frm L}
    (h : ∀ j < cd.k, ∀ q ∈ I1OpRun.birthsAt (decH r.1) j, T (j, q) → p (j, q) = p' (j, q)) :
    Lam F par' γ L e r cd T cn y p = Lam F par' γ L e r cd T cn y p' := by
  have hrun := runR_congr F par' γ L e r (R1 := mixProv T (frzProv p) (ownAt F γ L e y))
    (R2 := mixProv T (frzProv p') (ownAt F γ L e y)) (cn1 := cn) (cn2 := cn) y cd.k
    (fun j hj q hq Z => by
      by_cases hT : T (j, q)
      · simp only [mixProv, frzProv, hT, ↓reduceIte]
        exact h j hj q hq hT
      · simp only [mixProv, hT, ↓reduceIte])
    (fun _ _ _ _ => rfl)
  unfold Lam lamR zR
  rw [hrun]

/-- **With no frozen birth executed before the core's clock and the run's tables there, `Λ` is the actual
eigenvalue difference at every frame tuple.** -/
theorem lam_of_none (cd : CoreDat L) (T : Bix → Prop) (cn : TabMode) (y : coords e → ℝ)
    (p : Bix → Frm L) (hT : ∀ j < cd.k, ∀ q ∈ I1OpRun.birthsAt (decH r.1) j, ¬ T (j, q))
    (hc : ∀ j < cd.k, ∀ q ∈ I1OpRun.birthsAt (decH r.1) j, cn j q = false) :
    Lam F par' γ L e r cd T cn y p =
      lamR F par' γ L e r cd (ownAt F γ L e y) (fun _ _ => false) y cd.za -
        lamR F par' γ L e r cd (ownAt F γ L e y) (fun _ _ => false) y cd.zb := by
  have hrun := runR_congr F par' γ L e r (R1 := mixProv T (frzProv p) (ownAt F γ L e y))
    (R2 := ownAt F γ L e y) (cn1 := cn) (cn2 := fun _ _ => false) y cd.k
    (fun j hj q hq Z => by simp only [mixProv, hT j hj q hq, ↓reduceIte])
    (fun j hj q hq => hc j hj q hq)
  unfold Lam lamR zR
  rw [hrun]

end Row

/-! ## 2. The `Ψ`-statements -/

section Stmts
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)

/-- `Λ` of the route and the core family at a row. -/
abbrev LamRt (Rt : Route F) (Cd : CoreFam) (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'')
    (y : coords e → ℝ) (p : Bix → Frm L) : ℝ :=
  Lam F par' γ L e r.1 (Cd L e n r) (Rt.T L e r) (Rt.cn L e r) y p

/-- **`Ψ = Φ − Λ`** of the route and the core family at a row. -/
abbrev PsiRt (Rt : Route F) (Cd : CoreFam) (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'')
    (y : coords e → ℝ) (p : Bix → Frm L) : ℝ :=
  PhiRt F par' γ Rt L e r y p - LamRt F par' γ Rt Cd L e n r y p

/-- **P4 and the core closure for the remainder, core rows.** At a witnessed later-clock row with no changed
free site: the core datum is a birth of the row's index `bix`; M4 data with the card-or-box conjunct of
`QUFin.LateCoreBoxStmt` verbatim; the **gauge clause** for the birth term, `Λ(y, π x y) = eigΛ M.K M.ia M.ib y`
on `Dr''`; the frozen-frame pairwise bound of `Ψ` at the rate `2 b̃^{τm}` (base frames `π x x`); the closure
`Σ_b N_b(c) ≤ b̃^{τm}` on `S`. -/
def FrozenCorePsiStmt (Rt : Route F) (Cd : CoreFam) (C : I1BRun.Consts) (dstar CQ : ℝ)
    (Nf : SumFam) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    (∀ d : Fin L, ¬ QPDRL.ChangedFree F par' γ L e n r d) →
    ((Cd L e n r).k, (Cd L e n r).q) ∈ QUGCaRoot.bix F e r ∧
    ∃ M : QUDRBirth.CoreM4 F γ e n (Dr'' F par' γ L e n r),
      ((1 ≤ M.m ∧ (M.S.card : ℝ) ≤ CQ * M.m) ∨
        ∃ (ω : Disorder) (k : ℕ) (SB : PP.Iv), M.m = F.par.a (k + 1) ∧
          (SB.len : ℝ) ≤ F.par.G * F.par.a (k + 1) ∧
          M.S ⊆ QPDRP9.boxCoords e (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (k + 1) SB)) ∧
      (∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
        LamRt F par' γ Rt Cd L e n r y (piRt F par' γ Rt L e n r x y) = eigΛ M.K M.ia M.ib y) ∧
      (∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
        Rel (Ar (F.n γ).τ0 e r.1) M.S x y →
        |PsiRt F par' γ Rt Cd L e n r y (piRt F par' γ Rt L e n r x x) -
            PsiRt F par' γ Rt Cd L e n r x (piRt F par' γ Rt L e n r x x)| ≤
          rho M.S (fun _ => 2 * C.bt ^ (min 1 (dstar / C.Cbox) * M.m)) x y) ∧
      ∀ c ∈ M.S, ∑ b ∈ Ix F Rt L e r, Nf L e n r b c ≤ C.bt ^ (min 1 (dstar / C.Cbox) * M.m)

/-- **P5 for the remainder, core rows.** Nonnegative per-birth weights, and for two points of `Dr''`
line-connected along some `S`, `Ψ` at `y` moves between the frames `π x y` and the base frames `π x x` by at
most `Σ_b J_b(y) dist`. -/
def SensPsiStmt (Rt : Route F) (Cd : CoreFam) (Jf : WtFam) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    (∀ d : Fin L, ¬ QPDRL.ChangedFree F par' γ L e n r d) →
    (∀ b ∈ Ix F Rt L e r, ∀ y ∈ Dr'' F par' γ L e n r, 0 ≤ Jf L e n r b y) ∧
    ∀ S : Finset (coords e), ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
      Rel (Ar (F.n γ).τ0 e r.1) S x y →
      |PsiRt F par' γ Rt Cd L e n r y (piRt F par' γ Rt L e n r x y) -
          PsiRt F par' γ Rt Cd L e n r y (piRt F par' γ Rt L e n r x x)| ≤
        ∑ b ∈ Ix F Rt L e r, Jf L e n r b y *
          dist (piRt F par' γ Rt L e n r x y b) (piRt F par' γ Rt L e n r x x b)

end Stmts

/-! ## 3. The L theorem for the remainder form -/

section L
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **L, core rows, remainder form: `QUFin.LateCoreBoxStmt` from P3b, the `Ψ`-forms of P4 (with the gauge
clause for `Λ` and the core closure) and P5, and QUO2a's P6, P7.** -/
theorem lateCoreBox_of_psi {Rt : Route F} {Cd : CoreFam} {C : I1BRun.Consts} {dstar CQ : ℝ}
    {Jf : WtFam} {Mf : EndFam} {Nf : SumFam} (hg : GaugeStmt F par' γ Rt)
    (hf : FrozenCorePsiStmt F par' γ Rt Cd C dstar CQ Nf) (hs : SensPsiStmt F par' γ Rt Cd Jf)
    (he : EndStmt F par' γ Rt Mf) (hp : ProdStmt F par' γ Rt Jf Mf Nf) :
    QUFin.LateCoreBoxStmt F par' γ C dstar CQ := by
  intro L e n r hr h0 hno
  obtain ⟨-, M, hcb, hlam, hfro, hcl⟩ := hf L e n r hr h0 hno
  refine ⟨M, hcb, ?_⟩
  obtain ⟨hJ0, hsens⟩ := hs L e n r hr h0 hno
  have hpl := QUGCaRoot.pairLip_of_productFrames (A := Ar (F.n γ).τ0 e r.1)
    (S := M.S) (β := fun _ => 2 * C.bt ^ (min 1 (dstar / C.Cbox) * M.m))
    (D := Dr'' F par' γ L e n r)
    (g := fun x => QUT1Ref.Fe F par' γ L e r.1 x - eigΛ M.K M.ia M.ib x)
    (Ix F Rt L e r)
    (fun y p => PhiRt F par' γ Rt L e r y p - LamRt F par' γ Rt Cd L e n r y p)
    (piRt F par' γ Rt L e n r) (Jf L e n r) (Mf L e n r) (Nf L e n r) hJ0
    (fun b hb y hy c _ => hp L e n r hr h0 b hb y hy c)
    (fun x hx y hy _ => by rw [based hg hr h0 hx hy, hlam x hx y hy])
    (fun x hx => by rw [based hg hr h0 hx hx, hlam x hx x hx])
    hfro
    (fun x hx y hy hrel => hsens _ x hx y hy hrel)
    (fun x hx y hy hrel b hb _ => he L e n r hr h0 _ x hx y hy hrel b hb)
  refine QUFin.pairLip_mono hpl fun c hc => ?_
  have h := hcl c hc
  linarith

end L

/-! ## 4. At `F3 P qStar` -/

section F3
variable {P : DisorderLaw} {γ : ℝ}

/-- The late core statement at `F3 P qStar` from the `Ψ`-statements of one route, at any constants. -/
theorem late_core_psi_F3 {Rt : Route (F3 P QUConst.qStar)} {Cd : CoreFam} {C : I1BRun.Consts}
    {dstar : ℝ} {Jf : WtFam} {Mf : EndFam} {Nf : SumFam}
    (hg : GaugeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt)
    (hf : FrozenCorePsiStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Cd C dstar
      QUConst.qStar.CQ Nf)
    (hs : SensPsiStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Cd Jf)
    (he : EndStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Mf)
    (hp : ProdStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Jf Mf Nf) :
    QUFin.LateCoreBoxStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ C dstar QUConst.qStar.CQ :=
  lateCoreBox_of_psi hg hf hs he hp

/-- **The field `dr` at `γ` from `ext`, `late_free` and the `Ψ`-statements of one route**, at any run
constants with `δ' = β_B τ/2 − κ_B ≥ 1/40000` (through `QCBud.dr_now_delta`; no equation with `qStar.δ`). -/
theorem dr_of_psi (hγ : (F3 P QUConst.qStar).InRange γ) {C : I1BRun.Consts} {βB dstar : ℝ}
    (hbt0 : 0 < C.bt) (hbt6 : C.bt ≤ 1 / 6)
    (hbtε : C.bt ≤ ((F3 P QUConst.qStar).P γ).ε ^ (βB / 2)) (hd : 0 ≤ dstar)
    (hδ : 1 / 40000 ≤ βB * min 1 (dstar / C.Cbox) / 2 - (F3 P QUConst.qStar).bp.κB)
    {Rt : Route (F3 P QUConst.qStar)} {Cd : CoreFam} {Jf : WtFam} {Mf : EndFam} {Nf : SumFam}
    (hext : QPDRL.ExtLateStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (hfree : QUAudDR.LateFreeExStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (hg : GaugeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt)
    (hf : FrozenCorePsiStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Cd C dstar
      QUConst.qStar.CQ Nf)
    (hs : SensPsiStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Cd Jf)
    (he : EndStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Mf)
    (hp : ProdStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Jf Mf Nf) :
    QPRLK.DRT1Hyp'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ QXFinal2.K1 :=
  QCBud.dr_now_delta hγ hbt0 hbt6 hbtε hd hδ hext hfree (late_core_psi_F3 hg hf hs he hp)

end F3

/-! ## 5. Vacuity: no frozen birth -/

section None
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
  (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L)

/-- **With no frozen birth, `Ψ` is frame-constant**: `Ψ y p = Fe y − (λ_za − λ_zb)` of the actual birth
block of the datum at `y`. -/
theorem psi_none (Cd : CoreFam) {L : ℕ} {e : CD.Key} (n : ℕ) (r : RowKey'') (y : coords e → ℝ)
    (p : Bix → Frm L) :
    PsiRt F par' γ (routeNone F pv) Cd L e n r y p =
      QUT1Ref.Fe F par' γ L e r.1 y -
        (lamR F par' γ L e r.1 (Cd L e n r) (ownAt F γ L e y) (fun _ _ => false) y (Cd L e n r).za -
          lamR F par' γ L e r.1 (Cd L e n r) (ownAt F γ L e y) (fun _ _ => false) y
            (Cd L e n r).zb) := by
  show PhiRt F par' γ (routeNone F pv) L e r y p -
      Lam F par' γ L e r.1 (Cd L e n r) (fun _ => False) (fun _ _ => false) y p = _
  rw [phiNone, lam_of_none F par' γ L e r.1 (Cd L e n r) _ _ y p (fun _ _ _ _ h => h)
    (fun _ _ _ _ => rfl)]

/-- **With no frozen birth, `FrozenCorePsiStmt` alone gives the late core statement**: P3b, P5, P6, P7 hold
trivially (`gauge_none`, weights `0`), so the `Ψ`-form of P4 IS the conclusion (at the rate `2 b̃^{τm}`),
with `Λ` pinned to the birth block of the datum by the gauge clause. -/
theorem lateCoreBox_of_psi_none {Cd : CoreFam} {C : I1BRun.Consts} {dstar CQ : ℝ} {Nf : SumFam}
    (hf : FrozenCorePsiStmt F par' γ (routeNone F pv) Cd C dstar CQ Nf) :
    QUFin.LateCoreBoxStmt F par' γ C dstar CQ := by
  refine lateCoreBox_of_psi (Jf := fun _ _ _ _ _ _ => 0) (Mf := fun _ _ _ _ _ _ _ => 0)
    (gauge_none F par' γ pv) hf ?_ (end_none F par' γ pv _) (prod_none F par' γ pv _ _ _)
  intro L e n r _ _ _
  refine ⟨fun _ _ _ _ => le_rfl, fun S x _ y _ _ => ?_⟩
  rw [psi_none, psi_none]
  simp

end None

/-! ## 6. What a strong step does with the assigned items -/

section Step
variable {L : ℕ}

/-- After a strong step the atoms are the UNASSIGNED old atoms and the new tables. -/
theorem out_aIdx {I : PX.Inter L} (s : PX.StrongData I) :
    s.out.aIdx = ({j // s.asgA j = none} ⊕ s.tIdx) := rfl

/-- After a strong step the pending records are the UNASSIGNED old ones (each carried by `Tall`). -/
theorem out_pend_idx {I : PX.Inter L} (s : PX.StrongData I) :
    s.out.pend.idx = {q // s.asgQ q = none} := rfl

/-- Every ordinary record is carried (none is assigned). -/
theorem out_ord_idx {I : PX.Inter L} (s : PX.StrongData I) : s.out.ord.idx = I.st.ord.idx := rfl

/-- In the provider run the pending ledger of the output is the run's (`outStR` changes atoms only). -/
theorem outStR_pend {Z : GState L} (g : GData Z) (cn : g.tIdx → Bool) :
    (outStR g cn).pend = g.outSt.pend := rfl

/-- In the provider run the ordinary ledger of the output is the run's. -/
theorem outStR_ord {Z : GState L} (g : GData Z) (cn : g.tIdx → Bool) :
    (outStR g cn).ord = g.outSt.ord := rfl

end Step

/-! ## 7. Nested boxes: an earlier birth inside a tested birth is tested -/

/-- Clipping to `Λ = [o, o + L − 1]` is monotone on intervals that do not lie to the right of `Λ`. -/
theorem sites_clip_mono (o : ℤ) (L : ℕ) {I J : Birth.Geometry.Ival} (hlo : J.lo ≤ I.lo)
    (hhi : I.hi ≤ J.hi) (hm1 : I.lo ≤ o + L - 1) :
    (Birth.Geometry.Ival.clip o L I).sites ⊆ (Birth.Geometry.Ival.clip o L J).sites := by
  intro x hx
  unfold Birth.Geometry.Ival.sites Birth.Geometry.Ival.clip Birth.Geometry.Ival.ofEnds
    Birth.Geometry.Ival.hi at *
  simp only [Finset.mem_Icc] at hx ⊢
  have hI : I.lo ≤ I.lo + I.span := by omega
  omega

/-- The pad of the birth box is nondecreasing in the clock when the scales are. -/
theorem padS_mono (bp : BoxPar) (P : PX.Params) {k₀ k : ℕ} (hk : k₀ ≤ k) (ha : P.a k₀ ≤ P.a k) :
    bp.Kcmp * P.a k₀ + (reach bp P k₀ + bp.Cinv * P.a k₀ + 3) ≤
      bp.Kcmp * P.a k + (reach bp P k + bp.Cinv * P.a k + 3) := by
  have hr : reach bp P k₀ ≤ reach bp P k := by
    unfold reach
    exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hk)
  have h1 : bp.Kcmp * P.a k₀ ≤ bp.Kcmp * P.a k := Nat.mul_le_mul_left _ ha
  have h2 : bp.Cinv * P.a k₀ ≤ bp.Cinv * P.a k := Nat.mul_le_mul_left _ ha
  omega

/-- Boxes are monotone in the interval and in the pad, for an inner interval with `S₀.lo ≤ L − 1 + r₀`
(in particular when `S₀` meets `Λ`). -/
theorem boxOf_sites_mono (o : ℤ) (L : ℕ) {S₀ S : PP.Iv} {r₀ r : ℕ} (hS : S₀.Sub S) (hr : r₀ ≤ r)
    (hm1 : S₀.lo ≤ (L : ℤ) - 1) : (boxOf o L S₀ r₀).sites ⊆ (boxOf o L S r).sites := by
  have h0 := S₀.le
  have h1 := S.le
  unfold PP.Iv.Sub at hS
  unfold boxOf
  refine sites_clip_mono o L ?_ ?_ ?_
  · simp only [Birth.Geometry.Ival.pad, absIv, Birth.Geometry.Ival.ofEnds]
    omega
  · simp only [Birth.Geometry.Ival.pad, absIv, Birth.Geometry.Ival.ofEnds, Birth.Geometry.Ival.hi]
    omega
  · simp only [Birth.Geometry.Ival.pad, absIv, Birth.Geometry.Ival.ofEnds]
    omega

/-- **Nested guards have nested boxes**: `S₀ ⊆ S`, `k₀ ≤ k`, `a_{k₀} ≤ a_k`, and `S₀.lo ≤ L − 1` (true
when `S₀` meets `Λ`): the box of `(k₀, S₀)` lies in the box of `(k, S)`. -/
theorem boxS_sites_mono (bp : BoxPar) (P : PX.Params) (o : ℤ) (L : ℕ) {k₀ k : ℕ} {S₀ S : PP.Iv}
    (hS : S₀.Sub S) (hk : k₀ ≤ k) (ha : P.a k₀ ≤ P.a k) (hm1 : S₀.lo ≤ (L : ℤ) - 1) :
    (I1WRun.boxS bp P o L k₀ S₀).sites ⊆ (I1WRun.boxS bp P o L k S).sites := by
  unfold I1WRun.boxS
  exact boxOf_sites_mono o L hS (padS_mono bp P hk ha) hm1

/-- **An earlier birth nested in a tested birth is tested** (`QUO2a.Tst`): `q₀` a birth of the local history
at a clock `k₀ ≤ k`, its guard inside the guard of the tested birth `q` of clock `k`, with `S₀.lo ≤ L − 1`
(true when the guard meets `Λ`), the schedule nondecreasing between the two clocks. -/
theorem tst_of_nested (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) {k₀ k : ℕ}
    {q₀ q : Trip} (hq : Tst F γ L e r (k, q)) (hq₀ : q₀ ∈ I1OpRun.birthsAt (decH r.1) k₀)
    (hk : k₀ ≤ k) (hS : q₀.2.2.Sub q.2.2) (ha : (F.P γ).a (k₀ + 1) ≤ (F.P γ).a (k + 1))
    (hm1 : q₀.2.2.lo ≤ (L : ℤ) - 1) : Tst F γ L e r (k₀, q₀) :=
  ⟨hq₀, lt_of_le_of_lt hk hq.2.1,
    (boxS_sites_mono F.bp (F.P γ) 0 L hS (Nat.succ_le_succ hk) ha hm1).trans hq.2.2⟩

/-- At `F3` the schedule is increasing, so the scale hypothesis of `tst_of_nested` holds for `k₀ ≤ k`. -/
theorem tst_of_nested_F3 (P : DisorderLaw) (q' : Par) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    {k₀ k : ℕ} {q₀ q : Trip} (hq : Tst (F3 P q') γ L e r (k, q))
    (hq₀ : q₀ ∈ I1OpRun.birthsAt (decH r.1) k₀) (hk : k₀ ≤ k) (hS : q₀.2.2.Sub q.2.2)
    (hm1 : q₀.2.2.lo ≤ (L : ℤ) - 1) : Tst (F3 P q') γ L e r (k₀, q₀) :=
  tst_of_nested (F3 P q') γ L e r hq hq₀ hk hS
    (QPConstEx.aT_strictMono.monotone (Nat.succ_le_succ hk)) hm1

end QCRem
