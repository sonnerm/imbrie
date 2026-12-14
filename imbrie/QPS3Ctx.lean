import imbrie.QUSvZone
import imbrie.QUCoreTab
import imbrie.QPRun
import imbrie.QUO2aRun
import imbrie.QPFRow
import imbrie.QPFRowI
import imbrie.QPFRowGenEnd
import imbrie.QPT1Price
import imbrie.QPRLKey

/-! # QPS3Ctx · S3, residual `CtxG` (`SlicesOnGuard` at the tested births): the reduction to the zone invariant

Roadmap item S3 (`QA_ROADMAP.md`), log `imbrie/QP_S3_log.md`. Plan: `QU_PLAN_END.md` Part B (B1, B3, B6).

**What `SlicesOnGuardG ρ x b` says** (opened): for EVERY context `e'` of the sites outside `clip B` there is a
configuration `y'` of `clip S ∖ clip B` such that the slice of the birth matrix `K_B(x)` on `clip B` at `e'`
EQUALS (as a matrix) its slice at `ctxOut B S y'` (the context that is `y'` on `S ∖ B` and `0` off `S`). The
gap test of the domain reads only the latter slices; `endpoint_testedG` uses the hypothesis only to transfer
the tested gaps to every slice.

§1 **Localisation (B1).** `slice_ctxOut_of_supp`: a matrix supported on `S` has, at every context, the slice of
the context restricted to `S ∖ Q` and padded by `0` (no `Q ⊆ S` needed). Hence `slicesOnGuardG_of_supp`
(`K_B(x)` supported on `clip S` ⇒ `SlicesOnGuardG ρ x b`) and Dan's form `slicesOnGuard_of_supp`
(`QUO2b.SlicesOnGuard`).

§2 **From the zone invariant (B3).** `supp_KbG_of_zinv`: `QUSv.ZInv Z` of the post-pass state of the tested
birth's clock, `clip S ⊆ Z` and the booking clause `QPGLoc.AsgIn (clip S)` at the birth give the support of
`K_B(x)` on `clip S` (`QUSv.asg_items`, `QUSv.birthOp_suppG`). The named zone hypothesis at a row is
`ZoneCtxG ρ` (per tested birth and base point) or, in the shape the zone workers carry it, `ZoneRunG ρ Zf Vf`
(per clock: `ZInv (Zf x k)` of the post-pass state, `Vf x k ⊆ Zf x k`, QUSv's `GuardSepZ` at `Vf x k`, and the
tested births meeting `Λ` with their guard in `Vf x k`, i.e. `QULm.GateRestp.loc`). Headlines:
**`ctxG_of_zoneCtx`**, **`ctxG_of_zoneRun`**, and Dan's shape **`hctx_typeI_of_zoneRun`**.

§3 **Non-vacuity of the zone clause `ZInv`**: `zinv_start` (the canonical start satisfies `ZInv` at EVERY zone,
every mask); the booking clause `AsgIn` is the one that can fail, see `QPS3Fail`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPRun QUO2aRun QPFRow QPFRowGen
open QPT1Price QPRLK

namespace QPS3

/-! ## 1. Localisation (B1) -/

section Loc
variable {L : ℕ}

/-- The configuration of `S ∖ Q` read off a context of `Q`. -/
def restr {Q S : Finset (Fin L)} (e' : BHFibers.Outside Q) : I1FEmb.Cfg (S \ Q) :=
  fun i => e' ⟨i.1, (Finset.mem_sdiff.1 i.2).2⟩

/-- **A matrix supported on `S` has, at every context `e'` of `Q`, the slice of the padded context
`ctxOut Q S (e'|_{S∖Q})`.** No `Q ⊆ S` is needed. -/
theorem slice_ctxOut_of_supp {Q S : Finset (Fin L)} {K : Op L} (hK : MFI.SupportedOn S K)
    (e' : BHFibers.Outside Q) :
    BHFibers.slice Q K e' = BHFibers.slice Q K (I1WRun.ctxOut Q S (restr (S := S) e')) := by
  refine QUCore.slice_eq_of_supp (hK.mono Finset.subset_union_left : MFI.SupportedOn (S ∪ Q) K)
    Finset.subset_union_right ?_
  intro i hi
  have hiS : i.1 ∈ S \ Q := Finset.mem_sdiff.2 ⟨(Finset.mem_union.1 hi).resolve_right i.2, i.2⟩
  unfold I1WRun.ctxOut
  simp only [hiS, ↓reduceDIte]
  rfl

end Loc

/-- **B1 at a generic row**: if the birth matrix `K_B(x)` is supported on `clip S`, it is read on its guard. -/
theorem slicesOnGuardG_of_supp {ρ : FormalRow} {x : ρ.κ → ℝ} {b : Bix}
    (hK : MFI.SupportedOn (clip ρ.L b.2.2.2) (KbG ρ x b)) : SlicesOnGuardG ρ x b :=
  fun e' => ⟨restr e', slice_ctxOut_of_supp hK e'⟩

/-- **B1 in Dan's form** (`QUO2b.SlicesOnGuard`, any family). -/
theorem slicesOnGuard_of_supp {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}
    {r : RowKey} {k : ℕ} {q : PP.Iv × PP.Iv × PP.Iv} {x : coords e → ℝ}
    (hK : MFI.SupportedOn (clip L q.2.2) (QUO2b.Kb F par' γ L e r k q x)) :
    QUO2b.SlicesOnGuard F par' γ L e r k q x :=
  fun e' => ⟨restr e', slice_ctxOut_of_supp hK e'⟩

/-! ## 2. From the zone invariant (B3) -/

section Zone
variable (ρ : FormalRow)

/-- **B3 at a generic row**: the zone invariant of the post-pass state at a zone containing the guard, and the
booking clause `AsgIn (clip S)` of the birth, give the support of `K_B(x)` on `clip S`. -/
theorem supp_KbG_of_zinv {x : ρ.κ → ℝ} {b : Bix} {Z : Finset (Fin ρ.L)}
    (hZ : QUSv.ZInv Z (zG ρ x b.1).st) (hSZ : clip ρ.L b.2.2.2 ⊆ Z)
    (hA : QPGLoc.AsgIn (W ρ x).P (clip ρ.L b.2.2.2) (zG ρ x b.1) b.2.1 b.2.2.1) :
    MFI.SupportedOn (clip ρ.L b.2.2.2) (KbG ρ x b) := by
  have hi := QUSv.asg_items (W ρ x).P (zG ρ x b.1) hZ (le_refl Z) hA (Or.inl hSZ)
  exact QUSv.birthOp_suppG (W ρ x).P (zG ρ x b.1) hi.1 hi.2

/-- **The zone hypothesis of `CtxG`, per tested birth**: at every point of the domain and every tested
birth, a zone `Z` with `ZInv Z` of the post-pass state of the birth's clock, the guard inside `Z`, and the
booking clause `AsgIn (clip S)` of the birth. -/
def ZoneCtxG : Prop :=
  ∀ x ∈ ρ.dom, ∀ b ∈ IxG (routeARTG ρ), ∃ Z : Finset (Fin ρ.L),
    QUSv.ZInv Z (zG ρ x b.1).st ∧ clip ρ.L b.2.2.2 ⊆ Z ∧
      QPGLoc.AsgIn (W ρ x).P (clip ρ.L b.2.2.2) (zG ρ x b.1) b.2.1 b.2.2.1

/-- **`CtxG` from the zone hypothesis.** -/
theorem ctxG_of_zoneCtx (h : ZoneCtxG ρ) : CtxG ρ := by
  intro x hx b hb
  obtain ⟨Z, hZ, hSZ, hA⟩ := h x hx b hb
  exact slicesOnGuardG_of_supp (supp_KbG_of_zinv ρ hZ hSZ hA)

/-- **The zone hypothesis in the shape the zone workers carry it** (QUSv's `zinv_run_QULk`, `GuardSepZ`;
QULm's `GateRestp.loc`), with zone `Zf x k` and value box `Vf x k` at the post-pass state of clock `k`. -/
structure ZoneRunG (Zf Vf : (ρ.κ → ℝ) → ℕ → Finset (Fin ρ.L)) : Prop where
  /-- the zone invariant of the post-pass state of every clock before the row's -/
  zinv : ∀ x ∈ ρ.dom, ∀ k < ρ.clock, QUSv.ZInv (Zf x k) (zG ρ x k).st
  /-- the value box lies in the zone -/
  sub : ∀ x ∈ ρ.dom, ∀ k < ρ.clock, Vf x k ⊆ Zf x k
  /-- QUSv's booking clauses at the value box -/
  gs : ∀ x ∈ ρ.dom, ∀ k < ρ.clock,
    QUSv.GuardSepZ (W ρ x).P (zG ρ x k) (I1OpRun.birthsAt ρ.hist k) (Vf x k)
  /-- a tested birth meets `Λ` and its guard lies in the value box of its clock (`QULm.GateRestp.loc`) -/
  tst : ∀ x ∈ ρ.dom, ∀ b ∈ IxG (routeARTG ρ),
    (clip ρ.L b.2.2.1).Nonempty ∧ clip ρ.L b.2.2.2 ⊆ Vf x b.1

theorem zoneCtx_of_zoneRun {Zf Vf : (ρ.κ → ℝ) → ℕ → Finset (Fin ρ.L)} (h : ZoneRunG ρ Zf Vf) :
    ZoneCtxG ρ := by
  intro x hx b hb
  have hb' := (mem_bixG ρ).1 (Finset.mem_filter.1 hb).1
  obtain ⟨hB, hV⟩ := h.tst x hx b hb
  exact ⟨Zf x b.1, h.zinv x hx b.1 hb'.1, hV.trans (h.sub x hx b.1 hb'.1),
    (h.gs x hx b.1 hb'.1).asg b.2 hb'.2 hB hV⟩

/-- **`CtxG` from the zone invariant along the run** (headline of the reduction). -/
theorem ctxG_of_zoneRun {Zf Vf : (ρ.κ → ℝ) → ℕ → Finset (Fin ρ.L)} (h : ZoneRunG ρ Zf Vf) : CtxG ρ :=
  ctxG_of_zoneCtx ρ (zoneCtx_of_zoneRun ρ h)

end Zone

/-- **Dan's `hctx` (the hypothesis of `QUO2b.endStmt_P6`, `QPFRowGen.endStmt_P6_G`) from the zone invariant**
at every Type I row with a witnessed base and a later clock. -/
theorem hctx_typeI_of_zoneRun {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    (Zf Vf : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → ℕ → Finset (Fin L))
    (h : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ZoneRunG (rowI F par' γ L e n r) (Zf L e n r) (Vf L e n r)) :
    ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ x ∈ Dr'' F par' γ L e n r, ∀ b ∈ QUO2a.Ix F (QUO2b.routeART F par' γ) L e r,
        QUO2b.SlicesOnGuard F par' γ L e r.1 b.1 b.2 x := by
  intro L e n r hr h0 x hx b hb
  have hix : IxG (routeARTG (rowI F par' γ L e n r)) = QUO2a.Ix F (QUO2b.routeART F par' γ) L e r := by
    rw [← routeART_eq]
    rfl
  have hc := ctxG_of_zoneRun _ (h L e n r hr h0) x hx b (by rw [hix]; exact hb)
  intro e'
  obtain ⟨y', hy'⟩ := hc e'
  refine ⟨y', ?_⟩
  show BHFibers.slice _ (QUO2b.Kb F par' γ L e r.1 b.1 b.2 x) e' =
    BHFibers.slice _ (QUO2b.Kb F par' γ L e r.1 b.1 b.2 x) (I1WRun.ctxOut _ _ y')
  rw [← kbG_rowI (n := n)]
  exact hy'

/-! ## 3. Non-vacuity of the zone clause -/

/-- **The canonical start satisfies `ZInv` at EVERY zone** (any mask, sample, parameters): its supports are
exact (`QUSup.startS_fstartY_any`) and it has no table. -/
theorem zinv_start {L : ℕ} (P : Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (plus : Config L) (Z : Finset (Fin L)) : QUSv.ZInv Z (FC.fstartY P n μ ω o L plus).st := by
  have h0 := QUSup.startS_fstartY_any P n μ ω o L plus
  refine QUSv.ZInv.of_exact h0.s (fun j hj => absurd hj (h0.notab j)) Z

/-- The same at the start of every formal row. -/
theorem zinv_start_row (ρ : FormalRow) (y : ρ.κ → ℝ) (Z : Finset (Fin ρ.L)) :
    QUSv.ZInv Z (start ρ y).st :=
  zinv_start _ _ _ _ _ _ Z

end QPS3
