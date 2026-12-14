import imbrie.QAGaugeZonePass

/-! # Two margins for the shrinking-zone induction

Before a pass reserve the diameter of a single atom. After the pass reserve
the larger diameter needed to transfer assignments from the full run.
The next scale's smaller reserve already covers that larger diameter.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.PW PX.RP
namespace QAGauge

def beforeDepth (k : ℕ) : ℕ :=
  QULk.dK 0 (QULd.pF 4000) (QUGSep.gk QPConstEx.parT) QULq.gdB k + 617 * QPConstEx.aT (k + 1)

def afterDepth (k : ℕ) : ℕ :=
  QULk.dKm 0 (QULd.pF 4000) (QUGSep.gk QPConstEx.parT) QULq.gdB k + 762 * QPConstEx.aT (k + 1)

def beforeZone (L : ℕ) (e : CD.Key) (k : ℕ) := QULd.inner L (QPT2Cat.Qu e) (beforeDepth k)
def afterZone (L : ℕ) (e : CD.Key) (k : ℕ) := QULd.inner L (QPT2Cat.Qu e) (afterDepth k)

theorem pass_depth (k : ℕ) : beforeDepth k + 617 * QPConstEx.aT (k+1) ≤ afterDepth k := by
  have h := QULk.dK_le_dKg 0 (QULd.pF 4000) (QUGSep.gk QPConstEx.parT) QULq.gdB k
  unfold beforeDepth afterDepth QULk.dKm
  change _ ≤ QULk.dKg 0 (QULd.pF 4000) (QUGSep.gk QPConstEx.parT) QULq.gdB k + 4000 * QPConstEx.aT (k+1) +
    762 * QPConstEx.aT (k+1)
  omega

theorem step_depth (k : ℕ) : afterDepth k + 2 * QUGSep.gk QPConstEx.parT k ≤ beforeDepth (k+1) := by
  unfold beforeDepth afterDepth
  rw [QULk.dK_succ]
  have h := (QPConstEx.aT_ratio_nat (k+1)).1
  omega

variable {L : ℕ}

theorem after_reach (e : CD.Key) (c : QPT2Cat.T2Class) (ω : Disorder) (j k : ℕ) :
    ∀ x ∈ afterZone L e k, ∀ y : Fin L, y.val ≤ x.val + 762 * QPConstEx.aT (k + 1) →
      x.val ≤ y.val + 762 * QPConstEx.aT (k + 1) →
      y ∈ QULt.KmT2 0 (QULd.pF 4000) (QUGSep.gk QPConstEx.parT) QULq.gdB L ω j e c k :=
  QULd.pass_inner (QPT2Cat.Qu e) _ _

theorem pass_margin (e : CD.Key) (k : ℕ) {Y : GState L}
    (hc : ∀ c, ∀ x ∈ Y.st.part.cell c, ∀ y ∈ Y.st.part.cell c,
      y.val ≤ x.val + QUGSep.gk QPConstEx.parT k)
    (hd : QLPass.AllDiam (617 * QPConstEx.aT (k+1)) Y) :
    PassMargin (beforeZone L e k) (afterZone L e k) Y.st := by
  have hbox : ∀ x ∈ afterZone L e k, ∀ y : Fin L, y.val ≤ x.val + 617 * QPConstEx.aT (k+1) →
      x.val ≤ y.val + 617 * QPConstEx.aT (k+1) → y ∈ beforeZone L e k :=
    fun x hx => QULd.pass_inner (QPT2Cat.Qu e) _ _ x (QULd.inner_anti (pass_depth k) hx)
  refine ⟨QULd.inner_anti (le_trans (Nat.le_add_right _ _) (pass_depth k)),?_,?_⟩
  · intro c hh y hy
    obtain ⟨x,hx,hv⟩ := Finset.not_disjoint_iff.1 hh
    rw [QULd.gk_parT] at hc
    have h1 := hc c x hx y hy
    have h2 := hc c y hy x hx
    exact hbox x hv y (by omega) (by omega)
  · intro i hh y hy
    obtain ⟨x,hx,hv⟩ := Finset.not_disjoint_iff.1 hh
    have hx' : x ∈ I1RLDefs.aSupp Y i := Finset.mem_union_left _ hx
    have hy' : y ∈ I1RLDefs.aSupp Y i := Finset.mem_union_left _ hy
    exact hbox x hv y (hd i x hx' y hy') (hd i y hy' x hx')

theorem zone_step (e : CD.Key) (k : ℕ) {bs : List QUO2aRun.Trip}
    (hl : ∀ τ : I1OpStep.TIx L bs, (I1VCompose.tS τ).len ≤ QUGSep.gk QPConstEx.parT k) :
    beforeZone L e (k+1) ⊆ QUSv.zoneStep (afterZone L e k) bs := by
  refine QUSv.box_sub_zoneStep (QULd.inner_anti (le_trans (Nat.le_add_right _ _) (step_depth k))) ?_ hl
  intro x hx
  exact QULd.margin_inner (QPT2Cat.Qu e) _ _ x (QULd.inner_anti (step_depth k) hx)

theorem window_before {F : QPRun.RuleFam} {γ : ℝ} {ω : Disorder} {j : ℕ}
    {i : (QPT2Cover.St F γ ω L j).ord.idx} {r : QPT2Cat.KRow} (hr : QPRLT2.RowOK F γ L ω j i r)
    (hd : beforeDepth r.t ≤ reach F.bp (F.P γ) (j + 1) + 1) :
    QPRLV2Row.winSites L r.I ⊆ beforeZone L (QPT2Cover.key F γ ω L j i) r.t := by
  intro x hx
  have hwin := (Finset.mem_filter.1 hx).2
  have hk : (QPT2Cover.St F γ ω L j).k = 1 + j := runStW_clock _ _ _ _ _ _ j
  refine QULd.ctx_inner (s := 0) (QULd.icc_boxG_sub_Qu L ω j i) ?_ ?_ ?_
  · rw [hk, Nat.add_comm 1 j, QULd.reach_Pr]
    omega
  · have := hr.2.1
    omega
  · have := hr.2.2
    omega

end QAGauge
