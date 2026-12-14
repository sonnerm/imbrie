import imbrie.QAEncoderDirectPost
import imbrie.QAEncoderDirectDomain
import imbrie.QAEncoderDirectCover
import imbrie.QAAlignedFloors
import imbrie.QPConstExGeom

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS QPConstEx
namespace QAAligned

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {ω : Disorder} {N j : ℕ} {e : CD.Key} {c : QPT2Cat.T2Class} {r : QPT2Cat.KRow}
  {x y : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar
local notation "ρ" => QPFRow.rowII T₀ F₀ γ L e c r
local notation "Z" => QRD7.ZAG ρ x j
local notation "K" => inner L e (j+1)
local notation "U" => QAGauge.postBox L e j

omit [QRPC.Adm Crec] in
theorem widths (hγ : (F₀).InRange γ) (hω : AJGood.UnitBox ω)
    (hc : QPRLT2.LocData F₀ γ L ω N e c)
    {q : QUO2aRun.Trip} (hq : q ∈ I1OpRun.birthsAt c.hist j) :
    q.2.2.len ≤ 216 * aT (j+1) := by
  rw [hc.1] at hq
  obtain ⟨b,hb,rfl,rfl⟩ := I1TAdm.mem_birthsAt.1 hq
  exact (birth_bound hγ hω hb).2

theorem near_inner {q : QUO2aRun.Trip} (hh : ¬ Disjoint (clip L q.2.2) K)
    (h : q.2.2.len ≤ 216 * aT (j+1)) :
    clip L q.2.2 ⊆ QULd.inner L (QPT2Cat.Qu e)
      (QULk.dKm 0 (QULd.pF 4000) (QUGSep.gk parT) QULq.gdB j + 512 * aT (j+1)) := by
  obtain ⟨s,hq,hs⟩ := Finset.not_disjoint_iff.mp hh
  have h₀ := next_after e j hs
  have h₁ := (QULk.card_clip_le (L := L) q.2.2).trans h
  intro t ht
  have h₂ := LR.span_le_card (QULk.clip_interval _) hq ht
  have h₃ := LR.span_le_card (QULk.clip_interval _) ht hq
  exact QULd.inner_nbhd (m := 216 * aT (j+1))
    (QULd.inner_anti (show _ ≤ QAGauge.afterDepth j by unfold QAGauge.afterDepth; omega) h₀)
    (by omega) (by omega)

theorem low_diameter {p : Params} {Y : GState L} {R : PP.Reg}
    (h : AtPass p Y R j) (hs : p.s = 3) (ha : p.a = aT) :
    QPD5.LowDiam p Y (512 * aT (j+1)) := by
  intro q hq _ t ht t' ht'
  change _ < p.a (Y.st.k + 1) at hq
  rw [h.clock,ha,show j+1+1 = j+2 from rfl,aT_succ_succ] at hq
  have hb := h.roster.st.pendBk q
  have hc := QCHull.base_card_le h.roster.p3 h.pending q
  rw [hs] at hc
  obtain ⟨I,_,hi,hsize⟩ := QCHull.hull_booking h.wf h.coh hb
  change (I.len : ℝ) ≤ 4 / 3 *
    (((Y.st.pend.entry q).base.card : ℝ) + 216 * (aT (j+1):ℝ) / (17/10)) at hsize
  have hd : (Y.st.pend.entry q).base.card ≤ 60 * aT (j+1) := by omega
  have hd' : ((Y.st.pend.entry q).base.card : ℝ) ≤ 60 * (aT (j+1):ℝ) := by exact_mod_cast hd
  have hi' : (I.len : ℝ) ≤ 512 * (aT (j+1):ℝ) := by linarith [Nat.cast_nonneg (aT (j+1)) (α := ℝ)]
  have hs' : I.len ≤ 512 * aT (j+1) := by exact_mod_cast hi'
  have hlen := (Finset.card_le_card hi).trans ((QULk.card_clip_le _).trans hs')
  have := LR.span_le_card (Y.st.part.phys_interval hb) ht' ht
  omega

omit [QRPC.Adm Crec] in
theorem low_inside (hγ : (F₀).InRange γ) (hω : AJGood.UnitBox ω)
    (hc : QPRLT2.LocData F₀ γ L ω N e c) (hR : QFInrRegDef.RowRegII ρ x r.t) (hj : j < r.t) :
    QUDom.LowPendIn (QPFRow.W ρ x).P Z (picks L e c.hist j) U := by
  have hp := at_pass hγ hω hc hR hj
  refine QPD5.lowPendIn_of_diam ⟨hp.roster.p2,hp.bb⟩ (low_diameter hp rfl rfl) ?_
  intro b hb
  obtain ⟨hb',hh⟩ := List.mem_filter.1 hb
  exact near_inner (of_decide_eq_true hh) (widths hγ hω hc hb')

end QAAligned
