import imbrie.QAEncoderProtectedExact
import imbrie.QAEncoderProtectedRotors
import imbrie.QAEncoderProtectedShift
import imbrie.QALocalKStock

/-! # Before the pass, reserve the gate margin of the next tested guard -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.RS

namespace QAProtected

namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r

variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}

local notation "V₀" => Local.windows Crec P L e
local notation "TG" => shifted F₀ p₀ γ L e n r x y
local notation "Z₀" => QULk.KgT 0 (QULd.pF 833) (QUGSep.gk QPConstEx.parT) QULq.gdB L e J₀
local notation "KT₀" => QULk.KT 0 (QULd.pF 833) (QUGSep.gk QPConstEx.parT) QULq.gdB L e J₀


omit [QRPC.Adm Crec] in
theorem zone_next (hj : j < J₀) : Z₀ (j+1) ⊆ V₀ j := by
  rw [Local.window_step hj]
  exact (QULk.KgT_sub_KT _ _ _ _ _ _ _ _).trans (QULk.KT_succ_sub_KmT _ _ _ _ _ _ _ _)

omit [QRPC.Adm Crec] in
theorem zone_current (hj : j < J₀) : V₀ j ⊆ Z₀ j := by
  rw [Local.window_step hj]
  exact QULk.KmT_sub_KgT _ _ _ _ _ _ _ _

omit [QRPC.Adm Crec] in
theorem zone_guard (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hj : j < J₀) {ν : I1OpStep.TIx L (QUP3.bsj r j)}
    (hh : (clip L (I1VCompose.tS ν) ∩ Z₀ (j+1)).Nonempty) :
    clip L (I1VCompose.tS ν) ⊆ V₀ j := by
  rw [Local.window_step hj]
  obtain ⟨ω,j₀,hW,_,_⟩ := QFTyIDr.wit_of_rowBaseC hr
  have h := QUZi.glen_loc hW j ν
  obtain ⟨z,hz⟩ := hh
  obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hz
  have h3 : z ∈ KT₀ (j+1) := QULk.KgT_sub_KT _ _ _ _ _ _ _ _ h2
  by_contra hn
  exact (Finset.disjoint_left.mp (QUSv.guard_off_of_margin
    (QULk.margin 0 (QULd.pF 833) (QUGSep.gk QPConstEx.parT) QULq.gdB L e J₀ j) h hn)) h1 h3

theorem zone_test (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hj : j < J₀) (ν : I1OpStep.TIx L (QUP3.bsj r j))
    (hh : (clip L (I1VCompose.tS ν) ∩ Z₀ (j+1)).Nonempty) :
    QUO2a.Tst F₀ γ L e r.1 (j,(QUP3.bsj r j).get ν.1) := by
  refine ⟨List.get_mem _ _,hj,?_⟩
  obtain ⟨z,hz⟩ := hh
  obtain ⟨hz,hv⟩ := Finset.mem_inter.mp hz
  have hr' : QPGeoFz.padK F₀ γ j + 216 * QPConstEx.aT (j+1) ≤ QULq.gdB (j+1) := by
    have h := QULq.gd_le_gdB P QUConst.qStar γ j
    rw [show (QXFinal3.F3 P QUConst.qStar).par = QPConstEx.parT from rfl, QULd.gk_parT] at h
    exact h
  have hz' : z ∈ QULd.inner L (QPT1Def.resBox e) (QPGeoFz.padK F₀ γ j + 216 * QPConstEx.aT (j+1)) :=
    QULd.inner_anti (hr'.trans (QULk.gd_le_dKg _ _ _ _ _)) hv
  have hw := guard_width (register hγ hr) ν
  rw [QPPiv9b.len_eq] at hw
  refine QULfGate.box_sub (r := QPGeoFz.padK F₀ γ j) hz fun y hy hy' h => ?_
  let u : Fin L := ⟨y.toNat,by omega⟩
  have he : (u.val : ℤ) = y := Int.toNat_of_nonneg hy
  change |y - (z.val : ℤ)| ≤ (QPGeoFz.padK F₀ γ j : ℤ) + ((I1VCompose.tS ν).hi - (I1VCompose.tS ν).lo) at h
  rw [abs_le] at h
  rw [← he]
  exact QULd.mem_inner.mp hz' u (by omega) (by omega)

theorem zone_watch (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hj : j < J₀) :
    Watch TG (j+1) j (Z₀ (j+1)) := by
  have hw := watch_here hs hγ hr hx hy (Nat.le_refl j) hj (zone_test hγ hr hj)
  refine ⟨hw.iso,?_,hw.supp,hw.rotA,?_⟩
  · change QPConstEx.aT (j+1) ≤ ((F₀).Pr γ (QPRLT1.ofBox e x)).b
      (QUO2aRun.runR F₀ p₀ γ L e r.1 (QUO2aRun.ownAt F₀ γ L e x) (fun _ _ => false) x j).Y.st.k
    rw [QUO2aRun.runR_own]
    have hk : (QPRLT1.runL F₀ p₀ γ L e r.1 x j).Y.st.k = j+1 :=
      QUGCdPair.runLD_k (F := F₀) (r := r.1) (par' := p₀) (γ := γ) _ x j
    rw [hk]
    exact QPConstEx.aT_strictMono.monotone (Nat.le_succ _)
  · intro ν
    obtain ⟨Ψ,hΨ⟩ := gauges hs hγ hr hx hy hj
    have hc := QPD7.clockLoc_of_own F₀ p₀ γ L e r y _ x j
      (clock hs hγ hr hx hj) (clock hs hγ hr hy hj)
    have ht := (guard_data rfl hc hΨ ν).2.1
    have he : (I1OpStep.sPart L (QPD7.Rj F₀ p₀ γ L e r y j)).cell
        (I1OpStep.sCell (QPD7.Rj F₀ p₀ γ L e r y j) (QUP3.bsj r j) ν) = clip L (I1VCompose.tS ν) :=
      (Local.region (y := x) hs hγ hr hy).cell j hj ν
    rw [he] at ht
    exact ht

theorem zone_assigned (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hj : j < J₀) :
    QAGauge.AssignedIn (TG).W.P ((TG).zA j) ((TG).reg j) ((TG).bs j) ((TG).tA j) ((TG).cnj j)
      (Z₀ (j+1)) (V₀ j) := by
  intro ν hν
  have hw := (Local.table_zone hs hγ hr hx y hj ν).symm.subset.trans (hν.trans (zone_next hj))
  have ha := Local.table_inside hγ hr x y hj ν hw
  exact ⟨fun i hi => (ha.atom i hi).trans hw,fun q hq =>
    ⟨(ha.pend q hq).1.trans hw,(ha.pend q hq).2⟩⟩

end Prices
end QAProtected

