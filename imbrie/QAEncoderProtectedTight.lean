import imbrie.QAEncoderProtectedFrameRead
import imbrie.QAEncoderProtectedShift

/-! # Exact atom bookings along the own and shifted runs -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r

variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}
local notation "TG" => shifted F₀ p₀ γ L e n r x y

def BookedTabs (Y : GState L) : Prop :=
  ∀ i, (Y.st.atom i).IsTable → ∃ c, (Y.st.atom i).book = {c}

theorem tabs_start (p : Params) (a : Birth.Stage.Numerics) (μ : ℤ → Bool)
    (ω : Disorder) (plus : Config L) : BookedTabs (FC.fstartY p a μ ω 0 L plus) := by
  rintro (i|i) ⟨K,t,h⟩
  · change AtomKind.bare _ = _ at h
    cases h
  · change AtomKind.pos _ _ _ _ = _ at h
    cases h

theorem BookedTabs.pass {Y : GState L} (h : BookedTabs Y) (p : Params)
    (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop) : BookedTabs (FC.cpassC p Y π lng) := by
  rintro (i|i) ht
  · exact h i ht
  · obtain ⟨K,t,hk⟩ := ht
    change AtomKind.pos _ _ _ _ = _ at hk
    cases hk

theorem BookedTabs.step {Z : GState L} (h : BookedTabs Z) {p : Params} {R : PP.Reg}
    {bs : List QUO2aRun.Trip} {t : Fin bs.length → Matrix.unitaryGroup (Config L) ℂ}
    (hco : I1VCompose.Coarsen Z R) (cn : I1OpStep.TIx L bs → Bool) :
    BookedTabs (QUO2aRun.outR (QUO2aRun.stepDataT p Z R bs t) cn) := by
  let g := QUO2aRun.stepDataT p Z R bs t
  rintro (i|ν) ht
  · obtain ⟨a,ha⟩ := h i.1 ht
    obtain ⟨b,hb⟩ := hco a
    refine ⟨b,?_⟩
    change Z.st.part.rebook (I1OpStep.sPart L R) (Z.st.atom i.1).book = {b}
    rw [ha]
    exact Z.st.part.rebook_eq_singleton (Finset.singleton_nonempty a)
      (by rw [PX.Partition.phys_singleton]; exact hb)
  · exact ⟨g.tCell ν,QRS5.outR_atom_inr_book _ _ _⟩

theorem tight_tabs {T : QUNv.TwoRun L} {N : ℕ}
    (h0 : QAGauge.Tight T.Y0) (hb : BookedTabs T.Y0)
    (hc : ∀ k < N, I1VCompose.Coarsen (T.zA k) (T.reg k)) (hj : j ≤ N) :
    QAGauge.Tight (T.rA j).Y ∧ BookedTabs (T.rA j).Y := by
  induction j with
  | zero => exact ⟨h0,hb⟩
  | succ j ih =>
    obtain ⟨ht,h⟩ := ih (Nat.le_of_succ_le hj)
    let Z := T.zA j
    let g := QUO2aRun.stepDataT T.W.P Z (T.reg j) (T.bs j) (T.tA j)
    have hp : QAGauge.Tight Z := ht.pass _ _ _
    have hb' : BookedTabs Z := h.pass _ _ _
    exact ⟨hp.step g (T.cnj j) (hc _ hj),
      hb'.step (p := T.W.P) (t := T.tA j) (hc _ hj) (T.cnj j)⟩

theorem own_access (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (hx : x ∈ D₀) (hj : j < J₀) :
    Access (QUP3.runAy F₀ p₀ γ L e r x j).Y (617 * QPConstEx.aT (j+1)) := by
  have hl := QFEtAuditR6.locRun_dStar hs hγ hr x hx
  have hh := (QUGCdRun.h1_wRunC (par := p₀) (W := QPT1Def.WT F₀ p₀ γ (QPRLT1.ofBox e x)) (D := (F₀).D L)
    (ω := QPRLT1.ofBox e x) (o := 0) (F0 := I1Geom.reg0) (H := QPRLT1.decH r.1.1) hl.start rfl
    J₀ hl.clock j hj.le).1
  have ht : QAGauge.Tight (QUP3.runAy F₀ p₀ γ L e r x j).Y ∧ BookedTabs (QUP3.runAy F₀ p₀ γ L e r x j).Y :=
    tight_tabs (T := QARoster.pair F₀ p₀ γ L e r.1 x x) (QAGauge.Tight.start _ _ _ _ _ _) (tabs_start _ _ _ _ _)
      (fun _ hk => (clock hs hγ hr hx hk).coarsen) hj.le

  refine ⟨?_,?_,?_,?_,?_,ht.1,ht.2,?_⟩
  all_goals rw [show QUP3.runAy F₀ p₀ γ L e r x j = QPRLT1.runL F₀ p₀ γ L e r.1 x j from
    QUO2aRun.runR_own F₀ p₀ γ L e r.1 x j]
  · exact fun i => (hh.1.s.ord i).1
  · exact fun q => (hh.1.s.pend q).1
  · exact QUDRSupp.atomSupp_of hh.1.s hh.2
  · exact hh.1.s.diag
  · exact ⟨fun i s u h _ => hh.1.s.j5o i s u h,fun i s q h _ => hh.1.s.j5p i s q h⟩
  · exact row_diam hγ hr x j

theorem both_access (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hj : j < J₀) :
    Access ((TG).rA j).Y (617 * QPConstEx.aT (j+1)) ∧ Access ((TG).rB j).Y (617 * QPConstEx.aT (j+1)) := by
  obtain ⟨Ψ,hΨ⟩ := gauges hs hγ hr hx hy hj
  exact ⟨own_access hs hγ hr hx hj,(own_access hs hγ hr hy hj).shift hΨ.2.1 hΨ.1.1⟩

end Prices
end QAProtected
