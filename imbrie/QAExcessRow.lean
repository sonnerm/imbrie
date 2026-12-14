import imbrie.QAExcessRun
import imbrie.QARoster
import imbrie.QAChoose
import imbrie.QACentered
import imbrie.QFEtAuditR6

/-! # The hypotheses of the excess induction at a free physical row -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.RS QARoster QAChoose

namespace QAExcess
variable {L : ℕ}

def regB (T : QUNv.TwoRun L) (j : ℕ) : PP.Reg :=
  I1OpStep.cc (I1OpStep.commitBs (cfg T.W'.par (T.rB j).Y.st.k) (T.rB j).F (T.bs j))

theorem reg_eq {T : QUNv.TwoRun L} {N j : ℕ} (ok : T.OK N)
    (h0 : Nonempty (I1RLDefs.LocIso (QUNear.UL L) (T.rA 0).Y (T.rB 0).Y)) (hj : j ≤ N) :
    regB T j = T.reg j := by
  obtain ⟨E0⟩ := h0
  obtain ⟨E, _, hf⟩ := QUNv.TwoRun.run_inv ok (fun _ {_ _} _ => True) (fun _ {_ _} _ => True)
    E0 trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) j hj
  unfold regB
  rw [T.hpar, E.k_eq, hf]

section Ordered
variable (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : QPRLK.RowKey'')
    (x : QPT1Price.coords e → ℝ)

theorem physical (hD : F.D L = QPDFull.Dfull L)
    (h : QUGCdRun.LocRunHyp F par' γ L e r.1 (F.D L) x)
    {k : ℕ} (hk : k < QPT1Price.jOf F.par e) (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)) :
    Ordered (QUCore.gC F par' γ L e r.1 (QUO2aRun.ownAt F γ L e x) (fun _ _ => false) x k)
      τ (clip L (I1OpStep.tB τ)) := by
  have hl := (QPD7.own_supp_loc F par' γ L e r x h hk).2.2.1
  have hs := QRRA.own_sep_loc F par' γ L e r x h hk
  have hh := QFEtOff.hermZ F par' γ L e r.1 (QUO2aRun.ownAt F γ L e x) (fun _ _ => false) x k
  exact ⟨(QACentered.actual F par' γ e r τ x hD h hk).1,
    QRRA.ftab_canon (F.Pr γ (QPRLT1.ofBox e x)) (QUP3.ZAy F par' γ L e r x k)
      (QPD7.Rj F par' γ L e r x k) (QUP3.bsj r k) (F.D L) hD hh hl hs τ⟩

end Ordered

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {x y : QPT1Price.coords e → ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "T₀" => pair F₀ p₀ γ L e (Prod.fst r) x y
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e

theorem ok_of_domain (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (hx : x ∈ D₀) (hy : y ∈ D₀) :
    (T₀).OK J₀ := by
  have hr' := hr.mono (QPD4.rowBaseC_sub _ _ _ _ _ _ _)
  have h := QUDRFin.legal_F3g P QUConst.qStar hγ
  exact pair_ok _ _ _ _ _ _ _ _ (QRS5P.rowReg h hr' hx.1) (QRS5P.rowReg h hr' hy.1)

theorem conditions (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (hx : x ∈ D₀) (hy : y ∈ D₀)
    {d : Fin L} (hd : Clear (QPRLT1.decH r.1.1) J₀ d) : Conditions T₀ d J₀ := by
  have ok := ok_of_domain hγ hr hx hy
  have hi : Nonempty (I1RLDefs.LocIso (QUNear.UL L) ((T₀).rA 0).Y ((T₀).rB 0).Y) :=
    QRS4C.frzTwo_start F₀ p₀ γ L e r.1 (fun _ _ => false) (fun _ => 1) x y
  have hl := QFEtAuditR6.locRun_dStar hs hγ hr
  refine ⟨fun _ _ => rfl, fun j hj τ hm => hd j hj ⟨τ, hm⟩,
    fun j hj τ => physical F₀ p₀ γ L e r x rfl (hl x hx) hj τ, ?_⟩
  intro j hj τ
  rw [← reg_eq ok hi hj.le]
  exact physical F₀ p₀ γ L e r y rfl (hl y hy) hj τ

end QAExcess
