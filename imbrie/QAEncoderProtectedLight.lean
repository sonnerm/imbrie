import imbrie.QAEncoderProtectedExposed
import imbrie.QAEncoderProtectedFreeze

/-! # The contribution of all low records is zero on a tested later birth

The second sample is reindexed only at grades below the starting scale.
A phase may act anywhere inside the initial buffer and any previous guard.
This allows arbitrary phase choices on all rotating blocks. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel

namespace QAProtected

section
variable {L i j : ℕ} {D : Finset (Fin L) → Prop}
    {T : QUNv.TwoRun L} {K : Finset (Fin L)} {Φ : QPGauge.Phase (Config L)}
    {E : I1RLDefs.LocIso (QUNear.UL L) (T.zA j) (T.zB j)} {f : Reorder (T.zB j)}

theorem light (h : Transport (QPConstEx.aT i) D E f (changeFrame T i j))
    (hf : FrameFix T i j K) (hu : Unmoved T i j K)
    (ha : ∀ q, ((T.zA j).ori q).I.Nonempty) (hb : ∀ q, ((T.zB j).ori q).I.Nonempty)
    {q : (T.zA j).st.pend.idx}
    (hl : ((T.zA j).st.pend.entry q).grade < QPConstEx.aT i)
    (hk : (T.zA j).st.part.phys ((T.zA j).st.pend.entry q).base ⊆ K)
    (hd : D ((T.zA j).st.part.phys ((T.zA j).st.pend.entry q).base))
    {V : Finset (Fin L)} (hs : MFI.SupportedOn (prior T i j ∪ V) (Φ.U : Op L))
    (hv : Disjoint V ((T.zA j).st.part.phys ((T.zA j).st.pend.entry q).base)) :
    QPGauge.cj Φ.U ((T.zB j).st.pend.entry (f.perm (QUNear.epU E ha hb q))).op =
      ((T.zA j).st.pend.entry q).op := by
  have he : ((T.zB j).st.pend.entry (f.perm (QUNear.epU E ha hb q))).op =
      ((T.zA j).st.pend.entry q).op :=
    (h.2 ⟨q,Finset.subset_univ _,ha q⟩ hl hd).trans (hf q hl hk)
  obtain ⟨U,hb',hdis,hop⟩ := hu q hl hk
  rw [he]
  exact QCIso.conj_fix _ (BoundedMBL.commute_supported_disjoint hs hop
    (Finset.disjoint_union_left.mpr ⟨hdis,hv.mono_right hb'⟩))

end

def insideBuffer {L : ℕ} (B : PP.Iv) (k : ℕ) :=
  (leftSide L B k ∪ rightSide L B k)ᶜ

theorem Side.outside {L k : ℕ} {B : PP.Iv} {K : Finset (Fin L)}
    (h : Side B k K) : Disjoint (insideBuffer (L := L) B k) K := by
  refine Finset.disjoint_left.mpr fun z hz hz' => Finset.mem_compl.mp hz ?_
  exact Finset.mem_union.mpr (h.imp (· hz') (· hz'))


variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "H₀" => QPRLT1.decH (Prod.fst (Prod.fst r))
variable {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)}
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r


variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}
local notation "T₀" => QARoster.pair F₀ p₀ γ L e (Prod.fst r) x y


theorem no_light_price (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (hx : x ∈ D₀) (hy : y ∈ D₀)
    (h : QAChoose.Selected J₀ r k τ) (hj : k+1 ≤ j) (hJ : j < J₀) (ok : (T₀).OK J₀)
    {E : I1RLDefs.LocIso (QUNear.UL L) ((T₀).zA j) ((T₀).zB j)} {f : Reorder ((T₀).zB j)}
    (hf : Transport (QPConstEx.aT (k+1)) (Side (I1OpStep.tB τ) k) E f (changeFrame T₀ (k+1) j))
    {ν : I1OpStep.TIx L (I1OpRun.birthsAt H₀ j)} (ht : QUO2a.Tst F₀ γ L e r.1 (j,(I1OpRun.birthsAt H₀ j).get ν.1))
    {Φ : QPGauge.Phase (Config L)}
    (hp : MFI.SupportedOn (prior T₀ (k+1) j ∪ insideBuffer (I1OpStep.tB τ) k) (Φ.U : Op L))
    {q : ((T₀).zA j).st.pend.idx} (hq : q ∈ QFEcFrz.stockC (T₀).W.P ((T₀).zA j) ((T₀).reg j)
      ((T₀).bs j) ((T₀).tA j) ν)
    (hl : (((T₀).zA j).st.pend.entry q).grade < QPConstEx.aT (k+1)) :
    QPGauge.cj Φ.U (((T₀).zB j).st.pend.entry
      (f.perm (QUNear.epU E (ok.nePA j hJ) (ok.nePB j hJ) q))).op =
        (((T₀).zA j).st.pend.entry q).op := by
  have hd := exposed_later hs hγ hr hx h hj hJ ν q (y := y) hq
  have hb := stock_inside (T := T₀) (inside_here hs hγ hr hx hJ)
    (QAExcess.pair_finite (QUDRFin.legal_F3g P QUConst.qStar hγ) x y j) hq
  have hg : (I1OpStep.tB ν).Sub (I1VCompose.tS ν) :=
    PX.FH.LAdm.BS (register hγ hr) _
      (rec_mem (show QFEtM4.qOf r ν ∈ I1OpRun.birthsAt H₀ j from List.get_mem _ _))
  exact light hf (fixed_at_test (τ := ν) hs hγ hr hx hy hj ht)
    (unmoved_at_test (τ := ν) hs hγ hr hx hy hj ht)
    (ok.nePA j hJ) (ok.nePB j hJ) hl (hb.trans (PX.RS.clip_mono hg)) hd hp hd.outside

end QAProtected
