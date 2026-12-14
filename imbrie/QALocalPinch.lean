import imbrie.QALocalRegion

/-! # Inside the pass interval, diagonal promotion is the fixed pinching operation -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAProtected.Local
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ} {x y : QPT1Price.coords e → ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "T₀" => QARoster.pair F₀ p₀ γ L e (Prod.fst r) x y
local notation "V₀" => windows Crec P L e

def Pinched (par : I1FRun.Params) (P : PX.Params) (X : I1WRun.WSt L) (V : Finset (Fin L)) : Prop :=
  ∀ i, X.Y.st.part.phys (X.Y.st.ord.entry i).book ⊆ V →
    (I1WTRun.compPrimT par P X.F X.gt X.Y.st).gd i = PX.pinch (X.Y.st.ord.entry i).op

theorem pinch (hγ : (F₀).InRange γ) (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hk : k < J₀) :
    Pinched p₀ ((F₀).Pr γ (QPRLT1.ofBox e x)) (QPRLT1.runL F₀ p₀ γ L e r.1 x k) (V₀ k) := by
  obtain ⟨ω,j,hW,_,hL⟩ := QFTyIDr.wit_of_rowBaseC hr
  have hj : J₀ = j := QPT1Price.jOf_eq hW.2.2.2.2.1
  subst j
  have ht := QFTyIPC.testsLt_of_testsIn hx.1.1.2.2 k
  have hL' := QUDRFin.legal_F3g P QUConst.qStar hγ
  have h := QUZi.rowIn_F3B_witg P QUConst.qStar hγ hW hL (cp := 833) (r0 := 0)
    le_rfl (by decide) (by decide)
  have hf := QUZi.zc_run_loc hL' hW (I1HistAdm.ofReg_mono _) hL ((F₀).D L) x
    _ _ _ _ _ h.fam (N := k) (Nat.le_succ_of_le hk.le)
    (fun j hj => QFTyIZone.clockOpen_testsLt hL' hW h (ht.mono hj.le)
      (Nat.lt_succ_of_lt (hj.trans hk)))
  have hZ := hf.1 k le_rfl
  have hreg := QUZi.regF_loc hW ((F₀).D L) x (Nat.lt_succ_of_lt hk)
  have hop := QFTyIZone.clockOpen_testsLt hL' hW h ht (Nat.lt_succ_of_lt hk)
  rw [window_step hk]
  intro i hi
  exact QUZ.gd_in p₀ _ hZ hreg (i := i)
    (hi.trans (QULk.KmT_sub_KT _ _ _ _ _ _ _ k)) (hop.gate i hi)

theorem pinchA (hγ : (F₀).InRange γ) (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hk : k < J₀) :
    Pinched (T₀).par (T₀).W.P ((T₀).rA k) (V₀ k) := by
  rw [own]
  exact pinch hγ hr hx hk

theorem pinchB (hγ : (F₀).InRange γ) (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hy : y ∈ D₀) (hk : k < J₀) :
    Pinched (T₀).par' (T₀).W'.P ((T₀).rB k) (V₀ k) := by
  have he : (T₀).rB k = QPRLT1.runL F₀ p₀ γ L e r.1 y k := QUO2aRun.runR_own F₀ p₀ γ L e r.1 y k
  rw [he]
  exact pinch hγ hr hy hk

end QAProtected.Local
