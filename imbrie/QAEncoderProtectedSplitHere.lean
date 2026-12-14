import imbrie.QAEncoderProtectedFrameRead
import imbrie.QAEncoderProtectedShift
import imbrie.QAGaugeWindowSplit

/-! # Both split operators agree on every matrix supported on a matched booking -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r

variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}
local notation "V₀" => Local.windows Crec P L e
local notation "TG" => shifted F₀ p₀ γ L e n r x y

section Local
variable {Ψ : QPGauge.Phase (Config L)} {Q : PX.Partition L}

theorem inv_factors (h : QPGauge.Factorised Q Ψ) : QPGauge.Factorised Q Ψ.inv := by
  obtain ⟨f,hf,hg,hp⟩ := h
  refine ⟨fun c x => star (f c x),fun c x y hh => congrArg star (hf c x y hh),
    fun c x => by rw [norm_star,hg],?_⟩
  intro x
  change star (Ψ.φ x) = _
  rw [hp]
  simp only [star_prod]

def SplitsOn (par : I1FRun.Params) (a : I1WRun.WSt L) (V : Finset (Fin L)) : Prop :=
  ∀ i, a.Y.st.part.phys (a.Y.st.ord.entry i).book ⊆ V →
    ∀ M : Op L, MFI.SupportedOn (a.Y.st.part.phys (a.Y.st.ord.entry i).book) M →
      I1WTRun.splitT par a.Y.st a.F a.gt M = PX.pinch M

theorem SplitsOn.lift {par : I1FRun.Params} {a g : I1WRun.WSt L} {V : Finset (Fin L)}
    (hp : SplitsOn par a V) (h : QPD7.GRelF Ψ a g) : SplitsOn par g V := by
  obtain ⟨⟨⟨gs,U,hY,hS⟩,hF,hgt⟩,hf,-⟩ := h
  obtain ⟨Y,F,gt⟩ := g
  simp only at hY hF hgt
  subst Y F gt
  intro i hi M hM
  have hs := booked_support (inv_factors hf) (a.Y.st.ord.entry i).book hM
  have ht := QUP3.splitT_m Ψ (m := QPGauge.cj Ψ.U) (fun _ => rfl) a.Y gs U par a.F a.gt hS
    (QPGauge.cj Ψ.inv.U M)
  have hi' : Ψ.inv.U = star Ψ.U := Subtype.ext (QPGauge.Phase.inv_U Ψ)
  have he : QPGauge.cj Ψ.U (QPGauge.cj Ψ.inv.U M) = M := by
    rw [hi']
    simpa only [star_star] using QPGauge.cj_star_cj (star Ψ.U) M
  rw [he,hp i hi _ hs,QPGauge.pinch_cj,QPGauge.cj_of_isDiag _ (PX.WeakB.pinch_isDiag _)] at ht
  exact ht

theorem split_zero {T : QUNv.TwoRun L} {V : Finset (Fin L)} {d : ℕ}
    (h : Access (T.rA j).Y d) (ha : SplitsOn T.par (T.rA j) V)
    (hb : SplitsOn T.par' (T.rB j) V)
    (E : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y)
    {κ : Type} (ε u : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) :
    QAGauge.splitFees T j V 0 ε u S φ dv := by
  intro i _ hi
  have he := E.eo_book ⟨i,Finset.subset_univ _⟩
  have hk : (T.rA j).Y.st.part.phys ((T.rA j).Y.st.ord.entry i).book ⊆ V :=
    fun _ h => hi (Finset.mem_insert_of_mem h)
  have h₁ := ha i hk _ (h.ord i)
  have h₂ := hb (E.eo ⟨i,Finset.subset_univ _⟩).1 (he.subset.trans hk)
    ((T.rA j).Y.st.ord.entry i).op (by rw [he]; exact h.ord i)
  unfold QFEcSplit.splitPar
  rw [h₁,h₂,sub_self,norm_zero]
  simp only [QAGauge.pay,QPS2.env,zero_mul,Finset.sum_const_zero,le_refl]

end Local


theorem own_split (hγ : (F₀).InRange γ) (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hk : k < J₀) :
    SplitsOn p₀ (QPRLT1.runL F₀ p₀ γ L e r.1 x k) (V₀ k) := by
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
  rw [Local.window_step hk]
  intro i hi M hM
  exact QUZ.splitT_localZ p₀ hZ hreg _
    (hi.trans (QULk.KmT_sub_KT _ _ _ _ _ _ _ k)) hM (hop.gate i hi)

theorem both_split (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hj : j < J₀) :
    SplitsOn (TG).par ((TG).rA j) (V₀ j) ∧ SplitsOn (TG).par' ((TG).rB j) (V₀ j) := by
  obtain ⟨Ψ,hΨ⟩ := gauges hs hγ hr hx hy hj
  have ho : ∀ z ∈ D₀, SplitsOn p₀ (QUP3.runAy F₀ p₀ γ L e r z j) (V₀ j) := by
    intro z hz
    rw [show QUP3.runAy F₀ p₀ γ L e r z j = QPRLT1.runL F₀ p₀ γ L e r.1 z j from
      QUO2aRun.runR_own F₀ p₀ γ L e r.1 z j]
    exact own_split hγ hr hz hj
  exact ⟨ho x hx,(ho y hy).lift hΨ⟩

end Prices
end QAProtected
