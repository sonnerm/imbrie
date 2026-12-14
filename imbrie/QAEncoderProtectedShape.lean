import imbrie.QAEncoderProtectedDomains
import imbrie.QAEncoderProtectedShift

/-! # Physical shape of the carriers that pay for a rotation -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS

namespace QAProtected

namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r

variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}
local notation "T₀" => QARoster.pair F₀ p₀ γ L e (Prod.fst r) x y
local notation "TG" => shifted F₀ p₀ γ L e n r x y


structure Shape (D : Finset (Fin L)) (M : Op L) (s : Fin L) (m : ℕ) : Prop where
  interval : PKOutputs.IsInterval D
  anchor : s ∈ D
  size : D.card ≤ 512 * m
  supp : MFI.SupportedOn D M

structure Shapes (Z : GState L) (j : ℕ) : Prop where
  ordinary : ∀ i, let a := Z.st.ord.entry i
    QPConstEx.aT (j+1) ≤ a.grade ∧ Shape (Z.st.part.phys a.book) a.op a.anchor a.grade
  pending : ∀ q, let a := Z.st.pend.entry q
    QPConstEx.aT (j+1) ≤ a.grade → Shape (Z.st.part.phys a.base) a.op a.anchor a.grade

section
variable {R : PP.Reg} {Z : GState L} {p : Params}

theorem size_from_hull (hWF : PP.WFReg QPConstEx.parT j R) (hc : PCoh Z.st R)
    {B : Finset (Fin Z.st.part.n)} (hb : Z.st.part.IsBooking B)
    {m : ℕ} (hm : QPConstEx.aT (j+1) ≤ m) (hb' : B.card ≤ 30 * m) :
    (Z.st.part.phys B).card ≤ 512 * m := by
  obtain ⟨I,_,hi,hs⟩ := QCHull.hull_booking hWF hc hb
  refine ((Finset.card_le_card hi).trans (QULk.card_clip_le I)).trans ?_
  change (I.len : ℝ) ≤ 4 / 3 * ((B.card : ℝ) + 216 * (QPConstEx.aT (j+1):ℝ) / (17/10)) at hs
  have hm' : (QPConstEx.aT (j+1) : ℝ) ≤ m := by exact_mod_cast hm
  have h' : (B.card : ℝ) ≤ 30 * (m : ℝ) := by exact_mod_cast hb'
  have h : (I.len : ℝ) ≤ 512 * (m:ℝ) := by linarith [Nat.cast_nonneg m (α := ℝ)]
  exact_mod_cast h

theorem shapes_from_hulls (hWF : PP.WFReg QPConstEx.parT j R) (hc : PCoh Z.st R)
    (hR : GF.Roster p Z) (hs : p.s = 3) (hr : RegBound p Z)
    (ho : ∀ i, QPConstEx.aT (j+1) ≤ (Z.st.ord.entry i).grade)
    (hso : ∀ i, MFI.SupportedOn (Z.st.part.phys (Z.st.ord.entry i).book) (Z.st.ord.entry i).op)
    (hsp : ∀ q, MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (Z.st.pend.entry q).op) :
    Shapes Z j := by
  constructor
  · intro i
    have hb := hR.st.ordBk i
    refine ⟨ho i,Z.st.part.phys_interval hb,hR.st.ordAnc i,?_,hso i⟩
    refine size_from_hull hWF hc hb (ho i) ((hR.st.ordJ3 i).trans ?_)
    rw [hs]
    omega
  · intro q a hm
    have hb := hR.st.pendBk q
    refine ⟨Z.st.part.phys_interval hb,hR.p2.sub q (hR.p2.anchor q),?_,hsp q⟩
    refine size_from_hull hWF hc hb hm ?_
    have h := QCHull.base_card_le hR.p3 hr q
    rw [hs] at h
    exact h

end

theorem floor_next {T : QUNv.TwoRun L} (h : LaterGrades T (j+1)) :
    ∀ i, QPConstEx.aT (j+1) ≤ ((T.zA j).st.ord.entry i).grade :=
  fun i => h.ordinary (j+1) le_rfl (.inl i)

theorem shapes (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hj : j < J₀) :
    Shapes ((TG).zA j) j := by
  have hl := QFEtAuditR6.locRun_dStar hs hγ hr x hx
  have hh := QUGCdRun.h1_wRunC (par := p₀) (W := QPT1Def.WT F₀ p₀ γ (QPRLT1.ofBox e x)) (D := (F₀).D L)
    (ω := QPRLT1.ofBox e x) (o := 0) (F0 := I1Geom.reg0) (H := QPRLT1.decH r.1.1) hl.start rfl
    (J₀) hl.clock j hj.le
  have hZs := (QUGCdOut.h1_pass hh.1.1 hh.1.2 (hl.clock j hj)).1
  have ho : ∀ i, QPConstEx.aT (j+1) ≤ (((TG).zA j).st.ord.entry i).grade :=
    floor_next (T := T₀) (j := j) (grades_here hγ)
  obtain ⟨ω,N,hW,_,_⟩ := QFTyIDr.wit_of_rowBaseC hr
  have he : J₀ = N := QPT1Price.jOf_eq hW.2.2.2.2.1
  subst N
  have hL := QUDRFin.legal_F3g P QUConst.qStar hγ
  have ht := Nat.le_succ_of_le hj.le
  have hM := QUSur.runM_loc hL hW ((F₀).D L) x j ht
  have hWF : PP.WFReg QPConstEx.parT j (QPRLT1.runL F₀ p₀ γ L e r.1 x j).F := by
    have hF : (QPRLT1.runL F₀ p₀ γ L e r.1 x j).F = I1Geom.fReg (F₀).par (QPRLT1.decH r.1.1) j := hM.F
    rw [hF,QUGCdReg.fReg_decH hW ht]
    exact QUSw.wfReg_restrict (QUGSep.admG_wit hW) (QPT1Price.Qiv e) j
  change ∀ i, QPConstEx.aT (j+1) ≤ ((QCRem.zR F₀ p₀ γ L e r.1 (QUO2aRun.ownAt F₀ γ L e x)
    (fun _ _ => false) x j).st.ord.entry i).grade at ho
  change Shapes (QCRem.zR F₀ p₀ γ L e r.1 (QUO2aRun.ownAt F₀ γ L e x) (fun _ _ => false) x j) j
  unfold QCRem.zR at ho ⊢
  rw [QUO2aRun.runR_own] at ho ⊢
  exact shapes_from_hulls (Z := QUGCdStmt.passD F₀ p₀ γ L e r.1 ((F₀).D L) x j)
    (p := (F₀).Pr γ (QPRLT1.ofBox e x)) hWF ⟨hM.pcoh.stored,hM.pcoh.free⟩ hM.rosterZ hL.sched.s
    (QPExt.regBound_loc hL hW ((F₀).D L) x j ht).2 ho (I1MPass.suppO_of hZs) (I1MPass.suppP_of hZs)

end Prices
end QAProtected
