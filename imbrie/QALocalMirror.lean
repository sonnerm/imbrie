import imbrie.QALocalRegion
import imbrie.QALocalSample

/-! # Transfer from the sampled state to every point of the local row domain -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW

namespace QAProtected.Local
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ} {x y : QPT1Price.coords e → ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "T₀" => QARoster.pair F₀ p₀ γ L e (Prod.fst r) x y
local notation "V₀" => windows Crec P L e

theorem mirrors (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (x : QPT1Price.coords e → ℝ) (hk : k < J₀) :
    (∃ Z : GState L, Nonempty (I1RLDefs.LocIso (V₀ k) (QPRLT1.runL F₀ p₀ γ L e r.1 x k).Y Z) ∧ Stock Z.st) ∧
    (∃ Z : GState L, Nonempty (I1RLDefs.LocIso (V₀ k) (QUGCdStmt.passD F₀ p₀ γ L e r.1 ((F₀).D L) x k) Z) ∧ Stock Z.st) := by
  obtain ⟨ω,j,hW,_,hL⟩ := QFTyIDr.wit_of_rowBaseC hr
  have hj : J₀ = j := QPT1Price.jOf_eq hW.2.2.2.2.1
  subst j
  have ht := QUZi.ivmidZ_F3Bg P QUConst.qStar hγ hW hL (cp := 833) (r0 := 0)
    le_rfl (by decide) (by decide)
  obtain ⟨e0,_⟩ := ht.1 k (Nat.le_succ_of_le hk.le)
  obtain ⟨e1,_⟩ := ht.2.1 k (Nat.lt_succ_of_lt hk)
  have hl := QUDRFin.legal_F3g P QUConst.qStar hγ
  let D := (F₀).D L
  let x₀ := QPT2Moment.sample (QPT1Price.coords e) ω
  obtain ⟨a⟩ := QUZx.sameRoster_runLD (par' := p₀) (r := r.1) hl D D x x₀ k
  obtain ⟨b⟩ := QUZx.sameRoster_passD (par' := p₀) (r := r.1) hl D D x x₀ k
  have hs := QULe.sameRoster_run (par := p₀) (W := QPT1Def.WT F₀ p₀ γ (QPRLT1.ofBox e x₀)) (D := D)
    (ω := QPRLT1.ofBox e x₀) (o := 0)
    (Y0 := FC.fstartY ((F₀).Pr γ (QPRLT1.ofBox e x₀)) ((F₀).n γ) (QPRLT1.maskL e r.1) (QPRLT1.ofBox e x₀) 0 L ((F₀).plus L))
    (F0 := I1Geom.reg0) (H := QPRLT1.decH r.1.1) rfl (QPRLT1.decH_sorted r.1.1)
    (PX.SJ.withRq_valid (F₀).bp ((F₀).P γ) (QPRLT1.ofBox e x₀) 0 hl.valid)
    (QULh.minv_start hl (QPRLT1.ofBox e x₀) (QPRLT1.maskL e r.1) (QPRLT1.ofBox e x₀) 0 ((F₀).plus L)).pendGF k
  obtain ⟨⟨a'⟩,⟨b'⟩⟩ := hs
  have hw := witness_stock hγ hW.1 L J₀ k hk.le
  rw [window_step hk]
  refine ⟨⟨_,⟨?_⟩,hw.1⟩,⟨_,⟨?_⟩,hw.2⟩⟩
  · exact (I1RLDefs.LocIso.ofRIso a _).trans ((I1RLDefs.LocIso.ofRIso a' _).trans
      (e0.mono (QULk.KmT_sub_KT _ _ _ _ _ _ _ k)).symm)
  · exact (I1RLDefs.LocIso.ofRIso b _).trans ((I1RLDefs.LocIso.ofRIso b' _).trans e1.symm)

theorem inventory_before (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hk : k < J₀) :
    Inventory ((T₀).rA k).Y (V₀ k) QPConstEx.CresT (32 * QPConstExCI.DsT) := by
  obtain ⟨Z,he,hz⟩ := (mirrors hγ hr x hk).1
  have h : Nonempty (I1RLDefs.LocIso (V₀ k) ((T₀).rA k).Y Z) := by rw [own]; exact he
  exact transfer h.some ((QAExcess.ok_of_domain hγ hr hx hy).neA k hk) hz

theorem inventory_after (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hk : k < J₀) :
    Inventory ((T₀).zA k) (V₀ k) QPConstEx.CresT (32 * QPConstExCI.DsT) := by
  obtain ⟨Z,he,hz⟩ := (mirrors hγ hr x hk).2
  have h : Nonempty (I1RLDefs.LocIso (V₀ k) ((T₀).zA k) Z) := by unfold QUNv.TwoRun.zA; rw [own]; exact he
  exact transfer h.some ((QAExcess.ok_of_domain hγ hr hx hy).nePA k hk) hz

end QAProtected.Local
