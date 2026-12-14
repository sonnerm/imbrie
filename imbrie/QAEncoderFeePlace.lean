import imbrie.QAEncoderFeeRoute
import imbrie.QAEncoderMonomialRun
import imbrie.QAEncoderRetirement

/-! # Physical budgets for a moving factor in the pass -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QAEncoder.Fees
variable {L k m j : ℕ} {f : Frame L} {cut : QPBXM.Note L → Bool}
variable {R : Launch.Path → Prop} {e : QPBXTC.CEx L}

def Place (f : Frame L) (k : ℕ) (e : QPBXTC.CEx L) (m : ℕ) : Prop :=
  ∃ (X : State L) (B : Finset (Fin X.part.n)),
    X.part.IsBooking B ∧ (X.part.phys B).card ≤ 219 * m ∧
    19 * QPConstEx.parT.a (k+1) ≤ 20 * m ∧ Monomial.Safe (X.part.phys B) e ∧
    Projection.Core f.X (X.part.phys B) e

theorem Place.pinch (h : Place f k e m) : Place f k (.pinch e) m := by
  obtain ⟨X,B,hb,hc,hm,hs,hv⟩ := h
  exact ⟨X,B,hb,hc,hm,Monomial.pinch hs,hv.pinch⟩

theorem Place.offd (h : Place f k e m) : Place f k (.offd e) m := by
  obtain ⟨X,B,hb,hc,hm,hs,hv⟩ := h
  exact ⟨X,B,hb,hc,hm,Monomial.offd hs,hv.offd⟩

theorem Place.normal (h : Place f k e m) (hd : Due f cut k R e m) : Normal f cut k R e m := by
  obtain ⟨X,B,hb,hc,hm,hs,hv⟩ := h
  intro a ha p ht hy hh hr
  have hd' := hd a ha p ht hy hh hr
  by_cases he : QPBXEncF.usubF a.toL = ∅
  · apply untracked hd' ht he
    rw [← QREBGuide.hullLen_eq_card]
    have h₁ := Opaque.interval (X0 := X) hb (hs _ _ ha) hc
    unfold Radius.limit
    omega
  · exact active hd' ht he (hs _ _ ha) (hv _ _ ha)

variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ} {ω : Disorder}
local notation "F" => QXFinal3.F3g Crec P q
local notation "A" => QPRun.RuleFam.Pr F γ ω
local notation "X" r => QPT2Cover.St F γ ω L r
local notation "Y" r => Prod.fst (QPRun.RuleFam.runAt F γ ω L r)
local notation "E" r => QPBXTC.texCAt F γ ω L r
variable (hγ : (QXFinal3.F3g Crec P q).InRange γ) (hω : AJGood.UnitBox ω)
variable (hx : f.X = QPT2Cover.St (QXFinal3.F3g Crec P q) γ ω L j) (hk : k ≤ j)

include hγ hω in
private theorem current {B : Finset (Fin (X k).part.n)}
    (hb : (X k).part.IsBooking B) (hc : B.card ≤ 30 * m) (hm : (A).ashell (k+1) ≤ m)
    (hs : Monomial.Safe ((X k).part.phys B) e)
    (hv : Projection.Core f.X ((X k).part.phys B) e) : Place f k e m := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hp := (QPFacts.run_inv h hω L k).2.1.part
  have ht : 19 / 20 * ((F).par.a (k+1) : ℝ) ≤ m :=
    (h.beta k).trans (by exact_mod_cast hm)
  have ht' : 19 * ((F).par.a (k+1) : ℝ) ≤ 20 * m := by linarith
  have hs' : 19 * (F).par.a (k+1) ≤ 20 * m := by exact_mod_cast ht'
  exact ⟨_,B,hb,Opaque.booking_length hγ hω hp hb hc hm,hs',hs,hv⟩

include hγ hω hx hk in
theorem ordinary (i : (X k).ord.idx) : Place f k ((E k).ord i) ((X k).ord.entry i).grade := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hp : (A).Valid := SH.withRq_valid (F).bp h.valid
  have hg := (QPFacts.run_inv h hω L k).1.wf
  have hf : (A).ashell (X k).k ≤ ((X k).ord.entry i).grade :=
    (Params.ashell_le_a hp _).trans (hg.j4.ord i)
  rw [QPKeys.clock] at hf
  exact current hγ hω (hg.j2.ord i).2.2
    ((hg.j3.ord i).trans (Nat.mul_le_mul_right _ (show 3 ≤ 30 from by decide))) hf
    (Monomial.ordinary h hω k i) (by rw [hx]; exact Projection.ordinary h k hk i)

include hγ hω hx hk in
theorem reduced (i : (X k).ord.idx) :
    Place f k ((E k).ord i) (Weak.reset A (X k) i) := by
  by_cases hc : Weak.Crowded A (X k) i
  · have h := QXFinal.legal_X P.densityBound hγ
    have hp : (A).Valid := SH.withRq_valid (F).bp h.valid
    have hg := (QPFacts.run_inv h hω L k).1.wf
    have hbook := QUPortLen.s_mul_reset_ge A (X k) (show 1 ≤ 3 from by decide) hc
    have hf : (A).ashell (X k).k ≤ Weak.reset A (X k) i :=
      Weak.ashell_le_reset' A (X k) hp (hg.j4.ord i)
    rw [QPKeys.clock] at hf
    exact current hγ hω (hg.j2.ord i).2.2
      (hbook.trans (Nat.mul_le_mul_right _ (show 3 ≤ 30 from by decide))) hf
      (Monomial.ordinary h hω k i) (by rw [hx]; exact Projection.ordinary h k hk i)
  · rw [Weak.reset_of_not_crowded A (X k) hc]
    exact ordinary hγ hω hx hk i

include hγ hω in
theorem residual (i : (X k).ord.idx) (hi : i ∈ Weak.sel A (X k)) :
    Place f k (QPBXTC.cresEx A k (E k) i) ((X k).ord.entry i).grade := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hp : (A).Valid := SH.withRq_valid (F).bp h.valid
  have hg := (QPFacts.run_inv h hω L k).1.wf
  have hf : (A).ashell (X k).k ≤ ((X k).ord.entry i).grade :=
    (Params.ashell_le_a hp _).trans (hg.j4.ord i)
  rw [QPKeys.clock] at hf
  refine current hγ hω (WeakB.base_booking A ω 0 hp hg hi)
    (PW.base_card' A ω 0 hp hg i hi) hf (Monomial.opaque_safe ?_ (fun _ => rfl)) ?_
  · rw [QPBXTCWeightCore.cres_eval]
    exact WeakB.R_supp hp hg hi
  · intro cut a ha
    obtain rfl := List.mem_singleton.mp ha
    exact fun hn => (hn rfl).elim

include hγ hω hx hk in
theorem pending (i : (X k).pend.idx)
    (hd : Due f cut k (fun p => Pending f k ((A).a (k+1)) p (Y k) i)
      ((E k).pend i) ((X k).pend.entry i).grade) :
    Normal f cut k (fun p => Pending f k ((A).a (k+1)) p (Y k) i)
      ((E k).pend i) ((X k).pend.entry i).grade := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hp : (A).Valid := SH.withRq_valid (F).bp h.valid
  have hg := (QPFacts.run_inv h hω L k).1
  have hs := Monomial.pending h hω k i
  by_cases hl : ((X k).pend.entry i).grade < (A).a (k+1)
  · exact fun a ha p ht hy hh hr => covered (hd a ha p ht hy hh hr) (hs _ _ ha) (hr i rfl hl)
  · exact Place.normal (current hγ hω (hg.wf.j2.pend i).2.2.2
      (QUPortLen.base_card_pend hg.pend i) ((Params.ashell_le_a hp _).trans (Nat.le_of_not_gt hl))
      hs (by rw [hx]; exact Projection.pending h k hk i)) hd

end QAEncoder.Fees
