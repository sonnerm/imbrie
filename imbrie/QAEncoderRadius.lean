import imbrie.QAEncoderBooking
import imbrie.QAEncoderClipping
import imbrie.QAEncoderNoCross

/-! # The extent of a connector at its promotion clock

The slots do not grow as an atom is carried. At promotion the booking
is an interval of controlled length. This bounds the distance between
any two points of every later jump in that atom.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX PX.PW

namespace QAEncoder.Radius
variable {L : ℕ}

def Bound (r : ℕ) (e : QPBXTC.CEx L) : Prop :=
  ∃ B, PKOutputs.IsInterval B ∧ B.card ≤ r ∧ QPBXEncFNest.DIn B e

theorem Bound.mono {r s : ℕ} (h : r ≤ s) {e : QPBXTC.CEx L} (he : Bound r e) : Bound s e := by
  obtain ⟨B,hi,hc,hb⟩ := he
  exact ⟨B,hi,hc.trans h,hb⟩

private theorem blank {e : QPBXTC.CEx L} {r : ℕ} (h : QPBXEncFNest.DIn ∅ e) : Bound r e := by
  refine ⟨∅,?_,?_,h⟩
  · intro _ _ _ hx
    cases hx
  · exact Nat.zero_le _

private theorem carry {Z : GState L} {e : QPBXTC.CExP Z} (g : GData Z) (r : ℕ)
    (h : ∀ a, Bound r (e.atom a)) : ∀ a, Bound r ((e.step g).atom a) := by
  rintro (a | t)
  · exact h a.1
  · exact blank True.intro

private theorem pass (P : Params) (k : ℕ) {Y : GState L} {e : QPBXTC.CExP Y} (r : ℕ)
    (h : ∀ a, Bound r (e.atom a)) (hp : ∀ i ∈ Weak.sel P Y.st, Bound r (e.ord i)) :
    ∀ a, Bound r ((e.pass P k).atom a) := by
  rintro (a | i)
  · exact h a
  · exact hp i.1 (WeakA.mem_short_sel P i.2)

variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ} {ω : Disorder}
local notation "F" => QXFinal3.F3g Crec P q
local notation "A" => QPRun.RuleFam.Pr F γ ω
local notation "X" k => QPT2Cover.St F γ ω L k

def limit (s : ℕ) : ℕ := 219 * QPConstEx.parT.a (s+1)

theorem monotone : Monotone limit := by
  intro k l h
  exact Nat.mul_le_mul_left 219 ((strictMono_nat_of_lt_succ QPConstEx.aT_lt_succ).monotone
    (Nat.succ_le_succ h))

private theorem promoted (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) (s : ℕ)
    (i : (X s).ord.idx) (hi : i ∈ Weak.sel A (X s)) :
    Bound (limit (s+1)) ((QPBXTC.texCAt F γ ω L s).ord i) := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hp : (A).Valid := SH.withRq_valid (F).bp h.valid
  obtain ⟨hg,hr,_⟩ := QPFacts.run_inv h hω L s
  have hb := (hg.wf.j2.ord i).2.2
  have hd := fun k => QPBXTCRows.book_of_wf (QPFacts.run_inv h hω L k).1.wf
  refine ⟨_,(X s).part.phys_interval hb,?_,(QPBXEncFNest.dinv_texCAt F γ ω L hd s).ord i⟩
  have hf : (A).ashell (X s).k ≤ ((X s).ord.entry i).grade :=
    (Params.ashell_le_a hp _).trans (hg.wf.j4.ord i)
  rw [QPKeys.clock] at hf
  refine (Opaque.booking_length hγ hω hr.part hb
    ((hg.wf.j3.ord i).trans (Nat.mul_le_mul_right _ (show 3 ≤ 30 from by decide))) hf).trans ?_
  have hm : ((X s).ord.entry i).grade < (A).b (X s).k := (WeakA.mem_selSet_of_mem_sel A hi).2
  rw [QPKeys.clock] at hm
  exact Nat.mul_le_mul_left 219 hm.le

theorem atom (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) :
    ∀ k, ∀ a, Bound (limit k) ((QPBXTC.texCAt F γ ω L k).atom a)
  | 0, _ => blank True.intro
  | k+1, a => carry _ _ (pass _ k _ (fun i => Bound.mono
      (monotone (Nat.le_succ k)) (atom hγ hω k i)) (promoted hγ hω k)) a

theorem distance {D : Finset ℤ} {x z : ℤ} {r : ℕ} (hx : x ∈ D) (hz : z ∈ QREBGuide.hullI D)
    (hc : (QREBGuide.hullI D).card ≤ r) : x - r ≤ z ∧ z ≤ x + (r : ℤ) := by
  have hx' := Launch.hull_of_between hx hx (le_refl x) (le_refl x)
  unfold QREBGuide.hullI at hz hx' hc
  rw [dite_eq_left (show D.Nonempty from ⟨x,hx⟩)] at hz hx' hc
  rw [Int.card_Icc] at hc
  rw [mem_Icc] at hx' hz
  omega

theorem reach (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) (k : ℕ) (i : (X k).aIdx)
    {cut : QPBXM.Note L → Bool} {a : QPBXTC.CLEx L}
    (ha : a ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) ((QPBXTC.texCAt F γ ω L k).atom i)) (hs : Thread.Slots a) :
    (QREBGuide.hullI (QPBXEncF.usubF a.toL)).card ≤ limit k := by
  obtain ⟨B,hi,hc,hd⟩ := atom hγ hω k i
  have h := Thread.atom_footprint (QXFinal.legal_X P.densityBound hγ) hω ha hs B hd
  have he : QPBXT.img B = B.image (fun x : Fin L => (x.val : ℤ)) := by
    ext z
    exact QPBXBitsGeo.mem_img'.trans mem_image.symm
  refine (card_le_card (Launch.hull_inside hi h)).trans ?_
  rw [he]
  exact card_image_le.trans hc

end QAEncoder.Radius
