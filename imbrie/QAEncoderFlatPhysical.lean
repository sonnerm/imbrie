import imbrie.QAEncoderFlatWord
import imbrie.QAEncoderFlatShell
import imbrie.QAEncoderFlatRun
import imbrie.QAEncoderRecords

/-! Width control of packed records and shell creation charges. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX PX.PW PX.RP

namespace QAEncoder.Flat.Meter
variable {L : ℕ}

structure Lengths (f : Frame L) {Y : GState L} (P : Params) (k : ℕ) (T : QUBxTree.Trees Y)
    (e : QPBXTC.CExP Y) : Prop where
  ord : ∀ x, Wide f (QPBXTC.cexPassOrd P k e x) ((QUBxTree.passTrees P T).ord x).mass
  pend : ∀ x, (∀ q, x ≠ .inl (.inl q)) →
    Wide f (QPBXTC.cexPassPend P k e x) ((QUBxTree.passTrees P T).pend x).mass

structure Creation (f : Frame L) {Y : GState L} (P : Params) (k : ℕ) (T : QUBxTree.Trees Y)
    (e : QPBXTC.CExP Y) (a : Weak.AccIx P Y.st) : Prop where
  cover : Covered f (QPBXTC.cshellEx P k e a) (QUBxTree.prinT P T a.1.1).mass
  nonempty : (QPBXT.img (QPBXT.sinfo P k Y a.1.1 a.1.2).S).Nonempty
  scale : 19 * Anchors.unit k ≤ 20 * (QUBxTree.prinT P T a.1.1).mass

variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {q : QXFinal3.Par}
variable {γ : ℝ} {ω : Disorder}
local notation "F" => QXFinal3.F3g Crec P q
local notation "A" => QPRun.RuleFam.Pr F γ ω
local notation "X" k => QPT2Cover.St F γ ω L k
local notation "Z" => QPRaise.passZ F γ ω L
local notation "T" k => QUBxTree.runTrees F γ ω L k
local notation "E" k => QPBXTC.texCAt F γ ω L k

private theorem wide_ordinary (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω)
    (f : Frame L) (k : ℕ) (i : (Z k).st.ord.idx) :
    Wide f (QPBXTC.cexPassOrd A k (E k) i) ((Z k).st.ord.entry i).grade := by
  intro τ hτ
  have h := QXFinal.legal_X P.densityBound hγ
  have hp : (A).Valid := SH.withRq_valid (F).bp h.valid
  have hi := QPCI.passZ_interWF h hω L k
  have hb := (hi.j2.ord i).2.2
  have hf := QR3P.PassPrice.ordinary_floor hγ hω k i
  rw [QPCI.passZ_k] at hf
  have hc := Opaque.booking_length hγ hω (QPCI.Reg.pcoh_passZ h hω L k) hb
    ((hi.j3ord i rfl).trans (Nat.mul_le_mul_right _ (show 3 ≤ 30 from by decide)))
    ((Params.ashell_le_a hp _).trans ((hp.a_mono (Nat.lt_succ_self _)).le.trans hf))
  have hh := ((Flat.pass_ord h hω k i).good f.cut τ hτ τ [] (Launch.atC_nil _)).reach f.U
  exact (Reserve.hull_mono ((local_reach _ _ _ _).trans hh)).trans
    (QPBXBitsInv.hull_le_of_interval ((Z k).st.part.phys_interval hb) hc
      ((Z k).st.part.phys_nonempty hb.1) (Subset.refl _))

private theorem wide_pending (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω)
    (f : Frame L) (k : ℕ) (x : (Z k).st.pend.idx) (hx : ∀ q, x ≠ .inl (.inl q)) :
    Wide f (QPBXTC.cexPassPend A k (E k) x) ((Z k).st.pend.entry x).grade := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hp : (A).Valid := SH.withRq_valid (F).bp h.valid
  have hg := (QPFacts.run_inv h hω L k).1
  have hi := QPCI.passZ_interWF h hω L k
  have hr := QPCI.passZ_pendInter h hω L k
  have hord (i : (X k).ord.idx) : (A).ashell (X k).k ≤ ((X k).ord.entry i).grade :=
    (Params.ashell_le_a hp _).trans (hg.wf.j4.ord i)
  have hf : (A).ashell (X k).k ≤ ((Z k).st.pend.entry x).grade := by
    rcases x with ((a | i | w | w) | z)
    · exact (hx a rfl).elim
    · exact hord i.1
    · change _ ≤ Weak.wGrade A (X k) w.1
      exact (hord w.1.2.1.1.1.1).trans (Nat.le_add_right _ _)
    · exact Opaque.qfloor (Y := ((F).runAt γ ω L k).1) hp w
    · change _ ≤ ZWord.grade z
      exact (hord z.seed).trans (Nat.le_add_right _ _)
  rw [QPKeys.clock] at hf
  have hb := (hi.j2.pend x).2.2.2
  have hc := Opaque.booking_length hγ hω (QPCI.Reg.pcoh_passZ h hω L k) hb
    (Opaque.base_card_inter hr x) hf
  intro τ hτ
  have hh := ((Flat.pass_pend h hω k x).good f.cut τ hτ τ [] (Launch.atC_nil _)).reach f.U
  exact (Reserve.hull_mono ((local_reach _ _ _ _).trans hh)).trans
    (QPBXBitsInv.hull_le_of_interval ((Z k).st.part.phys_interval hb) hc
      ((Z k).st.part.phys_nonempty hb.1) (Subset.refl _))

theorem lengths (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) (f : Frame L) (k : ℕ) :
    Lengths f A k (T k) (E k) := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hp : (A).Valid := SH.withRq_valid (F).bp h.valid
  have ht := QUBxTreeRun.good_pass A (T k) hp (g := (A).ashell) le_rfl
    (by change QUBxTreeRun.Good _ (X k).k _; rw [QPKeys.clock]; exact QUBxTreeRun.good_runTrees h hω L k)
  constructor
  · intro i
    erw [ht.mord]
    exact wide_ordinary hγ hω f k i
  · intro x hx
    erw [ht.mpend]
    exact wide_pending hγ hω f k x hx

theorem creation (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) (f : Frame L)
    (k : ℕ) (a : Weak.AccIx A (X k)) :
    Creation f A k (T k) (E k) a := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hh := QUBxTreeRun.mass_prinT A (T k) (QUBxTreeRun.good_runTrees («F» := F) h hω L k).mord a.1.1
  constructor
  · erw [hh]
    intro τ hτ p hp
    have hl := ((Flat.accepted h hω k a).good f.cut τ hτ f.orig p hp.atPath).reach f.U
    exact ⟨_,hl,Reserve.accepted_book hγ hω k a⟩
  · have hb := QPBXTCRows.book_of_wf (QPFacts.run_inv h hω L k).1.wf
    obtain ⟨x,_⟩ := (X k).part.phys_nonempty (hb.ord a.1.1).1
    exact QPBXBitsGeo.img_nonempty (QPBXW3.winS_nonempty _ _ _ _ x)
  · erw [hh]
    exact QR3P.Terminal.accepted_creation_le_reset_F3g hγ k a

end QAEncoder.Flat.Meter
