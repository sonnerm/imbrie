import imbrie.QAEncoderBooking
import imbrie.QAEncoderDormant

/-! Opaque costs at the two stages of each clock. Below the new floor,
an old pending record is fixed on carriage and keeps its old estimate.
Every new record reaches at least the shell floor. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW

namespace QAEncoder.Opaque
variable {L : ℕ}

theorem base_card_inter {P : Params} {Y : GState L} (hpw : PendInter P Y) (q : Y.st.pend.idx) :
    (Y.st.pend.entry q).base.card ≤ 10 * P.s * (Y.st.pend.entry q).grade := by
  have h3 := hpw.p3.reach q
  have h4 := hpw.reg (Y.orig q)
  have h5 := hpw.p3.grade q
  have h1 := Finset.card_le_card_sdiff_add_card (s := (Y.st.pend.entry q).base)
    (t := Y.st.part.meeting (Y.ori q).I)
  have e : Y.ori q = Y.geo.origin (Y.orig q) := rfl
  rw [← e] at h4
  have h6 : P.s * (Y.ori q).n ≤ P.s * (Y.st.pend.entry q).grade := Nat.mul_le_mul_left _ h5
  have h7 : 10 * P.s * (Y.ori q).n = 10 * (P.s * (Y.ori q).n) := by ring
  have h8 : 10 * P.s * (Y.st.pend.entry q).grade = 10 * (P.s * (Y.st.pend.entry q).grade) := by ring
  rw [h7] at h4
  rw [h8]
  omega

theorem qfloor {p : Params} {Y : GState L} (hp : p.Valid) (w : QWord p Y.st) :
    p.ashell Y.st.k ≤ w.grade := by
  have hm : 1 ≤ w.1 := w.2.2.1
  have h0 := QUPortWord.ashell_le_tGrade (Y := Y) hp (w.shells ⟨0, hm⟩)
  have h1 : Weak.tGrade p Y.st (w.shells ⟨0, hm⟩).1.1 (w.shells ⟨0, hm⟩).1.2 ≤
      ∑ i, Weak.tGrade p Y.st (w.shells i).1.1 (w.shells i).1.2 :=
    Finset.single_le_sum (f := fun i => Weak.tGrade p Y.st (w.shells i).1.1 (w.shells i).1.2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  exact h0.trans (h1.trans (Nat.le_add_left _ _))

variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {q : QXFinal3.Par}
variable {γ : ℝ} {ω : Disorder}
local notation "F" => QXFinal3.F3g Crec P q
local notation "A" => QPRun.RuleFam.Pr F γ ω
local notation "X" k => QPT2Cover.St F γ ω L k
local notation "Z" => QPRaise.passZ F γ ω L
local notation "G" => QR3P.PassPrice.stepAt (Crec := Crec) (P := P) (q := q)
  (γ := γ) (ω := ω) (L := L)

theorem pass_ordinary (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) (k : ℕ)
    (i : (Z k).st.ord.idx) :
    QPBXFlow.hullLen (QPBXEncF.ndS ((Z k).st.ord.entry i).op) ≤ 219 * ((Z k).st.ord.entry i).grade := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hp : (A).Valid := SH.withRq_valid (F).bp h.valid
  have hi := QPCI.passZ_interWF h hω L k
  have hb := hi.j2.ord i
  refine booking hγ hω (QPCI.Reg.pcoh_passZ h hω L k) hb.2.2 hb.1
    ((hi.j3ord i rfl).trans (Nat.mul_le_mul_right _ (show 3 ≤ 30 from by decide))) ?_
  have hf := QR3P.PassPrice.ordinary_floor hγ hω k i
  rw [QPCI.passZ_k] at hf
  exact (Params.ashell_le_a hp _).trans ((hp.a_mono (Nat.lt_succ_self _)).le.trans hf)

private def Stock (Y : State L) : Prop :=
  ∀ a, QPBXFlow.hullLen (QPBXEncF.ndS (Y.pend.entry a).op) ≤ 219 * (Y.pend.entry a).grade

private theorem pass_stock (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) (k : ℕ)
    (ho : Stock (X k)) : Stock (Z k).st := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hp : (A).Valid := SH.withRq_valid (F).bp h.valid
  have hg := (QPFacts.run_inv h hω L k).1
  have hi := QPCI.passZ_interWF h hω L k
  have hr := QPCI.passZ_pendInter h hω L k
  have hnew (a : (Z k).st.pend.idx)
      (hf : (A).ashell (X k).k ≤ ((Z k).st.pend.entry a).grade) :
      QPBXFlow.hullLen (QPBXEncF.ndS ((Z k).st.pend.entry a).op) ≤
        219 * ((Z k).st.pend.entry a).grade := by
    have hb := hi.j2.pend a
    rw [QPKeys.clock] at hf
    exact booking hγ hω (QPCI.Reg.pcoh_passZ h hω L k) hb.2.2.2 hb.1 (base_card_inter hr a) hf
  have hord (i : (X k).ord.idx) : (A).ashell (X k).k ≤ ((X k).ord.entry i).grade :=
    (Params.ashell_le_a hp _).trans (hg.wf.j4.ord i)
  intro a
  rcases a with ((a | i | w | w) | z)
  · exact ho a
  · exact hnew (.inl (.inr (.inl i))) (hord i.1)
  · apply hnew (.inl (.inr (.inr (.inl w))))
    change _ ≤ Weak.wGrade A (X k) w.1
    exact (hord w.1.2.1.1.1.1).trans (Nat.le_add_right _ _)
  · exact hnew (.inl (.inr (.inr (.inr w)))) (qfloor (Y := ((F).runAt γ ω L k).1) hp w)
  · apply hnew (.inr z)
    change _ ≤ PX.RP.ZWord.grade z
    exact (hord z.seed).trans (Nat.le_add_right _ _)

private theorem single_count {π : PX.Partition L} (hπ : π = PX.Partition.single L)
    (B : Finset (Fin π.n)) : (π.phys B).card = B.card := by
  subst π
  rw [phys_single]
  rfl

private theorem single_stock {Y : GState L} {p : Params} (hg : GInv p ω 0 Y)
    (hs : p.s = 3) (he : Y.st.part = PX.Partition.single L) : Stock Y.st := by
  intro a
  have hb := hg.wf.j2.pend a
  refine interval (X0 := Y.st) hb.2.2.2 hb.1 ?_
  rw [single_count he]
  have hc := QUPortLen.base_card_pend hg.pend a
  rw [hs] at hc
  exact hc.trans (Nat.mul_le_mul_right _ (show 30 ≤ 219 from by decide))

private theorem current_stock (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) (k : ℕ)
    (a : (X k).pend.idx) (hf : (A).a (k+1) ≤ ((X k).pend.entry a).grade) :
    QPBXFlow.hullLen (QPBXEncF.ndS ((X k).pend.entry a).op) ≤ 219 * ((X k).pend.entry a).grade := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hp : (A).Valid := SH.withRq_valid (F).bp h.valid
  obtain ⟨hg, hr, _⟩ := QPFacts.run_inv h hω L k
  have hb := hg.wf.j2.pend a
  exact booking hγ hω hr.part hb.2.2.2 hb.1 (QUPortLen.base_card_pend hg.pend a)
    ((Params.ashell_le_a hp _).trans hf)

private theorem stock (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) (k : ℕ) : Stock (X k) := by
  induction k with
  | zero =>
    exact single_stock (QPFacts.run_inv (QXFinal.legal_X P.densityBound hγ) hω L 0).1 rfl rfl
  | succ k ih =>
    intro a
    change (G k).Stay at a
    by_cases hf : ((Z k).st.pend.entry a.1).grade < (A).b (Z k).st.k
    · change QPBXFlow.hullLen (QPBXEncF.ndS (((G k).Tall : Op L) * ((Z k).st.pend.entry a.1).op *
        star ((G k).Tall : Op L))) ≤ _
      rw [Dormant.fixed hγ hω k a.1 a.2.1 hf]
      exact pass_stock hγ hω k ih a.1
    · rw [QPCI.passZ_k] at hf
      exact current_stock hγ hω (k+1) a (Nat.le_of_not_gt hf)

theorem pending (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) (k : ℕ)
    (a : (X k).pend.idx) :
    QPBXFlow.hullLen (QPBXEncF.ndS ((X k).pend.entry a).op) ≤ 219 * ((X k).pend.entry a).grade :=
  stock hγ hω k a

theorem pass_pending (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) (k : ℕ)
    (a : (Z k).st.pend.idx) :
    QPBXFlow.hullLen (QPBXEncF.ndS ((Z k).st.pend.entry a).op) ≤ 219 * ((Z k).st.pend.entry a).grade :=
  pass_stock hγ hω k (stock hγ hω k) a

end QAEncoder.Opaque
