import imbrie.QAGaugeWindowProfile
import imbrie.QAGaugeWindowSlack
import imbrie.QCReg

/-! # Profile estimate at the actual pass clock -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW PX.RS

namespace QAShell

variable {L j : ℕ} {Y : GState L} {P : Params} {R : PP.Reg} {C : ℝ}

theorem diam (hw : PP.WFReg QPConstEx.parT j R) (hc : PCoh Y.st R)
    (hC : 100000 ≤ C) (z : ℤ) {B : Finset (Fin Y.st.part.n)} (hb : Y.st.part.IsBooking B)
    {s t : Fin L} (hs : s ∈ Y.st.part.phys B) (ht : t ∈ Y.st.part.phys B) :
    |(((s.val : ℤ) - z : ℤ) : ℝ)| / C ≤
      |(((t.val : ℤ) - z : ℤ) : ℝ)| / C + (4/3 * B.card + 170 * (QPConstEx.aT (j+1) : ℝ)) / 100000 := by
  have hD : 0 < C := by linarith
  have hl := Y.st.part.phys_interval hb
  have hd : |((s.val : ℤ) - (t.val : ℤ) : ℤ)| ≤ (Y.st.part.phys B).card := by
    have h₁ := PX.LR.span_le_card hl hs ht
    have h₂ := PX.LR.span_le_card hl ht hs
    apply abs_le.2
    constructor <;> omega
  have hr : |(((s.val : ℤ) - (t.val : ℤ) : ℤ) : ℝ)| ≤ (Y.st.part.phys B).card := by
    exact_mod_cast hd
  obtain ⟨I,_,hi,hI⟩ := QCHull.hull_booking hw hc hb
  have hlen := (Finset.card_le_card hi).trans (QULk.card_clip_le I)
  change (I.len : ℝ) ≤ 4 / 3 * ((B.card : ℝ) + 216 * (QPConstEx.aT (j+1):ℝ) / (17/10)) at hI
  have hr' := hr.trans (Nat.cast_le (α := ℝ) |>.mpr hlen)
  have hx : |(((s.val : ℤ) - (t.val : ℤ) : ℤ) : ℝ)| ≤ 4/3 * B.card + 170 * (QPConstEx.aT (j+1) : ℝ) := by
    linarith [Nat.cast_nonneg (QPConstEx.aT (j+1)) (α := ℝ)]
  refine le_trans ?_ (add_le_add le_rfl ((div_le_div_of_nonneg_right hx hD.le).trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hC)))
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hD.le
  push_cast
  rw [add_comm]
  exact abs_sub_le _ _ _

theorem sharp (hw : PP.WFReg QPConstEx.parT j R) (hc : PCoh Y.st R)
    (hP : P.Valid) (hs : P.s = 3) (hβ : P.β = 39/40) (hR : GF.Roster P Y)
    (hr : RegBound P Y) (h4 : J4 P Y.st) (hf : QPConstEx.ashT j ≤ P.ashell Y.st.k)
    (hclock : Y.st.k = j+1) (ha : P.a = QPConstEx.aT)
    (hC : 100000 ≤ C) (z : ℤ) (a : QULocNF.AccN P Y.st (QUNv.lF P Y)) :
    let ψ := fun s : Fin L => |(((s.val : ℤ) - z : ℤ) : ℝ)| / C
    QAGauge.leastProfile P Y ψ a ≤ max (QULocNF.tgN P Y.st (QUNv.lF P Y) a : ℝ)
      (ψ (Y.st.ord.entry a.1.1).anchor + (37/10000) * (QPConstEx.aT (j+1) : ℝ)) := by
  intro ψ
  choose rep hrep using Y.st.part.cell_nonempty
  let d := fun k => ψ (rep k) + (170 * (QPConstEx.aT (j+1) : ℝ)) / 100000
  let μ := fun a : QULocNF.AccN P Y.st (QUNv.lF P Y) =>
    ψ (Y.st.ord.entry a.1.1).anchor + (37/10000) * (QPConstEx.aT (j+1) : ℝ)
  have seed : ∀ (B : Finset (Fin Y.st.part.n)) (s : Fin L) (m : ℕ),
      Y.st.part.IsBooking B → s ∈ Y.st.part.phys B → B.card ≤ 30*m →
      ∀ k ∈ B, ψ s ≤ d k + m := by
    intro B s m hb hx hm k hk
    have h := diam hw hc hC z hb hx (Y.st.part.cell_subset_phys hk (hrep k))
    have h' : (B.card:ℝ) ≤ 30 * m := by exact_mod_cast hm
    unfold d ψ
    linarith only [h,h',Nat.cast_nonneg m (α := ℝ)]
  have shell (b : QULocNF.AccN P Y.st (QUNv.lF P Y)) :
      let B := QULocNF.tbN P Y.st (QUNv.lF P Y) b
      Y.st.part.IsBooking B ∧ B.card ≤ 3 * QULocNF.tgN P Y.st (QUNv.lF P Y) b := by
    have ht : b.1.2 ∈ Weak.shells Y.st b.1.1 :=
      (Finset.mem_filter.mp ((I1JNat.mem_accSet P Y.st (QUNv.lF P Y) b.1).mp b.2).2).1
    have hb := GF.PassAux.tBook_card P hR.st _ ht
    rw [hs] at hb
    exact ⟨I1MSupp.tBook_booking (hR.st.ordBk _) (GF.PassAux.posIval P hR.st) ht,hb⟩
  have hmin := (QPConstEx.ashT_ge j).trans (Nat.cast_le.mpr hf)
  have hra := (QPConstEx.aT_ratio j).2
  have hp : QAGauge.CellProfile P Y ψ μ d := by
    constructor
    · intro i
      refine seed _ _ _ (hR.st.ordBk i) (hR.st.ordAnc i) ((hR.st.ordJ3 i).trans ?_)
      rw [hs]
      omega
    · intro q
      refine seed _ _ _ (hR.st.pendBk q) (hR.p2.sub q (hR.p2.anchor q)) ?_
      have hb := QCHull.base_card_le hR.p3 hr q
      rw [hs] at hb
      exact hb
    · intro i
      refine seed _ _ _ (GF.PassAux.base_bk P hR.st i.1) ?_ ?_
      · apply Y.st.part.phys_mono _ (hR.st.ordAnc i.1)
        exact fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · have hb := QCReg.base_card_r hP hR.st h4.pos i.1 i.2
        rw [hs] at hb
        exact hb
    · intro b x hx y hy
      have h := diam hw hc hC z (shell b).1 (Y.st.part.cell_subset_phys hx (hrep x))
        (Y.st.part.cell_subset_phys hy (hrep y))
      have h' := Nat.cast_le (α := ℝ) |>.mpr (shell b).2
      push_cast at h'
      have ht := Nat.cast_le (α := ℝ) |>.mpr (QAGauge.shell_grade_bounds hP h4 hβ b).1
      unfold d ψ
      linarith only [h,h',ht,hmin,hra,Nat.cast_nonneg (QPConstEx.aT j) (α := ℝ)]
    · intro b x hx
      have h := diam hw hc hC z (shell b).1 (Y.st.part.cell_subset_phys hx (hrep x))
        (Y.st.part.phys_mono (QUTreeWord.book_sub_tBook Y.st b.1.1 b.1.2) (hR.st.ordAnc b.1.1))
      have h' := Nat.cast_le (α := ℝ) |>.mpr (shell b).2
      have hb : b.1.2 ∈ Weak.shells Y.st b.1.1 :=
        (Finset.mem_filter.mp ((I1JNat.mem_accSet P Y.st (QUNv.lF P Y) b.1).mp b.2).2).1
      have hgr := PZ.grade_add_conn_sum_le hP h4 b.1.1 hb
      have hs' := WeakA.mem_selSet_of_mem_sel P
        (I1JNat.mem_short_sel P Y.st (QUNv.lF P Y) (I1JNat.acc_short P Y.st (QUNv.lF P Y) b))
      have hn : (Y.st.ord.entry b.1.1).grade < P.a (Y.st.k + 1) := hs'.2
      rw [hclock,ha] at hn
      have hz : QULocNF.tgN P Y.st (QUNv.lF P Y) b ≤ 6 * QPConstEx.aT (j+1) := by
        change Weak.tGrade P Y.st b.1.1 b.1.2 ≤ _
        unfold Weak.tGrade
        have hr := Weak.reset_le_grade P Y.st hP (h4.ord b.1.1)
        rw [QPConstEx.aT_succ_succ] at hn
        have hsum : (b.1.2.conns.map fun i => (Y.st.atom i).grade).sum ≤ 2 * (Y.st.ord.entry b.1.1).grade := by
          have hx : (((b.1.2.conns.map fun i => (Y.st.atom i).grade).sum : ℕ) : ℝ) ≤ 2 * (Y.st.ord.entry b.1.1).grade := by linarith
          exact_mod_cast hx
        omega
      have hz' := Nat.cast_le (α := ℝ) |>.mpr hz
      push_cast at h' hz'
      unfold d μ ψ
      linarith only [h,h',hz',Nat.cast_nonneg (QPConstEx.aT (j+1)) (α := ℝ)]
  exact hp.minimal a
end QAShell
