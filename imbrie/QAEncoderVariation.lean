import imbrie.QAGaugeWeightVariation
import imbrie.QAGaugeGateStockAt
import imbrie.QAShellEnergy

/-! # Size and variation on the atoms near the principal booking -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open PX PX.PW QAGauge.Triangle

namespace QAShell
variable {L n j : ℕ} {κ : Type} {W ε : ℝ} {A r : ℕ → ℝ}
    {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
    {T : QUNv.TwoRun L} {K V : Finset (Fin L)} {p : Params} {Y : GState L}
    {E : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y}
    {i : (T.rA j).Y.st.ord.idx}

theorem near_region (Y : GState L) (i : Y.st.ord.idx) (a : Y.st.aIdx) (ha : a ∈ near Y.st i) :
    (I1RLDefs.aSupp Y a).Nonempty ∧ I1RLDefs.aSupp Y a ⊆ QULocShell.recClos Y i := by
  obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.1 (Finset.mem_filter.1 ha).2
  exact ⟨⟨z,Finset.mem_union_left _ hz'⟩,QULocShell.allClos_recClos Y i a ⟨z,Finset.mem_inter.2 ⟨hz',hz⟩⟩⟩

theorem rec_nonempty (Y : GState L) (i : Y.st.ord.idx) : (QULocShell.recClos Y i).Nonempty :=
  ⟨_,QULocShell.oSupp_sub_recClos Y i (Finset.mem_insert_self ..)⟩

theorem region_of_short {a : Y.st.ord.idx} (hph : p.Cph = 183)
    (hd : QLPass.AllDiam (617 * QPConstEx.aT (j+1)) Y) (hb : I1RPShell.Book Y)
    (hs : ¬ QUNv.lF p Y a) (hv : Y.st.part.phys (Y.st.ord.entry a).book ⊆ V)
    (hn : QPConstEx.aT (j+1) ≤ (Y.st.ord.entry a).grade)
    (hr : ∀ u ∈ V, ∀ z : Fin L, within u z (833 * QPConstEx.aT (j+1)) → z ∈ K) :
    Region K V (QULocShell.recClos Y a) (Y.st.ord.entry a).anchor j (Y.st.ord.entry a).grade := by
  refine region hd hb hv hn ?_ hr
  have ha : ¬ Weak.IsLongPhys p Y.st a := fun hl => hs (Or.inl hl)
  have hle : ((Y.st.part.phys (Y.st.ord.entry a).book).card : ℝ) ≤
      p.Cph * (Y.st.ord.entry a).grade := le_of_not_gt ha
  rw [hph] at hle
  exact_mod_cast hle

theorem region_of_acc (hph : p.Cph = 183)
    (hd : QLPass.AllDiam (617 * QPConstEx.aT (j+1)) Y) (hb : I1RPShell.Book Y)
    (a : QULocNF.AccN p Y.st (QUNv.lF p Y)) (hv : Y.st.part.phys (QULocNF.tbN p Y.st (QUNv.lF p Y) a) ⊆ V)
    (hn : QPConstEx.aT (j+1) ≤ (Y.st.ord.entry a.1.1).grade)
    (hr : ∀ u ∈ V, ∀ z : Fin L, within u z (833 * QPConstEx.aT (j+1)) → z ∈ K) :
    Region K V (QULocShell.recClos Y a.1.1) (Y.st.ord.entry a.1.1).anchor j (Y.st.ord.entry a.1.1).grade :=
  region_of_short hph hd hb (Finset.mem_filter.1 (I1JNat.acc_short p Y.st (QUNv.lF p Y) a)).2
    ((Y.st.part.phys_mono (QUTreeWord.book_sub_tBook Y.st a.1.1 a.1.2)).trans hv) hn hr

theorem variation_bound (he : 0 < ε) (hu : ε ≤ 1) (hsm : 8 * (32*QPConstExCI.DsT)^2 * ε ≤ 1)
    (hw : 0 ≤ W) (hd : ∀ c, 0 ≤ dv c) (hs : Slow φ)
    (hr : ∀ k < j, 0 ≤ A (k+1) ∧ A (k+1) ≤ W ∧ 157 ≤ r (k+1))
    (hm : QAGauge.Monitor K W ε 157 S φ dv ((QAGauge.rateLedger T A r ε φ).a j) E)
    (hg : Region K V (QULocShell.recClos (T.rA j).Y i) ((T.rA j).Y.st.ord.entry i).anchor j n) (hl : QAGauge.Budget.Layer T j n (QULocShell.recClos (T.rA j).Y i) ε) :
    variation E i ≤ 16 * stockAt W ε 157 S φ dv n ((T.rA j).Y.st.ord.entry i).anchor := by
  have h := hl.variation (φ := φ) (S := S) he hu hsm hw (by norm_num : (0:ℝ) ≤ 157)
    hd hr (near (((T.rA j).Y)).st i) (near_region ((T.rA j).Y) i)
  refine le_trans (Finset.sum_le_sum fun a ha => hm.atom a
    ((near_region ((T.rA j).Y) i a ha).2.trans hg.inside)) (h.trans ?_)
  refine mul_le_mul_of_nonneg_left (flat_at he hu hw (by norm_num) hd hs (rec_nonempty ((T.rA j).Y) i) ?_)
    (by norm_num)
  intro z hz
  obtain ⟨h1,h2⟩ := hg.close z hz
  unfold within
  omega

theorem mass_of_norms {a : Y.st.ord.idx} (hg : Region K V (QULocShell.recClos Y a)
    (Y.st.ord.entry a).anchor j n)
    (h : ∀ s : Finset Y.st.aIdx, (∀ t ∈ s, I1RLDefs.aSupp Y t ⊆ QULocShell.recClos Y a) →
      ∑ t ∈ s, ‖(Y.st.atom t).op‖ ≤ (5 * (j:ℝ) + 4) * (QULocShell.recClos Y a).card) :
    mass Y a ≤ (5 * (j:ℝ) + 4) * (3025 * n) := by
  refine (h (near Y.st a) (fun t ht => (near_region Y a t ht).2)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast hg.size.trans (Nat.mul_le_mul_right n (by decide : 1729 ≤ 3025))

end QAShell
