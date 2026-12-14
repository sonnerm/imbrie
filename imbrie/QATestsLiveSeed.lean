import imbrie.QATestsLiveVisits
import imbrie.QATestsHardSeed
import imbrie.QATestsOrigin
import imbrie.QATestsPrefix

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open MBL ImbrieModel PX PX.SB PX.FC
open Birth.Geometry (Ival)

variable {L : ℕ}

theorem active_padded (P Q : PX.Params) (n : Birth.Stage.Numerics)
    (m μ : ℤ → Bool) (ω : Disorder) (plus : Config L) (h1 : 2 ≤ Q.a 1)
    (q : I1ZDefs.PendIdxR (sOrigsYm P m 0 L)) (hd : 2 ≤ (I1ZDefs.pendRT _ q).deg)
    (hm : ∀ x : Fin L, (I1ZDefs.pendRT _ q).visit.lo ≤ x.val → (x.val:ℤ) ≤ (I1ZDefs.pendRT _ q).visit.hi → m x.val = true → μ x.val = true)
    {d : ℕ} (hdd : (I1ZDefs.pendRT _ q).deg ≤ d) :
    PendingOn (fstartY Q n μ ω 0 L plus) (buf ((sOrigsYm P m 0 L).get q.1).seed.visit) d
      ((Partition.single L).meeting (buf (I1ZDefs.pendRT _ q).visit)) := by
  let V := (I1ZDefs.pendRT _ q).visit
  have hl : V.len ≤ d := (pending_short P n m ω q).trans hdd
  obtain ⟨hlo,hhi,hcases⟩ := pending_shape (SB.K P) m (SB.K P)
    ((sOrigsYm P m 0 L).get q.1) (List.get_mem _ _) q.2.1 hd
  change 0 ≤ V.lo at hlo
  change V.hi < (L:ℤ) at hhi
  have ht (y : ℤ) (ha : V.lo ≤ y) (hb : y ≤ V.hi) (h : m (0+y) = true) :
      μ (0+y) = true := by
    let x : Fin L := ⟨y.toNat,by omega⟩
    have hx : (x.val:ℤ) = y := by dsimp only [x]; omega
    rw [zero_add,← hx] at h ⊢
    exact hm x (ha.trans_eq hx.symm) (hx.trans_le hb) h

  let W := ((sOrigsYm P m 0 L).get q.1).seed.visit
  have hh : (∀ y, V.lo ≤ y → y ≤ V.hi → μ (0+y) = true) →
      PendingOn (fstartY Q n μ ω 0 L plus) (buf W) d ((Partition.single L).meeting (buf V)) := by
    intro hf
    obtain ⟨c,hc⟩ := q.2.2
    change (c.val:ℤ) = W.lo at hc
    have hv : W ≤ V := by
      have h := QUSup.pend_seed_le P n m ω 0 L q
      rw [← (QUSup.seed_metaYm P n m ω 0 L q.1).2, ← (QUSup.pend_metaYm P n m ω 0 L q).2] at h
      exact h
    have hfv : Ival.point c.val ≤ W :=
      ⟨hc.ge,by rw [QULa.point_hi,hc]; exact QULa.ival_hi_ge _⟩
    have hc' : Ival.point c.val ≤ V := ⟨hv.1.trans hfv.1,hfv.2.trans hv.2⟩
    have H := hf c.val hc'.1 ((QULa.point_hi _).symm.trans_le hc'.2)
    rw [zero_add] at H
    exact hard_seed_pending Q n μ ω plus h1 c H V.span V.lo hlo hhi hc'.1
      ((QULa.point_hi _).symm.trans_le hc'.2) hf hl (SB.sbhp_buf_mono hfv)
  rcases hcases with h | ⟨c,hc,_,hv,hcl,hcr,hrest⟩
  · exact hh (fun y ha hb => ht _ ha hb (h y ha hb))
  cases hμ : μ c.val with
  | false =>
    apply seed_pending Q n μ ω plus h1 c hμ V.span V.lo (by exact Nat.le_of_succ_le_succ hv)
      hlo hhi hcl hcr (fun y ha hb hne => ht _ ha hb (hrest y ha hb hne)) hl
    rw [hc]
  | true =>
    apply hh
    intro y ha hb
    by_cases hy : y = c.val
    · rwa [zero_add,hy]
    · exact ht _ ha hb (hrest y ha hb hy)

theorem active_seed (P Q : PX.Params) (n : Birth.Stage.Numerics)
    (m μ : ℤ → Bool) (ν ω : Disorder) (plus : Config L) (h1 : 2 ≤ Q.a 1)
    {S : Finset (Fin L)} (hm : CoupledAgreement ν m μ S) :
    let X := fstartY P n m ν 0 L plus
    let Y := fstartY Q n μ ω 0 L plus
    ∀ q : X.st.pend.idx, (X.st.pend.entry q).op ≠ 0 → X.st.part.phys (X.st.pend.entry q).base ⊆ S →
      2 ≤ (X.st.pend.entry q).grade → ∀ g ≥ (X.st.pend.entry q).grade,
        Available Y (X.ori q).I g (X.st.part.rebook Y.st.part (X.st.pend.entry q).base) := by
  intro X Y q hn hs hd g hg
  let V := (I1ZDefs.pendRT (sOrigsYm P m 0 L) q.1).visit
  have he : X.st.part.phys (X.st.pend.entry q).base = buf V := PX.phys_single (buf V)
  rw [he] at hs
  have hc := clean_pending P n m ν L q.1 hd hn
  refine Or.inl (show PendingOn Y (X.ori q).I g (Y.st.part.meeting (X.st.part.phys (X.st.pend.entry q).base)) from ?_)
  rw [he]
  exact active_padded P Q n m μ ω plus h1 q.1 hd (compatible_visit hm hs hc) hg

end QATests
