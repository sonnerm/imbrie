import imbrie.QULkDiam
import imbrie.QPBXBitsGeo
import imbrie.PPDefs
import imbrie.PPA3Packing
import imbrie.QPBXEncFChkFix

/-! A whole run of new sites cannot cross the empty site between separated guards.
Pack only guards meeting the window, using the separation of their cores. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset PP PX.RS QPBXEncFChk

namespace QPLiveM

/-- Every whole run touching the window stays within a guard that touches it. -/
theorem runsMeet_sub_guards {L : ℕ} {N U : Finset (Fin L)} {S : Finset Core}
    (hN : N ⊆ S.biUnion (fun p => clip L p.guard))
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 0 < p.guard.gap q.guard) :
    runsMeet N U ⊆ (S.filter fun p => (U ∩ clip L p.guard).Nonempty).biUnion
      (fun p => clip L p.guard) := by
  intro x hx
  obtain ⟨hxN, y, hy, hr⟩ := mem_filter.mp hx
  obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp (hN hxN)
  refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, y, mem_inter.mpr ⟨(mem_inter.mp hy).1, ?_⟩⟩, hxp⟩
  obtain ⟨hxlo, hxhi⟩ := mem_clip.mp hxp
  apply mem_clip.mpr
  by_contra hout
  have hhole (z : ℤ) (hz : z = p.guard.lo - 1 ∨ z = p.guard.hi + 1)
      (hxy : min (x.val : ℤ) y.val ≤ z) (hyx : z ≤ max (x.val : ℤ) y.val) : False := by
    obtain ⟨i, hi, he⟩ := QPBXBitsGeo.mem_img'.mp (hr z hxy hyx)
    obtain ⟨q, hq, hiq⟩ := mem_biUnion.mp (hN hi)
    obtain ⟨hlo, hhi⟩ := mem_clip.mp hiq
    by_cases heq : p = q
    · subst q
      omega
    have hgap := hsep p hp q hq heq
    have := p.guard.le
    have := q.guard.le
    unfold Iv.gap at hgap
    omega
  by_cases hleft : (y.val : ℤ) < p.guard.lo
  · exact hhole _ (Or.inl rfl) (by omega) (by omega)
  · exact hhole _ (Or.inr rfl) (by omega) (by omega)

/-- If guard lengths are at most `w` and distinct cores have gap greater than
`g ≥ 2w`, the whole runs meeting `U` cost at most one guard plus the packing density
times the length of the window enlarged by one guard on each side. -/
theorem runsMeet_pack {L : ℕ} {N U : Finset (Fin L)} {S : Finset Core} {w g : ℝ}
    (hw : 0 ≤ w) (hg : 0 < g) (hgw : 2 * w ≤ g)
    (hN : N ⊆ S.biUnion (fun p => clip L p.guard))
    (hsize : ∀ p ∈ S, p.iv.Sub p.guard ∧ (p.guard.len : ℝ) ≤ w)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → g < (p.iv.gap q.iv : ℝ)) :
    ((runsMeet N U).card : ℝ) ≤ w + w / g * ((QPBXT.ivOf U).len + 2 * w) := by
  let T := S.filter fun p => (U ∩ clip L p.guard).Nonempty
  have hTS : T ⊆ S := filter_subset _ _
  have hguard : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 0 < p.guard.gap q.guard := by
    intro p hp q hq hne
    have h := PP.A5c.gap_le _ _ _ _ (hsize p hp).1 (hsize q hq).1
    by_contra! bad
    have hzero := Nat.eq_zero_of_le_zero bad
    rw [hzero, zero_add] at h
    have h' : (p.iv.gap q.iv : ℝ) ≤ p.guard.len + q.guard.len := by exact_mod_cast h
    linarith [(hsize p hp).2, (hsize q hq).2, hsep p hp q hq hne]
  have hcard : ((runsMeet N U).card : ℝ) ≤ T.card * w := by
    calc ((runsMeet N U).card : ℝ) ≤ ((T.biUnion fun p => clip L p.guard).card : ℕ) := by
           exact_mod_cast card_le_card (runsMeet_sub_guards hN hguard)
      _ ≤ ∑ p ∈ T, ((clip L p.guard).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _p ∈ T, w := by
           apply sum_le_sum
           intro p hp
           exact (Nat.cast_le.mpr (QULk.card_clip_le p.guard)).trans (hsize p (hTS hp)).2
      _ = T.card * w := by simp
  let I := QPBXT.ivOf U
  have hpair : T.toList.Pairwise (fun p q => g < (p.iv.gap q.iv : ℝ)) := by
    apply List.Pairwise.imp_of_mem _ T.nodup_toList
    intro p q hp hq
    exact hsep p (hTS (mem_toList.mp hp)) q (hTS (mem_toList.mp hq))
  have hbound (p : Core) (hp : p ∈ T.toList) :
      (I.lo : ℝ) - w ≤ p.iv.lo ∧ (p.iv.hi : ℝ) ≤ I.hi + w := by
    have hp' : p ∈ T := mem_toList.mp hp
    obtain ⟨x, hx⟩ := (mem_filter.mp hp').2
    obtain ⟨hxU, hxp⟩ := mem_inter.mp hx
    obtain ⟨hlo, hhi⟩ := mem_clip.mp hxp
    have hxI : I.lo ≤ (x.val : ℤ) ∧ (x.val : ℤ) ≤ I.hi := QPKeys.ivOf_mem hxU
    obtain ⟨hsub, hlen⟩ := hsize p (hTS hp')
    obtain ⟨ha, hb⟩ := hsub
    rw [PP.A3Packing.len_cast] at hlen
    have hleft : (I.lo : ℝ) ≤ p.guard.hi := by exact_mod_cast hxI.1.trans hhi
    have hright : (p.guard.lo : ℝ) ≤ I.hi := by exact_mod_cast hlo.trans hxI.2
    constructor <;> linarith [Int.cast_le (R := ℝ) |>.mpr ha, Int.cast_le (R := ℝ) |>.mpr hb]
  have hI : (I.lo : ℝ) ≤ I.hi := by exact_mod_cast I.le
  have hcount := PP.A3Packing.sep_count g hg.le _ T.toList _ _ rfl hpair hbound (by linarith)
  rw [length_toList] at hcount
  have hcount' : (T.card : ℝ) ≤ 1 + (I.len + 2*w) / g := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hg, PP.A3Packing.len_cast]
    by_cases hT : T.Nonempty
    · have ht : (1 : ℝ) ≤ T.card := by exact_mod_cast hT.card_pos
      linarith
    · simp [Finset.not_nonempty_iff_eq_empty.mp hT]
      nlinarith
  exact hcard.trans ((mul_le_mul_of_nonneg_right hcount' hw).trans_eq (by dsimp [I]; ring))

end QPLiveM
