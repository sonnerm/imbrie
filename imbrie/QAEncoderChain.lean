import imbrie.QAEncoderAnchorWalk
import imbrie.QAEncoderAnchorRate
import imbrie.QREBRot

/-! A tariff on integer sites for one rotation clock. Moving between
two nearby leaders crosses only newborn sites, so the cost is already
paid by whole-run mass. Across different guards the scale reduces
the price per unit distance to a summable sequence. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX.RS

namespace QAEncoder.Chain
open Anchors (unit unit_pos unit_bits scaled_bits)
variable {L : ℕ}

def fee (s : ℕ) : ℝ := (s+7 : ℝ) / unit s

theorem fee_nonneg (s : ℕ) : 0 ≤ fee s := by unfold fee; positivity

private def due (s : ℕ) : ℝ := (4*s+34 : ℝ) / unit s

private theorem decrease (s : ℕ) : fee s + due (s+1) ≤ due s := by
  have h := unit_pos s
  have h' := unit_pos (s+1)
  have hr : (17 / 10 : ℝ) * unit s ≤ unit (s+1) := (QPConstEx.aT_ratio (s+1)).1
  unfold fee due
  rw [← le_sub_iff_add_le', ← sub_div]
  apply (div_le_div_iff₀ h' h).mpr
  push_cast
  have hm := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 3*s+27)
  have h1 : (4 * (s : ℝ) + 4 + 34) * unit s ≤ (3 * s + 27) * ((17 / 10 : ℝ) * unit s) := by
    have hs : (4 * (s : ℝ) + 4 + 34) ≤ (3 * s + 27) * (17 / 10 : ℝ) := by linarith
    calc (4 * (s : ℝ) + 4 + 34) * unit s
      _ ≤ ((3 * s + 27) * (17 / 10 : ℝ)) * unit s := mul_le_mul_of_nonneg_right hs h.le
      _ = (3 * s + 27) * ((17 / 10 : ℝ) * unit s) := mul_assoc _ _ _
  linarith only [h1, hm]

theorem fee_sum (j : ℕ) : ∑ s ∈ range j, fee s ≤ 1 := by
  have hh : ∑ s ∈ range j, fee s + due j ≤ 1 := by
    induction j with
    | zero => norm_num [due,unit,QPConstEx.aT_one]
    | succ s ih =>
      rw [sum_range_succ,add_assoc]
      exact (add_le_add le_rfl (decrease s)).trans ih
  exact le_trans (le_add_of_nonneg_right (by unfold due; positivity)) hh

def tariff (s : ℕ) (D : Finset ℤ) (z : ℤ) := (if z ∈ D then (1:ℝ) else 0) + fee s

theorem tariff_nonneg (s : ℕ) (D : Finset ℤ) (z : ℤ) : 0 ≤ tariff s D z := by
  unfold tariff
  split <;> linarith [fee_nonneg s]

theorem long {s d : ℕ} (h : unit s ≤ d) : (QPT2Cat.nbits d : ℝ) ≤ d * fee s := by
  have hu : 1 ≤ unit s := QPConstEx.aT_pos _
  have he := scaled_bits d hu
  have hn := Nat.mul_le_mul h (unit_bits s)
  have hc : (unit s : ℝ) * QPT2Cat.nbits d ≤ d * (s+7) := by
    exact_mod_cast he.trans ((Nat.add_le_add hn le_rfl).trans_eq (by ring))
  rw [fee,← mul_div_assoc]
  exact (le_div_iff₀ (unit_pos s)).mpr (by rwa [mul_comm])

def Nearby (s : ℕ) (E D : Finset ℤ) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, x ≤ y → (y-x).natAbs < unit s → Ico x y ⊆ D

private theorem nearby_of_family {s : ℕ} {W N : Finset (Fin L)} {S : Finset PP.Core}
    (hN : N = S.biUnion (fun p => clip L p.guard))
    (hs : ∀ p ∈ S, p.iv.Sub p.guard ∧ (p.guard.len : ℝ) ≤ 216 * unit s)
    (hsep : ∀ p ∈ S, ∀ r ∈ S, p ≠ r → 10^16 * (unit s : ℝ) ^ (13/10:ℝ) < (p.iv.gap r.iv : ℝ)) :
    Nearby s (QPBXT.img W ∩ QPBXT.img N) (QPBXT.img (QPBXEncFChk.runsMeet N W)) := by
  intro x hx y hy hxy hdist
  obtain ⟨u,hu,rfl⟩ := QPBXBitsGeo.mem_img'.mp (mem_inter.mp hx).2
  obtain ⟨v,hv,rfl⟩ := QPBXBitsGeo.mem_img'.mp (mem_inter.mp hy).2
  have huw : u ∈ W := by
    obtain ⟨w,hw,he⟩ := QPBXBitsGeo.mem_img'.mp (mem_inter.mp hx).1
    exact (show w = u from Fin.ext (by exact_mod_cast he)) ▸ hw
  obtain ⟨p,hp,hup⟩ := mem_biUnion.mp (hN.subset hu)
  obtain ⟨r,hr,hvr⟩ := mem_biUnion.mp (hN.subset hv)
  obtain ⟨hx₀,hx₁⟩ := mem_clip.mp hup
  obtain ⟨hy₀,hy₁⟩ := mem_clip.mp hvr
  have he : p = r := by
    by_contra hne
    have hg := PP.A5c.gap_le _ _ _ _ (hs p hp).1 (hs r hr).1
    have hshort : p.guard.gap r.guard ≤ unit s := by unfold PP.Iv.gap; omega
    have hc : (p.iv.gap r.iv : ℝ) ≤ unit s + (p.guard.len : ℝ) + r.guard.len :=
      by exact_mod_cast hg.trans (Nat.add_le_add (Nat.add_le_add hshort le_rfl) le_rfl)
    have hscale : (1:ℝ) ≤ unit s := by exact_mod_cast (QPConstEx.aT_pos (s+1))
    have hpow : (unit s : ℝ) ≤ (unit s : ℝ) ^ (13/10:ℝ) := by
      calc (unit s : ℝ) = (unit s : ℝ)^(1:ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hscale (by norm_num)
    have hsep' : 10^16 * (unit s : ℝ) ^ (13/10:ℝ) < (p.iv.gap r.iv : ℝ) := hsep p hp r hr hne
    have hp' : (p.guard.len : ℝ) ≤ 216 * unit s := (hs p hp).2
    have hr' : (r.guard.len : ℝ) ≤ 216 * unit s := (hs r hr).2
    linarith only [hc,hscale,hpow,hsep',hp',hr']
  subst r
  have full (z : ℤ) (hz : (u.val:ℤ) ≤ z) (hz' : z ≤ (v.val:ℤ)) : z ∈ QPBXT.img N := by
    refine QPBXBitsGeo.mem_img'.mpr ⟨⟨z.toNat,by omega⟩,?_,by simp; omega⟩
    apply hN.symm.subset
    exact mem_biUnion.mpr ⟨p,hp,mem_clip.mpr (by simp; omega)⟩
  intro z hz
  obtain ⟨hz₁,hz₂⟩ := mem_Ico.mp hz
  obtain ⟨w,hw,rfl⟩ := QPBXBitsGeo.mem_img'.mp (full z hz₁ hz₂.le)
  refine QPBXBitsGeo.mem_img'.mpr ⟨w,mem_filter.mpr ⟨hw,u,mem_inter.mpr ⟨huw,hu⟩,?_⟩,rfl⟩
  intro t ht ht'
  exact full t (by omega) (by omega)

theorem nearby {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw}
    {q : QXFinal3.Par} {γ : ℝ} {ω : Disorder}
    (hγ : (QXFinal3.F3g Crec P q).InRange γ) (hω : AJGood.UnitBox ω)
    (s : ℕ) (W : Finset (Fin L)) :
    let N := QPBXEncF.newCells (QXFinal3.F3g Crec P q) γ ω L s
    Nearby s (QPBXT.img W ∩ QPBXT.img N) (QPBXT.img (QPBXEncFChk.runsMeet N W)) := by
  obtain ⟨S,hN,hs,hsep⟩ := QPLiveMBornGeom.birth_family_F3_exactg hγ hω L s
  exact @nearby_of_family L s W _ S hN hs hsep

variable {s : ℕ} {E D : Finset ℤ}

theorem interval (h : Nearby s E D) {x y : ℤ} (hx : x ∈ E) (hy : y ∈ E) (he : x ≤ y) :
    (QPT2Cat.nbits (y-x).natAbs : ℝ) ≤ ∑ z ∈ Ico x y, tariff s D z := by
  have hlen : (Ico x y).card = (y-x).natAbs := by rw [Int.card_Ico]; omega
  by_cases hd : unit s ≤ (y-x).natAbs
  · refine (long hd).trans ?_
    calc
      _ = ∑ _z ∈ Ico x y, fee s := by rw [sum_const,nsmul_eq_mul,hlen]
      _ ≤ _ := sum_le_sum fun z _ => le_add_of_nonneg_left (by split <;> norm_num)
  · have hh := h x hx y hy he (lt_of_not_ge hd)
    calc
      _ ≤ ((y-x).natAbs : ℝ) := by exact_mod_cast QPBXBitsGeo.nbits_le_self _
      _ = ∑ _z ∈ Ico x y, (1:ℝ) := by simp [hlen]
      _ ≤ _ := by
        refine sum_le_sum fun z hz => ?_
        rw [tariff,ite_eq_left (hh hz)]
        exact le_add_of_nonneg_right (fee_nonneg s)

theorem ordered (h : Nearby s E D) (W : Finset ℤ)
    (hspan : ∀ x ∈ E, ∀ y ∈ E, Ico x y ⊆ W) :
    ∀ (x : ℤ) (xs : List ℤ), (x :: xs).Pairwise (· ≤ ·) → (∀ y ∈ x :: xs, y ∈ E) →
      (QREBRot.gapBits x xs : ℝ) ≤ ∑ z ∈ W.filter (x ≤ ·), tariff s D z
  | _, [], _, _ => by
    rw [QREBRot.gapBits,Nat.cast_zero]
    exact sum_nonneg (fun _ _ => tariff_nonneg _ _ _)
  | x, y :: ys, hsort, hmem => by
    obtain ⟨hxy,hrest⟩ := List.pairwise_cons.mp hsort
    have hx := hmem x List.mem_cons_self
    have hm (z : ℤ) (hz : z ∈ y :: ys) := hmem z (List.mem_cons_of_mem x hz)
    have hy := hm y List.mem_cons_self
    have hle := hxy y List.mem_cons_self
    have hh := add_le_add (interval h hx hy hle) (ordered h W hspan y ys hrest hm)
    rw [QREBRot.gapBits,Nat.cast_add]
    rw [← sum_union (by
      rw [disjoint_left]
      intro z hz hz'
      exact (mem_Ico.mp hz).2.not_ge (mem_filter.mp hz').2)] at hh
    refine hh.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => tariff_nonneg s D z))
    apply union_subset
    · exact fun z hz => mem_filter.mpr ⟨hspan x hx y hy hz,(mem_Ico.mp hz).1⟩
    · exact fun _ hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,hle.trans (mem_filter.mp hz).2⟩

end QAEncoder.Chain
